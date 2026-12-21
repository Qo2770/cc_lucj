# Copyright (c) 2026, Carnegie Mellon University
# See LICENSE for details

#LoadImport(quantum);

LoadImport(cc_lucj.symbolic_matrix_exp);
LoadImport(cc_lucj.orbital_givens);

# Fixed pm to support variables
#PrintMatElFix := el -> Print(When(el=0, " ", When(IsVar(el), el.id, el)));
#PrintMatElFix := el -> Print(When(el=0, " ", When(IsVar(el), el.id, el)));
PrintMatElFix := el -> Print(When(el=0, " ", "*"));

PrintMatRowFix := function(row, sep, print_el)
   DoForAllButLast(row, e -> Print(print_el(e), sep));
   if Length(row) > 0 then print_el(Last(row)); fi;
end;

PrintMatFix := function(mat)
   local row, first;
   Print("[ ");
   first := true;
   for row in mat do
      if first then first := false;
      else Print(", \n  "); fi;
      Print("[ ", PrintMatRowFix(row, ", ", PrintMatElFix), " ]");
   od;
   Print(" ]\n");
end;

PM := x->PrintMatFix(When(IsSPL(x), MatSPL(x), x));


# Repeated Tensor product definition
TensorPow := (mat, pow) -> When(pow < 1, Mat([[1]]), Tensor(Replicate(pow, mat)));

I_base := Mat([[1, 0], [0, 1]]);
X_base := Mat([[0, 1], [1, 0]]);
Y_base := Mat([[0, -E(4)], [E(4), 0]]);
Z_base := Mat([[1, 0], [0, -1]]);


# === Params		===
M := 4;
N := 2*M;
l := 1; # var.fresh_t("l", TInt); # 1; # lambda
eta_1 := 1; # var.fresh_t("eta", TInt);
eta_2 := 1; # var.fresh_t("eta", TInt);
J_ls := [l, l, eta_1, eta_2]; # Jastrow Coefficients

theta := 1;
K_ls := [theta, theta];

# Pauli notation
Pauli := (mat, idx) -> Tensor(TensorPow(I_base, idx-1), mat, TensorPow(I_base, N-idx));

# === Operator Setup	===

# (X_base + E(4)*Y_base)*(1/2) => [[0, 1], [0, 0]]
# (X_base + (-1) * E(4)*Y_base)*(1/2) => [[0, 0], [1, 0]]
a_hat := (j) -> Tensor(TensorPow(Z_base, j-1), (X_base + E(4)*Y_base)*(1/2), TensorPow(I_base, N-j));
a_hat_adj := (j) -> Tensor(TensorPow(Z_base, j-1), (X_base + (-1) * E(4)*Y_base)*(1/2), TensorPow(I_base, N-j));
n_hat := (j) -> a_hat_adj(j) * a_hat(j);

# Cancellations should yield the following for n_j
# (1/2) * (I_base + (-1) * Z_base) => [[0, 0], [0, 1]]
n_hat_direct := (j) -> Tensor(TensorPow(I_base, j-1), (1/2) * (I_base + (-1) * Z_base), TensorPow(I_base, N-j));

# Should verify for all N
MatSPL(n_hat(1)) = MatSPL(n_hat_direct(1));
MatSPL(n_hat(2)) = MatSPL(n_hat_direct(2));
MatSPL(n_hat(3)) = MatSPL(n_hat_direct(3));

# === Connectivity	===

help_m_ur := DirectSum(I(1), O(1)) * Z(2);
help_m_ll := DirectSum(O(1), I(1)) * Z(2);
A_P4_u := Tensor(I(2), help_m_ur) + Tensor(help_m_ur, help_m_ll);
A_P4 := MatSPL(A_P4_u) + Transposed(MatSPL(A_P4_u));

eta_vec := List([1..4], (i) -> var.fresh_t("eta", TReal));

construct_diag := function(vars)
	return List([1..Length(vars)], i->List([1..Length(vars)], j->When(i=j, vars[i], 0)));
end;

# TODO: Remake with Z(4, 1)
#W_s := I(4) + (1/2) * A_P4;
#W_s := I(4) + A_P4;
W_s := construct_diag(eta_vec) + (1/2) * A_P4;

W_o := (1/2) * DirectSum(I(1), O(3));
#W_o := DirectSum(I(1), O(3));

W_bar := DirectSum(Mat(W_s), Mat(W_s)) + Tensor(J(2), W_o);

# TODO: Add coefficients
J_coeff := W_bar;

construct_upper_diag := function(N, coeffs)
	return List([1..N], i->List([1..N], j -> When(i-j<0, coeffs[N*(i-1)+(j)-(1/2)*i*(i+1)], 0)));
end;

# Construct the K coefficient matrix. Using recripricols of Primes in place of variables since they are faster but will not accidentally cancel.
n_k_coeffs := (1/2)*M*(M+1)-M;;
K_coeff_list := List([1..n_k_coeffs], i->var.fresh_t("κ", TReal));
#K_coeff_single := construct_upper_diag(M, Replicate(n_k_coeffs, 1)) + Transposed(construct_upper_diag(M, Replicate(n_k_coeffs, -1)));
K_coeff_single := construct_upper_diag(M, List([1..n_k_coeffs], i->1/Primes[i])) + Transposed(construct_upper_diag(M, List([1..n_k_coeffs], i->1/Primes[i])));
#K_coeff_single := construct_upper_diag(M, K_coeff_list) + Transposed(construct_upper_diag(M, (-1)*K_coeff_list));

K_coeff := Tensor(I(2), Mat(K_coeff_single));

# === LUCJ Construction ===

n_ops := List([1..N], n_hat);

left_tc  := ApplyFunc(HStack, n_ops);
right_tc := ApplyFunc(VStack, n_ops);

J_hat := left_tc * Tensor(J_coeff, I(256)) * right_tc;

construct_E_mn := (m, n) -> a_hat_adj(m) * a_hat(n);
E_mn := List([1..N], i->List([1..N], j->construct_E_mn(i, j)));


K_hat := ApplyFunc(HStack, List([1..M], a_hat_adj)) * Tensor(Mat(K_coeff_single), I(256)) * ApplyFunc(VStack, List([1..M], a_hat));

# Convert to MatSPL (may take a long time; using SPIRAL vars via var.fresh_t makes this impossibly slow)
J_hat_spl := MatSPL(J_hat);
K_hat_spl := MatSPL(K_hat);

# Matrix Exponential
J_hat_op := SymbolicMatrixExp(J_hat_spl);
K_hat_op := SymbolicMatrixExp(K_hat_spl);

# Givens Decomposition
givens_rot_k := GivensDecomposition(K_hat_op);
