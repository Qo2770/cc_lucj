# Copyright (c) 2026, Carnegie Mellon University
# See LICENSE for details

#LoadImport(quantum);

# Repeated Tensor product definition
TensorPow := (mat, pow) -> When(pow < 1, Mat([[1]]), Tensor(Replicate(pow, mat)));

I_base := Mat([[1, 0], [0, 1]]);
X_base := Mat([[0, 1], [1, 0]]);
Y_base := Mat([[0, -E(4)], [E(4), 0]]);
Z_base := Mat([[1, 0], [0, -1]]);


# === Params		===
M := 2;
N := 2*M;
#N := 3;
l := 1; # var.fresh_t("l", TInt); # 1; # lambda
eta_1 := 1; # var.fresh_t("eta", TInt);
eta_2 := 1; # var.fresh_t("eta", TInt);
J_ls := [l, l, eta_1, eta_2]; # Jastrow Coefficients

theta := 1;
K_ls := [theta, theta];

# Pauli notation
Pauli := (mat, idx) -> Tensor(TensorPow(I_base, idx-1), mat, TensorPow(I_base, N-idx));

I_q := TensorPow(I_base, N);
X_q := TensorPow(X_base, N);
Y_q := TensorPow(Y_base, N);
Z_q := TensorPow(Z_base, N);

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

# === LUCJ Construction ===

connectivity_J := [ [ 1, 2 ], [3, 4], [1, 3], [2, 4]] ;
idx_J := [1..Length(connectivity_J)];

nn_op := (con) -> n_hat(con[1]) * n_hat(con[2]);
J_hat := Map(idx_J, (i) -> J_ls[i] * nn_op(connectivity_J[i]));

connectivity_K := [ [1, 2, 2, 1], [3, 4, 4, 3] ];
idx_K := [1..Length(connectivity_K)];

K_helper_op := (con) -> a_hat_adj(con[1]) * a_hat(con[2]) + (-1) * a_hat_adj(con[3]) * a_hat(con[4]);
K_hat := Map(idx_K, (i) -> K_ls[i] * K_helper_op(connectivity_K[i]));

J_op := FoldL(J_hat, (a,b) -> a+b, O(J_hat[1].dims()[1]));
K_op := FoldL(K_hat, (a,b) -> a+b, O(K_hat[1].dims()[1]));

# Matrix Exponential

