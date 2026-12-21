# Adjacent Givens rotations for numeric unitary orbital matrices in SPIRAL.
#
#   Read("orbital_givens.g");
#   u := [[3/5, -4/5], [4/5, 3/5]];;
#   f := GivensDecomposition(u);;    # alternating elimination as in ffsim
#   f.rotations;  f.diagonal;
#   q := GivensQR(u);;               # conventional left Givens QR
#   GivensMaxError(u, GivensReconstruct(q));
#   GivensSelfTest();
#
# Both routines accept a square list of rows (or a numeric SPL object)
# and an optional absolute zero tolerance, default 1e-12. Unitarity is
# assumed. Work is done on a private double-complex copy. The tolerance
# applies to individual eliminations, not to the final matrix error.
#
# For a tuple [c,s,i,j], i and j are ZERO-BASED, in the given order.
# On these two orbitals G = [[c,s],[-conj(s),c]]. With D = diag(diagonal),
# U = D * conj(G_L) * ... * conj(G_1). Here conj is entrywise.
# To act on a column vector, apply the conjugated blocks in list order,
# then multiply by the diagonal phases. The global phase is retained.
# Reference https://qiskit.github.io/ffsim/dev/api/stubs/ffsim.linalg.givens_decomposition.html
# Clements et al., Optica 3, 1460-1465 (2016), doi:10.1364/OPTICA.3.001460

OrbGivens := rec();

OrbGivens.matrix := function(u)
    local n, row;
    if IsRec(u) and IsSPL(u) then
        u := MatSPL(u);
    fi;
    if not IsList(u) or Length(u) = 0 then
        Error("Expected a nonempty square matrix");
    fi;
    n := Length(u);
    for row in u do
        if not IsList(row) or Length(row) <> n then
            Error("Expected a square matrix");
        fi;
    od;
    return List(u, row -> List(row, x -> Complex(x)));
end;

# Use SPIRAL's floating complex arithmetic throughout the reduction.
OrbGivens.conj := z -> 2.0 * ReComplex(z) - z;
OrbGivens.mag := z -> Sqrt(ReComplex(z * OrbGivens.conj(z)));

# Choose c >= 0 and complex s so G * [a,b]^T has zero second entry.
# false denotes an identity step. A zero pivot permits a signed swap.
OrbGivens.cs := function(a, b, tol)
    local aa, bb, rho;
    bb := OrbGivens.mag(b);
    if bb <= tol then
        return false;
    fi;
    aa := OrbGivens.mag(a);
    if aa <= tol then
        return [0.0, Cplx(1.0, 0.0)];
    fi;
    rho := Sqrt(aa * aa + bb * bb);
    return [aa / rho, (a / aa) * (OrbGivens.conj(b) / rho)];
end;

# Eliminate A[r,t]. The same two scalar updates implement a left
# multiplication by G on rows or a right multiplication by G^T on columns.
# Keep internal matrix indices one-based until a tuple is exported.
OrbGivens.eliminate := function(a, r, t, onRight, tol, ops)
    local p, q, cs, c, s, sc, k, x, y;
    if onRight then
        p := t + 1;
        q := t;
        cs := OrbGivens.cs(a[r][p], a[r][q], tol);
    else
        p := r - 1;
        q := r;
        cs := OrbGivens.cs(a[p][t], a[q][t], tol);
    fi;
    if cs = false then
        return;
    fi;
    c := cs[1];
    s := cs[2];
    sc := OrbGivens.conj(s);
    if onRight then
        for k in [1..Length(a)] do
            x := a[k][p];
            y := a[k][q];
            a[k][p] := c * x + s * y;
            a[k][q] := c * y - sc * x;
        od;
    else
        for k in [1..Length(a)] do
            x := a[p][k];
            y := a[q][k];
            a[p][k] := c * x + s * y;
            a[q][k] := c * y - sc * x;
        od;
    fi;
    Add(ops, [c, s, p-1, q-1]);
end;

OrbGivens.factor := function(args, alternate)
    local a, n, tol, leftOps, ops, w, r, t, k, d, z, m, g, p, q, s;
    if Length(args) < 1 or Length(args) > 2 then
        Error("Supply a unitary matrix and optionally a zero tolerance");
    fi;
    tol := 0.000000000001;
    if Length(args) = 2 then
        tol := Double(args[2]);
    fi;
    if tol < 0.0 then
        Error("Expected a nonnegative tolerance");
    fi;
    a := OrbGivens.matrix(args[1]);
    n := Length(a);
    leftOps := [];
    ops := [];

    if alternate then
        # Clements schedule. Sweep subdiagonals from the lower left.
        for w in [1..n-1] do
            if w mod 2 = 1 then
                for k in [1..w] do
                    t := w + 1 - k;
                    OrbGivens.eliminate(a, n-w+t, t, true, tol, ops);
                od;
            else
                for t in [1..w] do
                    OrbGivens.eliminate(a, n-w+t, t, false, tol, leftOps);
                od;
            fi;
        od;
    else
        # QR. Zero each column from bottom to top with adjacent row pairs.
        for t in [1..n-1] do
            for k in [1..n-t] do
                r := n + 1 - k;
                OrbGivens.eliminate(a, r, t, false, tol, leftOps);
            od;
        od;
    fi;

    # A triangular unitary is diagonal. Remove roundoff in phase moduli.
    d := [];
    for k in [1..n] do
        z := a[k][k];
        m := OrbGivens.mag(z);
        if m = 0.0 then
            Error("Zero diagonal after reduction. Check unitarity and tolerance");
        fi;
        Add(d, z / m);
    od;

    # Move inverse row operations through D to the right. For each left
    # G, the desired output block satisfies conj(Gout) = D^H * G^H * D.
    # This keeps c and replaces s by -conj(s) * d[p] * conj(d[q]).
    for k in [1..Length(leftOps)] do
        g := leftOps[Length(leftOps)+1-k];
        p := g[3] + 1;
        q := g[4] + 1;
        s := -OrbGivens.conj(g[2]) * d[p] * OrbGivens.conj(d[q]);
        Add(ops, [g[1], s, g[3], g[4]]);
    od;
    return rec(rotations := ops, diagonal := d);
end;

GivensDecomposition := function(arg)
    return OrbGivens.factor(arg, true);
end;

GivensQR := function(arg)
    return OrbGivens.factor(arg, false);
end;

# Start at D and right-multiply by conjugated blocks in reverse order.
GivensReconstruct := function(f)
    local n, a, k, g, p, q, c, s, sc, row, x, y;
    n := Length(f.diagonal);
    a := List([1..n], r -> List([1..n], t -> Cplx(0.0, 0.0)));
    for k in [1..n] do
        a[k][k] := f.diagonal[k];
    od;
    for k in [1..Length(f.rotations)] do
        g := f.rotations[Length(f.rotations)+1-k];
        c := g[1];
        s := g[2];
        sc := OrbGivens.conj(s);
        p := g[3] + 1;
        q := g[4] + 1;
        for row in a do
            x := row[p];
            y := row[q];
            row[p] := c * x - s * y;
            row[q] := sc * x + c * y;
        od;
    od;
    return a;
end;

GivensMaxError := function(u, v)
    local a, b, err, diff, r, t;
    a := OrbGivens.matrix(u);
    b := OrbGivens.matrix(v);
    if Length(a) <> Length(b) then
        Error("Matrix dimensions differ");
    fi;
    err := 0.0;
    for r in [1..Length(a)] do
        for t in [1..Length(a)] do
            diff := OrbGivens.mag(a[r][t] - b[r][t]);
            if diff > err then
                err := diff;
            fi;
        od;
    od;
    return err;
end;

# Run explicitly. Fail on a wrong count, nonadjacent indices, normalization
# error, or reconstruction error. The complex fixture also pins the signs,
# index order and phases independently of the reconstruction function.
GivensSelfTest := function()
    local h, b, z, u2, cases, test, f, g, s, n, err, limit, mode, tiny;
    limit := 0.00000000001;
    h := 1.0 / Sqrt(2.0);
    b := 0.5;
    z := Cplx(0.0, b);
    u2 := [[Cplx(0.0, 0.6), Cplx(0.64, -0.48)],
           [Cplx(-0.48, 0.64), -0.6]];
    cases := [
        ["phase 1", [[E(4)]], 0],
        ["identity 3", [[1,0,0], [0,1,0], [0,0,1]], 0],
        ["phases 3", [[1,0,0], [0,-1,0], [0,0,E(4)]], 0],
        ["swap 2", [[0,1], [1,0]], 1],
        ["real 2", [[3/5,-4/5], [4/5,3/5]], 1],
        ["Hadamard 2", [[h,h], [h,-h]], 1],
        ["complex 2", u2, 1],
        ["cycle 3", [[0,0,1], [1,0,0], [0,1,0]], 2],
        ["Fourier 4", [[b,b,b,b], [b,-z,-b,z],
                       [b,-b,b,-b], [b,z,-b,-z]], 6]
    ];
    for test in cases do
        n := Length(test[2]);
        for mode in ["ffsim", "QR"] do
            if mode = "ffsim" then
                f := GivensDecomposition(test[2]);
            else
                f := GivensQR(test[2]);
            fi;
            if Length(f.rotations) <> test[3] then
                Error("Unexpected rotation count for ", test[1], " in ", mode);
            fi;
            for g in f.rotations do
                if g[3] < 0 or g[3] >= n or g[4] < 0 or g[4] >= n or
                   (g[3]-g[4])^2 <> 1 then
                    Error("Invalid orbital indices for ", test[1]);
                fi;
                s := OrbGivens.mag(g[2]);
                if g[1] < 0.0 or (g[1]*g[1] + s*s - 1.0)^2 > limit*limit then
                    Error("Invalid rotation for ", test[1]);
                fi;
            od;
            for z in f.diagonal do
                if (OrbGivens.mag(z) - 1.0)^2 > limit*limit then
                    Error("Invalid phase for ", test[1]);
                fi;
            od;
            err := GivensMaxError(test[2], GivensReconstruct(f));
            if not (err <= limit) then
                Error("Reconstruction failed for ", test[1], " in ", mode);
            fi;
            Print(test[1], " ", mode, "  rotations=", Length(f.rotations),
                  "  max error=", err, "\n");
        od;
    od;
    f := GivensDecomposition(u2);
    g := f.rotations[1];
    if g[3] <> 1 or g[4] <> 0 or (g[1]-0.6)^2 > limit*limit or
       OrbGivens.mag(g[2] - Cplx(0.48, 0.64)) > limit or
       OrbGivens.mag(f.diagonal[1] - Cplx(0.0, 1.0)) > limit or
       OrbGivens.mag(f.diagonal[2] + 1.0) > limit then
        Error("Complex tuple or diagonal convention failed");
    fi;
    tiny := 0.0000000000001;
    h := Sqrt(1.0 - tiny*tiny);
    f := GivensDecomposition([[h,-tiny], [tiny,h]]);
    if Length(f.rotations) <> 0 then
        Error("Default zero tolerance failed");
    fi;
    f := GivensDecomposition([[h,-tiny], [tiny,h]], 0.0);
    if Length(f.rotations) <> 1 then
        Error("Explicit zero tolerance failed");
    fi;
    return true;
end;
