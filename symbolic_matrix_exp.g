# SymbolicMatrixExp(A) computes exp(A) in SPIRAL/GAP 3.
# Input: a nonempty square list of rows, or an SPL convertible by MatSPL.
# Entries: GAP integers, rationals, cyclotomics, or scalar SPIRAL expressions.
# Output: a list of rows of exact constants and SPIRAL scalar expressions.
# Raw GAP floating-point inputs can be wrapped with V; any rounding already
# present in an input expression is retained. All matrix indices are 1-based.
#
#   Read("symbolic_matrix_exp.g");
#   x := var.fresh_t("x", TReal);;
#   SymbolicMatrixExp([[x,1],[0,x]]);
#   SymbolicMatrixExp([[0,-x],[x,0]]);
#   SymbolicMatrixExpSelfTest();
#
# These are inert scalar Exp subclasses, so exp(1) and cos(1) stay symbolic.
# The scalar nodes are intended for algebra/rewriting. A C backend needs
# unparser rules for the nodes it encounters.
#
# SMExpDD(x0,...,xk) is the order-k divided difference of exp, extended
# continuously to coinciding arguments. SMExpPhi(j,c1,...,cn) is defined in
# SymbolicExpPhiSeries below. SMExpRat(a,b)=a/b, SMExpUnity(n,k)=E(n)^k.

Import(spiral.code);

SMExpTools := rec();
SMExpTools.funType := function(args)
    if ForAll(args, a -> a.t = TInt or a.t = TReal or a.t = TDouble) then
        return TReal;
    fi;
    return TComplex;
end;
Class(SMExpScalar, Exp, rec(computeType := self >> SMExpTools.funType(self.args)));
Class(SMExpSin,    Exp, rec(computeType := self >> SMExpTools.funType(self.args)));
Class(SMExpCos,    Exp, rec(computeType := self >> SMExpTools.funType(self.args)));
Class(SMExpDD,     Exp, rec(computeType := self >> SMExpTools.funType(self.args)));
Class(SMExpPhi,    Exp, rec(computeType := self >> SMExpTools.funType(self.args)));
Class(SMExpRat,    Exp, rec(computeType := self >> TReal));
Class(SMExpUnity,  Exp, rec(computeType := self >> TComplex));

# Keep raw constants in the GAP exact domain until they meet a SPIRAL node.
SMExpTools.unwrap := function(x)
    if IsRec(x) and IsBound(x.v) and IsCyc(x.v) then return x.v; fi;
    return x;
end;
SMExpTools.atom := function(x)
    local n, c, k, term, result;
    if IsInt(x) then return V(x); fi;
    if IsRat(x) then return SMExpRat(V(Numerator(x)),V(Denominator(x))); fi;
    if not IsCyc(x) then return x; fi;
    n := NofCyc(x);
    c := CoeffsCyc(x,n);
    result := V(0);
    for k in [1..n] do
        if c[k] <> 0 then
            term := SMExpTools.atom(c[k]);
            if k > 1 then term := term * SMExpUnity(V(n),V(k-1)); fi;
            result := result + term;
        fi;
    od;
    return result;
end;
SMExpTools.plus := function(a,b)
    if a = 0 then return b; elif b = 0 then return a; fi;
    if IsCyc(a) and IsCyc(b) then return a+b; fi;
    return SMExpTools.unwrap(SMExpTools.atom(a) + SMExpTools.atom(b));
end;
SMExpTools.minus := function(a,b)
    if a = b then return 0; elif b = 0 then return a; fi;
    if IsCyc(a) and IsCyc(b) then return a-b; fi;
    if a = 0 then return SMExpTools.unwrap(-SMExpTools.atom(b)); fi;
    return SMExpTools.unwrap(SMExpTools.atom(a) - SMExpTools.atom(b));
end;
SMExpTools.times := function(a,b)
    if a = 0 or b = 0 then return 0; fi;
    if a = 1 then return b; elif b = 1 then return a; fi;
    if IsCyc(a) and IsCyc(b) then return a*b; fi;
    return SMExpTools.unwrap(SMExpTools.atom(a) * SMExpTools.atom(b));
end;
SMExpTools.ex := function(x)
    if x = 0 then return 1; fi;
    return SMExpScalar(SMExpTools.atom(x));
end;

SMExpTools.zeros := n -> List([1..n], i -> List([1..n], j -> 0));
SMExpTools.shift := function(a,s,op)
    local b,i;
    b := List(a,ShallowCopy);
    for i in [1..Length(b)] do b[i][i] := op(b[i][i],s); od;
    return b;
end;
SMExpTools.product := function(a,b)
    local n,r,i,k,j;
    n := Length(a);
    r := SMExpTools.zeros(n);
    for i in [1..n] do
        for k in [1..n] do
            if a[i][k] <> 0 then
                for j in [1..n] do
                    if b[k][j] <> 0 then
                        r[i][j] := SMExpTools.plus(r[i][j],
                            SMExpTools.times(a[i][k],b[k][j]));
                    fi;
                od;
            fi;
        od;
    od;
    return r;
end;
# Accumulate s*b into the private result matrix a.
SMExpTools.axpy := function(a,s,b)
    local i,j;
    for i in [1..Length(a)] do
        for j in [1..Length(a)] do
            a[i][j] := SMExpTools.plus(a[i][j],SMExpTools.times(s,b[i][j]));
        od;
    od;
end;

# Newton-Hermite interpolation. Group identical nodes before building the
# table. Only divide by a nonzero exact constant. Symbolic gaps can vanish
# after specialization and therefore use an entire divided difference.
SMExpTools.spectral := function(a,nodes)
    local s,z,distinct,w,b,r,i,k,x,y,d;
    s := SMExpTools;
    distinct := [];
    z := [];
    for x in nodes do
        if not (x in distinct) then
            Add(distinct,x);
            Append(z,Filtered(nodes,y -> y=x));
        fi;
    od;
    w := List(z,s.ex);
    b := IdentityMat(Length(a));
    r := s.zeros(Length(a));
    for k in [1..Length(z)] do
        s.axpy(r,w[1],b);
        if k < Length(z) then
            b := s.product(b,s.shift(a,z[k],s.minus));
            if ForAll(b,row -> ForAll(row,e -> e=0)) then return r; fi;
            for i in [1..Length(z)-k] do
                x := z[i]; y := z[i+k];
                if x = y then
                    w[i] := s.times(1/Factorial(k),s.ex(x));
                elif IsCyc(x) and IsCyc(y) then
                    d := y-x;
                    w[i] := s.times(1/d,s.minus(w[i+1],w[i]));
                else
                    w[i] := ApplyFunc(SMExpDD,List(z{[i..i+k]},s.atom));
                fi;
            od;
        fi;
    od;
    return r;
end;

# For p(z)=z^n+c1*z^(n-1)+...+cn let
# 1/(1+c1*u+...+cn*u^n) = sum_{k>=0} h_k*u^k.
# Phi(j,c) = sum_{k>=0} h_k/(k+j)! (entire in the coefficients).
# This helper returns the partial sum through k=m; SymbolicMatrixExp itself
# never truncates. Example: SymbolicExpPhiSeries(1,[0,1],12) for sin(1).
SymbolicExpPhiSeries := function(j,c,m)
    local s,h,total,k,i,v;
    if not IsInt(j) or j<0 or not IsInt(m) or m<0 then
        Error("j and m must be nonnegative integers");
    fi;
    s := SMExpTools;
    h := [1]; total := 1/Factorial(j);
    for k in [1..m] do
        v := 0;
        for i in [1..Minimum(k,Length(c))] do
            v := s.minus(v,s.times(c[i],h[k-i+1]));
        od;
        Add(h,v);
        total := s.plus(total,s.times(1/Factorial(k+j),v));
    od;
    return total;
end;

# Return all rational roots with multiplicity, or [] unless the monic
# polynomial splits completely over Q. All loops use exact integer arithmetic
# after scaling. No polynomial factorizer or recursion is needed.
SMExpTools.rationalRoots := function(c)
    local scale,p,i,coef,roots,bound,lo,hi,mid,quot,positiveShift;
    # In descending order, compute the coefficients of p(z+x) in place on
    # a copy. Each outer pass finalizes one coefficient, lowest degree first.
    positiveShift := function(poly,x)
        local b,width,j;
        b := ShallowCopy(poly);
        width := Length(b);
        while width > 1 do
            for j in [2..width] do
                b[j] := b[j] + x*b[j-1];
            od;
            if b[width] <= 0 then return false; fi;
            width := width-1;
        od;
        return true;
    end;

    # p(z) = scale^n * original(z/scale) is monic and integral.
    # A rational root of this scaled polynomial must be an integer.
    scale := 1;
    for coef in c do scale := LcmInt(scale,Denominator(coef)); od;
    p := [1];
    for i in [1..Length(c)] do Add(p,c[i]*scale^i); od;
    roots := [];
    while Length(p) > 1 do
        # If p splits, p(z+x) has strictly positive coefficients exactly
        # when x exceeds its largest root. Bisect the integer Cauchy bound.
        bound := 1 + Maximum(List(p,AbsInt));
        lo := -bound;
        hi := bound;
        while hi-lo > 1 do
            mid := lo + QuoInt(hi-lo,2);
            if positiveShift(p,mid) then hi := mid; else lo := mid; fi;
        od;
        # Verify the candidate and deflate one copy, including repeated roots.
        # A failed remainder rejects the entire candidate spectrum.
        quot := [1];
        for i in [2..Length(p)-1] do Add(quot,p[i]+lo*quot[i-1]); od;
        if p[Length(p)] + lo*quot[Length(quot)] <> 0 then return []; fi;
        Add(roots,lo/scale);
        p := quot;
    od;
    Sort(roots);
    return roots;
end;

# GAP uses row nullspaces. Rows of P satisfy P*A = D*P, hence
# exp(A) = P^(-1)*exp(D)*P. For a defective block use Hermite interpolation.
SMExpTools.fromRoots := function(a,roots)
    local s,n,ix,p,lam,x,rows,inv,r,i,j,k,w;
    s := SMExpTools; n := Length(a); ix := [1..n]; p := []; lam := [];
    for x in Set(roots) do
        rows := NullspaceMat(s.shift(a,x,s.minus));
        Append(p,rows);
        Append(lam,List(rows,row -> x));
    od;
    if Length(p)<>n then return s.spectral(a,roots); fi;
    inv := p^(-1); r := s.zeros(n);
    for k in ix do
        w := s.ex(lam[k]);
        for i in ix do
            for j in ix do
                r[i][j] := s.plus(r[i][j],s.times(inv[i][k]*p[k][j],w));
            od;
        od;
    od;
    return r;
end;

SMExpTools.block := function(a)
    local s,n,ix,d,upper,lower,b,basis,c,k,i,t,tr,ck,roots,r,w,x,y,h,q,g,delta;
    s := SMExpTools;
    n := Length(a); ix := [1..n]; d := List(ix,i -> a[i][i]);
    if n=1 then return [[s.ex(d[1])]]; fi;
    upper := ForAll(ix,i -> ForAll([1..i-1],j -> a[i][j]=0));
    lower := ForAll(ix,i -> ForAll([i+1..n],j -> a[i][j]=0));
    if upper or lower then
        r := s.spectral(a,d);
        for i in ix do r[i][i] := s.ex(d[i]); od;
        return r;
    fi;
    if n=2 then
        x := a[2][1]; y := a[1][2];
        if d[1]=d[2] and (s.minus(0,x)=y or s.minus(0,y)=x) then
            g := s.ex(d[1]);
            h := s.times(g,SMExpCos(s.atom(x)));
            t := s.times(g,SMExpSin(s.atom(x)));
            return [[h,s.minus(0,t)],[t,h]];
        fi;
    fi;
    b := IdentityMat(n); basis := []; c := [];
    # (zI-A)^(-1) = (B0*z^(n-1)+...+B_(n-1))/p(z).
    # At step k the old b is B_(k-1); shift always allocates fresh rows.
    for k in ix do
        Add(basis,b);
        t := s.product(a,b);
        tr := 0;
        for i in ix do tr := s.plus(tr,t[i][i]); od;
        ck := s.times(-1/k,tr);
        Add(c,ck);
        if k<n then b := s.shift(t,ck,s.plus); fi;
    od;
    if n<=8 and ForAll(a,row -> ForAll(row,IsRat)) then
        roots := s.rationalRoots(c);
        if Length(roots)=n then return s.fromRoots(a,roots); fi;
    fi;
    if n=2 then
        # B=A-hI has B^2=qI. C(q)=cosh(sqrt(q)) and
        # S(q)=sinh(sqrt(q))/sqrt(q) are Phi(0,0,-q) and Phi(1,0,-q).
        # Both are 1 at q=0, including for a nonzero nilpotent B.
        h := s.times(1/2,s.plus(d[1],d[2]));
        delta := s.times(1/2,s.minus(d[1],d[2]));
        q := s.plus(s.times(delta,delta),s.times(a[1][2],a[2][1]));
        g := s.ex(h); b := s.shift(a,h,s.minus); r := s.zeros(n);
        if q=0 then w := 1; t := 1;
        else
            w := SMExpPhi(V(0),V(0),s.atom(s.minus(0,q)));
            t := SMExpPhi(V(1),V(0),s.atom(s.minus(0,q)));
        fi;
        s.axpy(r,s.times(g,w),IdentityMat(n));
        s.axpy(r,s.times(g,t),b);
        return r;
    fi;
    r := s.zeros(n);
    for k in ix do
        if ForAll(c,e -> e=0) then w := 1/Factorial(k-1);
        else w := ApplyFunc(SMExpPhi,Concatenation([V(k-1)],List(c,s.atom))); fi;
        s.axpy(r,w,basis[k]);
    od;
    return r;
end;

SymbolicMatrixExp := function(a)
    local n,ix,r,seen,i,idx,head,u,v,b,s;
    if IsSPL(a) then a := MatSPL(a); fi;
    if not IsList(a) or Length(a)=0 then Error("expected a nonempty square matrix"); fi;
    n := Length(a); ix := [1..n]; s := SMExpTools;
    if not ForAll(ix,i -> IsBound(a[i]) and IsList(a[i]) and Length(a[i])=n
                      and ForAll(ix,j -> IsBound(a[i][j]))) then
        Error("expected a dense square list of rows");
    fi;
    a := List(a,row -> List(row,s.unwrap));
    if not ForAll(a,row -> ForAll(row,x -> IsCyc(x) or (IsRec(x) and IsBound(x.t)))) then
        Error("expected exact GAP numbers or SPIRAL scalar expressions");
    fi;
    # Connected components of the undirected nonzero pattern give independent
    # diagonal blocks even if their basis indices are interleaved.
    r := s.zeros(n); seen := List(ix,i -> false);
    for i in ix do
        if not seen[i] then
            idx := [i]; seen[i] := true; head := 1;
            while head <= Length(idx) do
                u := idx[head]; head := head+1;
                for v in ix do
                    if not seen[v] and (a[u][v]<>0 or a[v][u]<>0) then
                        seen[v] := true; Add(idx,v);
                    fi;
                od;
            od;
            Sort(idx);
            b := s.block(List(idx,u -> a[u]{idx}));
            for u in [1..Length(idx)] do
                for v in [1..Length(idx)] do r[idx[u]][idx[v]] := b[u][v]; od;
            od;
        fi;
    od;
    return r;
end;

# Run explicitly after Read(...). Checks literal rational answers and held
# SPIRAL nodes, including use of the caller's original fresh variable.
SymbolicMatrixExpSelfTest := function()
    local a,x,y,s,r;
    s := SMExpTools; x := var.fresh_t("x",TReal); y := var.fresh_t("y",TReal);
    a := [[0,2,0],[0,0,3],[0,0,0]];
    if SymbolicMatrixExp(a) <> [[1,2,3],[0,1,3],[0,0,1]] then Error("nilpotent"); fi;
    if SymbolicMatrixExp(Mat([[0,1],[0,0]])) <> [[1,1],[0,1]] then Error("SPL input"); fi;
    r := SymbolicMatrixExp([[x,y],[0,x]]);
    if r <> [[s.ex(x),s.times(s.ex(x),y)],[0,s.ex(x)]] then Error("Jordan"); fi;
    r := SymbolicMatrixExp([[0,-x],[x,0]]);
    if r <> [[SMExpCos(x),-SMExpSin(x)],[SMExpSin(x),SMExpCos(x)]] then Error("rotation"); fi;
    if SymbolicExpPhiSeries(1,[0,1],4) <> 1-1/6+1/120 then Error("Phi series"); fi;
    if SymbolicMatrixExp([[1,1],[-1,-1]]) <> [[2,1],[-1,0]] then
        Error("dense defective block");
    fi;
    r := SymbolicMatrixExp([[0,1,0],[0,0,1],[1,0,0]]);
    if r[1] <> List([0..2],j -> SMExpPhi(V(j),V(0),V(0),V(-1))) then
        Error("characteristic-polynomial formula");
    fi;
    if s.rationalRoots([-3,2]) <> [1,2] then Error("integer roots"); fi;
    if s.rationalRoots([-1/3,-5/12,1/6,0]) <> [-2/3,0,1/2,1/2] then
        Error("rational roots with multiplicity");
    fi;
    if s.rationalRoots([0,0,-1]) <> [] or s.rationalRoots([0,-2]) <> [] then
        Error("incomplete rational spectrum");
    fi;
    return true;
end;
