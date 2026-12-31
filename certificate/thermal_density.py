"""Exact independence witnesses for the steep-energy minimizers.

Ranks are over the indicated finite fields. No floating-point null-space
or integer-relation search is used. See selection.tex, Exponential twists.
The label 22 here is the pole (label 25 in the angular certificate).
"""
from itertools import combinations
from flint import (arb, arb_mat, nmod_mat, nmod_poly, fmpz_mod_poly_ctx,
                   fq_default_ctx, fq_default_poly_ctx)
from angular import place, coeffs, rank
from geometry import E, FAN, Model, Rat, RING, edge

# Indices 0 to 163 in strictly increasing order of the unshifted rates.
# The two relations are integer combinations summing to zero among c-d_i.
REL = {
    78: {78:1, 1:2, 28:-2},
    82: {82:8, 1:40, 11:32, 13:66, 14:40, 25:142, 27:18, 28:-138, 29:-48,
         49:-64, 50:44, 51:-39, 53:-10, 68:-69, 76:-8, 79:-6, 80:88},
}
JOINT = tuple(k for k in range(88) if k not in REL)
CLASSIFIER = tuple(k for k in range(91) if k not in REL)
RIESZ = (38, 54, 56, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74,
         76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96,
         97, 98, 99, 103, 104, 106, 107)
FREE = (3, 4)


def partition(y, rep):
    # Use the proved equalities, not numerical clustering.
    groups = {}
    for i,j in combinations(range(23), 2):
        if (i,j) not in E:
            key = rep[i, j if j < 22 else 25]
            groups.setdefault(key, []).append((i,j))

    def value(g):
        i,j = g[0]
        return y[i].dot(y[j])

    G = sorted(groups.values(), key=value, reverse=True)
    assert len(G) == 164 and all(value(a) > value(b) for a,b in zip(G,G[1:]))
    assert all(len({j == 22 for _,j in g}) == 1 for g in G)
    assert G[0] == [(5,22),(9,22),(16,22)]
    assert [G[k] for k in FREE] == [[(7,22)],[(8,22)]]
    assert not y[22].dot(y[7].cross(y[8])).contains(0)
    return G


def defect(A):
    # A midpoint inverse only proposes a left multiplier.  The full
    # ball product proves nonsingularity even for ill-scaled columns.
    n = A.nrows()
    assert n == A.ncols()
    R = arb_mat([[x.mid() for x in row] for row in A.tolist()]).inv()
    B = R*A
    err = max(sum(abs(B[i,j]-int(i==j)) for j in range(n)).upper()
              for i in range(n))
    assert err < arb("1e-20"), err
    return err


def feature_directions(c, y, basis, slopes, G, split_data):
    """The 89 stationarity covectors in the 46-site classifier problem."""
    b, r, q = split_data
    # Tangent frames: omit an axis with a nonzero normal component.
    # The actual choice is immaterial. Test the minor by a strict bound.
    V = arb_mat(69, 46)
    for i in range(23):
        p = next(a for a in range(3) if abs(y[i][a]) > arb("0.5"))
        for j, a in enumerate(k for k in range(3) if k != p):
            for d in range(3):
                V[3*i+d,2*i+j] = int(d == a)-y[i][a]*y[i][d]

    def add(z, i, j, weight, sign):
        for a in range(3):
            z[3*i+a] += sign*weight*y[j][a]
            z[3*j+a] += weight*y[i][a]

    def row_reaction(row):
        z = [arb(0)]*69
        for (i,j), weight in zip(E,q):
            add(z, i, j, -weight*(row[i]-row[j])/2, -1)
        return z

    A = []
    for k in CLASSIFIER:
        # Divide each row by a common positive exponential for scaling.
        s0 = slopes[G[k][0]]
        z = [arb(0)]*69
        h = [arb(0)]*69
        dr = [arb(0)]*23
        for i,j in G[k]:
            a = ((slopes[i,j]-s0)/(1-c)).exp()
            dr[i] += a
            dr[j] += a
            u = y[i].dot(b[j])-y[j].dot(b[i])-(r[i]-r[j])/2
            add(z, i, j, a, 1)
            add(h, i, j, a*u, -1)
        h = [x+y0 for x,y0 in zip(h,row_reaction(dr))]
        A.append((arb_mat([z])*basis).entries() + (arb_mat([h])*V).entries())
    A = arb_mat(A)
    diag = defect(A)
    unit = [arb(0)]*43+(arb_mat([row_reaction(r)])*V).entries()
    coeff = A.transpose().solve(arb_mat([[t] for t in unit])).entries()
    assert A.nrows() == 89 and all(abs(v) > arb("1e-13") for v in coeff)
    print("  46-site stationarity: order 89, inverse defect", diag.str(12),
          "smallest absolute replacement coefficient", min(map(abs,coeff)).str(14))


def gradients(c, y, T, slopes, G, split_data):
    # Extend the core slice by the projections of x_7 and x_8 onto p^perp.
    B = arb_mat(69,43)
    for i in range(66):
        for j in range(41):
            B[i,j] = T[i,j]
    for i in range(3):
        for j,k in enumerate((7,8)):
            B[66+i,41+j] = y[k][i]-y[k].dot(y[22])*y[22][i]

    def row(group, weighted):
        v = [arb(0)]*69
        for i,j in group:
            a = (slopes[i,j]/(1-c)).exp() if weighted else arb(1)
            for b in range(3):
                v[3*i+b] += a*y[j][b]
                v[3*j+b] += a*y[i][b]
        return (arb_mat([v])*B).entries()

    # Joint Gaussian and pair-tail test, *same* exponential variables.
    M = []
    for k in JOINT:
        i,j = G[k][0]
        a = ((1-c)/(1-y[i].dot(y[j]))).sqrt()
        v = row(G[k],True)
        M.append(v+[a*u for u in v])
    d1 = defect(arb_mat(M))
    # Riesz: at a singleton positive common factors can be suppressed.
    assert all(len(G[k]) == 1 for k in RIESZ+FREE)
    d2 = defect(arb_mat([row(G[k],False) for k in RIESZ+FREE]))
    print("  joint (86) and Riesz (43) inverse defects:", d1.str(12),d2.str(12))
    feature_directions(c, y, B, slopes, G, split_data)


def identities(G):
    # Both exceptional rows are consequences of the rational construction
    # before imposing either closure equation.
    C,T = RING.gens()
    m = Model(Rat(C),Rat(T))
    # The fan-only stress Z in the entropy equation. Check each tangent
    # equilibrium in basis coordinates as a rational function of c.
    c = m.c
    rim = -(1+c)/(2*c)
    end = -(3*c+1)*(c+1)/(2*(c*c-2*c-1))
    Z = {}
    for hub,chain,s in [(0,(6,4,7,5,12),-1),(2,(6,1,10,3,12),1)]:
        for j,i in enumerate(chain):
            Z[edge(hub,i)] = end*s if j in (0,4) else Rat(s)
        for i,j in zip(chain,chain[1:]):
            Z[edge(i,j)] = rim*s
    assert set(Z) == FAN
    for i in set(k for e in FAN for k in e):
        force = m.x[i]*0
        for e,z in Z.items():
            if i in e:
                force += (m.x[sum(e)-i]-m.x[i]*c)*z
        assert all(not v.n for v in force)
    for k,rel in REL.items():
        assert k == max(rel) and rel[k] != 0
        total = Rat(0)
        for r,z in rel.items():
            i,j = G[r][0]
            assert j < 22
            total += z*(m.c-m.dot(m.x[i],m.x[j]))
        assert not total.n


def additive(polynomials, G):
    # P mod 29 has degrees 1,1,1,2,4,579 (already proved by algebra_check).
    # Work at its large unramified factor, in the field with 29^579 elements.
    F,H,P = polynomials
    p = 29
    A = nmod_poly([int(v) % p for v in P],p)
    X = nmod_poly([0,1],p)
    small = A.gcd(X.pow_mod(p**4,A)-X)
    f,rem = divmod(A,small)
    assert not rem and f.degree() == 579 and f.gcd(A.derivative()).degree() == 0
    f = f*(1/f.leading_coefficient())
    mod = fmpz_mod_poly_ctx(p)([int(v) for v in f])
    K = fq_default_ctx(modulus=mod, fq_type="FQ_NMOD")
    R = fq_default_poly_ctx(K)

    def specialize(A):
        a,b = A.degrees()
        return R([K([int(A[i,j]) % p for i in range(a+1)]) for j in range(b+1)])

    a,b = specialize(F),specialize(H)
    g = a.gcd(b)
    assert a.degree() == 4 and g.degree() == 1
    c,t = K.gen(),-g[0]/g[1]
    m = Model(c,t)
    assert m.f == 0 and m.h == 0 and m.complete() != 0
    x = m.x
    assert all(m.dot(v,v) == 1 for v in x)
    assert all(m.dot(x[i],x[j]) == c for i,j in E)
    u = m.K(x[9]-x[5],x[16]-x[5])
    assert m.dot(u,u) != 0
    # Separate the coefficients of 1 and 1/sqrt(U) BEFORE reducing.
    rows = []
    for k in CLASSIFIER:
        i,j = G[k][0]
        a,b = (c-m.dot(x[i],x[j]),K(0)) if j < 22 else (c,m.dot(x[i],u))
        rows.append(list(map(int,a.to_list()+b.to_list())))
    assert all(len(v) == 2*579 for v in rows)
    assert CLASSIFIER[:86] == JOINT
    assert nmod_mat(rows,p).rank() == len(CLASSIFIER) == 89
    identities(G)
    print("  first 91 Gaussian rates: rank 89 modulo 29; both identities exact.")


def constant_stresses(m,p):
    """Recover the 25 fixed weights by full-rank modular equilibrium."""
    R = [[0]*44 for _ in range(68)]
    for l,(i,j) in enumerate(E):
        for a,b in ((i,j),(j,i)):
            force = m.x[b]-m.x[a]*m.c
            for q in range(3):
                R[3*a+q][l] = int(force[q])
        R[66][l] = 1
    R[66][43] = 1
    R[67][E.index((2,10))] = 1
    B,d = nmod_mat(R,p).rref()
    assert d == 43 and all(B[j,j] == 1 for j in range(43))
    w = [int(B[i,43]) for i,e in enumerate(E) if e not in FAN]
    assert len(w) == 25 and all(w)
    return w


def multiplicative(polynomials, places, G):
    F,H,P = polynomials
    polys = coeffs(F),coeffs(H),[int(v) for v in P]
    cols = [0]*len(G)
    stresses = [0]*25
    count = 0
    for p,r,t,_ in places:
        m,_ = place(polys,p,r,t)
        for j,w in enumerate(constant_stresses(m,p)):
            stresses[j] = 2*stresses[j]+int(pow(w,(p-1)//2,p) == p-1)
        x = m.x
        u = m.K(x[9]-x[5],x[16]-x[5])
        U = m.dot(u,u)
        if pow(int(U),(p-1)//2,p) != 1:
            continue
        root = U.sqrt()
        assert root*root == U and U != 0
        for sign in (1,-1):
            y = x + [u*sign/root]
            h = m.dot(y[5],y[22])
            assert 1-h != 0 and 1-m.c != 0
            for k,group in enumerate(G):
                i,j = group[0]
                d = m.dot(y[i],y[j])
                # q uses the original rate. For the other pole terms the
                # exponent is relative to h, as in the divided equations.
                ratio = (1-d)/(1-(h if j == 22 and k != 0 else m.c))
                assert ratio != 0
                bit = pow(int(ratio),(p-1)//2,p)
                assert bit in (1,p-1)
                cols[k] = 2*cols[k]+int(bit != 1)
            count += 1
    assert rank(stresses) == 25
    print("  fixed equilibrium weights: 25 independent square classes.")
    I = set(RIESZ+FREE)
    d = rank(cols)
    rest = rank([v for k,v in enumerate(cols) if k not in I])
    assert (count,d,rest,len(I)) == (236,127,84,43)
    print("  Riesz square signatures:",count,"rows; ranks",d,"and",rest,
          "after deleting the 43 selected columns.")


def check(c, x, pole, basis, slopes, polynomials, angular_data, split_data):
    print("Exponential twists")
    reps, places = angular_data
    y = x+[pole]
    groups = partition(y,reps)
    gradients(c,y,basis[1],slopes,groups,split_data)
    additive(polynomials,groups)
    multiplicative(polynomials,places,groups)
    print("PASS: joint twist certificates in 86 + 43 and 89 + 43 shape directions.")
