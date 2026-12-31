"""A sharp one-sided condition number, and all positions of the 23rd point."""
from itertools import combinations
from flint import arb, arb_mat, fmpq
from geometry import E, FAN, Vec


def sqnorm(x):
    return sum(v*v for v in x)


def dist_deg(x, y):
    return x.dot(y).acos()*180/arb.pi()


def stability(c, X, *, with_matrices=False):
    """Build the inverse on the rotation-orthogonal tangent slice."""
    n = len(X)
    R = arb_mat(len(E), 3*n)
    for k, (i, j) in enumerate(E):
        for t in range(3):
            R[k, 3*i+t], R[k, 3*j+t] = X[j][t], X[i][t]
    a, b = E.index((2, 10)), E.index((8, 19))
    assert E[a] in FAN and E[b] not in FAN
    I = [k for k in range(len(E)) if k not in (a, b)]
    B = arb_mat(3*n, 3*n)
    for row, k in enumerate(I):
        for j in range(3*n):
            B[row, j] = R[k, j]
    for i, x in enumerate(X):
        for j in range(3):
            B[41+i, 3*i+j] = x[j]  # radial constraints
            e = Vec(int(r == j) for r in range(3))
            for k, v in enumerate(x.cross(e)):
                B[63+k, 3*i+j] = v  # sum x_i cross v_i = 0
    det = B.det()
    assert arb("2.6406e-7") < det < arb("2.6407e-7")
    T = B.solve(arb_mat([[int(i == j) for j in range(41)] for i in range(66)]))
    W = R*T
    w = [arb(1) for _ in E]
    for j, k in enumerate(I):
        w[k] = -W[a, j] - W[b, j]
    total = sum(w)
    w = [z/total for z in w]
    assert all(z > fmpq(37, 100000) for z in w)
    assert w[b] < fmpq(371, 1000000)
    # As a further check, replacing any non-fan row by row b is nonsingular.
    assert all(not W[b, j].contains(0) for j, k in enumerate(I) if E[k] not in FAN)
    U = [sum(row) for row in T.tolist()]
    C = sqnorm(U).sqrt()
    assert arb("9006.91228") < C < arb("9006.91229")
    vertices = [U]+[[U[i] - T[i, j]/w[k] for i in range(66)]
                    for j, k in enumerate(I)]
    lengths = [sqnorm(z).sqrt() for z in vertices[1:]]
    assert all(d < 6000 for d in lengths)
    # These equalities are exact consequences of the fan identity and stress;
    # the following interval checks are only consistency checks.
    assert (sum(W.tolist()[a])-1).contains(0)
    assert (sum(W.tolist()[b])-1+1/w[b]).contains(0)
    gamma = 1/C
    H = ((1+c)**2 + gamma**2).sqrt()
    D0 = (2 - 2*(1+c)/H).sqrt()
    Dstar = 2*gamma/H
    barrier = H-(1+c)
    assert Dstar > fmpq(1288, 10**7)
    assert barrier > fmpq(35, 10**10)
    print("Local geometry")
    print("  det B:", det.str(14), "normalized w_b:", w[b].str(18))
    print("  sharp C:", C.str(25), "max other length:", max(lengths).str(16))
    print("  D0:", D0.str(15), "Dstar:", Dstar.str(15), "barrier:", barrier.str(15))
    if with_matrices:
        return w, vertices, (I, T, W)
    return w, vertices


def polytope(c, X):
    # Strictly positive barycentric coordinates in a nonsingular tetrahedron
    # prove boundedness of the polar. No decision on a zero minor is needed.
    tet = [9, 10, 11, 12]
    M = arb_mat([list(X[i]) + [1] for i in tet]).transpose()
    assert not M.det().contains(0)
    lambdas = M.solve(arb_mat([[0], [0], [0], [1]])).entries()
    assert all(s > fmpq(249, 1000) for s in lambdas)
    vertices = {}
    for indices in combinations(range(22), 3):
        a, b, d = (X[i] for i in indices)
        det = a.dot(b.cross(d))
        if det.contains(0):
            continue
        point = (b.cross(d) + d.cross(a) + a.cross(b))*(c/det)
        if all(x.dot(point) < c-fmpq(2, 10000)
               for j, x in enumerate(X) if j not in indices):
            vertices[indices] = point
    # Euler's bound 2f-4 <= 40 proves completeness, even if some triples
    # were numerically undecided or represented singular systems.
    assert len(vertices) == 40
    return vertices


def chamber(c, X):
    V = polytope(c, X)
    key = (5, 9, 16)
    w = V[key]
    W = sqnorm(w).sqrt()
    assert arb("1.00002751") < W < arb("1.00002752")
    assert all(sqnorm(v).sqrt() < arb("0.999186") for k, v in V.items() if k != key)
    neighbors = [k for k in V if len(set(k) & set(key)) == 2]
    assert sorted(neighbors) == [(5, 7, 16), (5, 8, 9), (9, 16, 20)]
    pole = w/W
    # An enlarged free-point chamber for the quantitative retraction.
    # At level c+10^-6 the entire polar is just a dilation.
    factor = 1 + fmpq(1,10**6)/c
    assert c-c/W > fmpq(198,10**7)
    assert all(sqnorm(v*factor) < 1 for k, v in V.items() if k != key)
    corners = {}
    for k in neighbors:
        v = V[k]
        d = v-w
        b = w.dot(d)
        a = sqnorm(d)
        e = sqnorm(w)-1
        t = e/(-b+(b*b-a*e).sqrt())
        assert 0 < t < 1
        ij = tuple(sorted(set(k) & set(key)))
        corners[ij] = w+d*t
        # Cut the dilated edge by the sphere; use the analogous smaller root.
        start, step = w*factor, d*factor
        e1 = sqnorm(start)-1
        b1 = start.dot(step)
        pos = e1/(-b1+(b1*b1-sqnorm(step)*e1).sqrt())
        assert 0 < pos < 1
        assert sqnorm(start+step*pos-pole) < fmpq(1,4000)**2
    ds = {pair: dist_deg(corners[pair[0]], corners[pair[1]])
          for pair in combinations(sorted(corners), 2)}
    diameter = ds[((5, 9), (5, 16))]
    assert all(dist < diameter for pair, dist in ds.items()
               if pair != ((5, 9), (5, 16)))
    assert arb("0.01572820") < diameter < arb("0.01572821")
    clearance = ((c/W).acos()-c.acos())*180/arb.pi()
    assert arb("0.00164892") < clearance < arb("0.00164894")
    print("Chamber")
    print("  40 vertices; outer norm:", W.str(23))
    print("  other norms at most:", max(sqnorm(v).sqrt() for k, v in V.items()
                                        if k != key).str(19))
    print("  best extra angle (deg):", clearance.str(19))
    print("  enlarged chamber: chordal radius about p < 1/4000")
    for pair, angle in ds.items():
        print(" ", pair, "degrees:", angle.str(19))
    return pole, corners


def full_metric(c, X, pole, corners, vertices):
    """Normal-cone bounds for distance to the full optimal set, including rotations."""
    assert len(vertices) == 42 and len(X) == 22
    J = arb_mat([[22*int(i == j) - sum(x[i]*x[j] for x in X)
                  for j in range(3)] for i in range(3)])
    assert J.det() > 0
    # Moment bound for the ambient normal-chord estimate.
    for k in (1, 2, 3):
        assert arb_mat([[16*int(i==j)-J[i,j] for j in range(k)]
                        for i in range(k)]).det() > 0
    sides = (5, 9, 16)
    cap = []
    for z in vertices:
        norm2 = sqnorm(z)
        for i in sides:
            b = 4-pole.dot(z[3*i:3*i+3])
            value = norm2 + (b.max(arb(0))**2)/(1-c*c)
            assert value < 9038**2
            cap.append(value)
    print("Full optimal-set distance")
    print("  upper bound from single supports:", max(cap).sqrt().str(15))
    for key in combinations(sides, 2):
        y = corners[key]
        i, j = key
        assert (1+X[i].dot(X[j]))/2-c*c > fmpq(1,11)**2
        N = arb_mat([list(X[a]-y*c) for a in key])
        R = arb_mat([list(y.cross(X[a])) for a in key])
        G = N*N.transpose()+R*J.solve(R.transpose())
        assert G[0,0] > 0 and G.det() > 0
        ratios = []
        for k, z in enumerate(vertices):
            b = arb_mat([[1-y.dot(z[3*a:3*a+3])] for a in key])
            u = G.solve(b)
            value = sqnorm(z)+(b.transpose()*u)[0,0]
            if k:
                assert value < 7500**2
                ratios.append(value)
            elif key == (5, 9):
                assert b[0,0] < 0 and b[1,0] < 0
            elif key == (9, 16):
                assert b[0,0] < 0 and G[0,1] > 0
            else:
                assert key == (5, 16) and u[0,0] > 0 and u[1,0] > 0
                C = value.sqrt()
                assert arb("9048.04355") < C < arb("9048.04356")
                print("  sharp C_all:", C.str(27))
                print("  active multipliers:", u[0,0].str(18), u[1,0].str(18))
        print(" ",key,"other 41 vertices, unrestricted bound:",max(ratios).sqrt().str(16))
