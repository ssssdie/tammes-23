"""Interval proof of the 23-label classifier/feature splitting.

Inputs are the algebraically certified core and pole, positive pole weights,
and the interval entropy maximizer. No optimization is performed here.
"""
from itertools import combinations
import csv

from flint import arb, arb_mat, fmpq
from geometry import E, Vec


def column(a):
    return arb_mat([[x] for x in a])


def check(c, y, S, gamma, w, F, export=None):
    assert len(y) == 23 and len(E) == len(w) == 43 and tuple(S) == (5, 9, 16)
    q = [F*x for x in w]
    r = [arb(0) for _ in y]
    # The upper left block is the quadratic cost. The last 65 rows
    # prescribe 43 oriented differences and 22 tangencies.
    n = 66+43+22
    B = arb_mat(n, n)
    for a, (i, j) in enumerate(E):
        r[i] += q[a]
        r[j] += q[a]
        for k in range(3):
            I, J = 3*i+k, 3*j+k
            B[I, J] = B[J, I] = -q[a]
            B[66+a, I] = B[I, 66+a] = -y[j][k]
            B[66+a, J] = B[J, 66+a] = y[i][k]
    for i in range(22):
        for k in range(3):
            B[3*i+k, 3*i+k] = (2-c)*r[i]
            B[109+i, 3*i+k] = B[3*i+k, 109+i] = y[i][k]
    d = [r[i]-r[j] for i, j in E]
    rhs = column([0]*66+[x/2 for x in d]+[0]*22)
    # Check the proposed inverse separately; the linear solve then
    # encloses the unique minimizer with its Lagrange multipliers.
    mid = arb_mat([[B[i,j].mid() for j in range(n)] for i in range(n)])
    B1 = mid.inv()*B
    defect = max(sum(abs(B1[i,j]-int(i==j)) for j in range(n)).upper() for i in range(n))
    assert defect < arb("1e-20")
    sol = B.solve(rhs).entries()
    b = [Vec(sol[3*i:3*i+3]) for i in range(22)]
    p = y[22]
    target = [r[i]/2 + p.dot(b[i]) for i in S]
    shift = sum(g*x for g, x in zip(gamma, target))
    mat = arb_mat([list(y[i]) for i in S])
    b.append(Vec(mat.solve(column([x-shift for x in target])).entries()))
    assert all(b[i].dot(y[i]).contains(0) for i in range(23))
    assert all((b[j].dot(y[i])-b[i].dot(y[j])-x/2).contains(0)
               for (i, j), x in zip(E, d))
    lengths = [u.dot(u).sqrt() for u in b]
    assert all(x > fmpq(155, 100) and x < 19 for x in lengths)
    gaps = [abs(u-v) for u, v in combinations(lengths, 2)]
    assert all(g > fmpq(56, 1000) for g in gaps)
    dipoles, triples = [], []
    for i, j in combinations(range(23), 2):
        u, v = b[i].dot(y[j]), b[j].dot(y[i])
        dipoles.extend(map(abs, (u, v, u+v, u-v)))
        normal = y[i].cross(y[j])
        triples.extend((abs(b[i].dot(normal)), abs(b[j].dot(normal))))
    assert len(dipoles) == 1012 and all(g > fmpq(67, 100000) for g in dipoles)
    assert len(triples) == 506 and all(g > fmpq(16, 1000) for g in triples)
    rho = sum(x*x for x in r)/4
    gain = sum(v*x*x for v,x in zip(q,d))/8
    assert abs(rho-arb("50.74464894433467155")) < arb("1e-17")
    assert abs(gain-arb("6.62795585984869523")) < arb("1e-17")
    print("Classifier and feature splitting")
    print("  KKT order", n, "inverse defect", defect.str(12))
    print("  row correction", rho.str(24), "gain", gain.str(24))
    print("  shortest", min(lengths).str(18), "longest", max(lengths).str(18))
    print("  length gap", min(gaps).str(14), "product gap", min(dipoles).str(14),
          "determinant", min(triples).str(14))
    if export:
        with (export/"splitting.csv").open("w", encoding="ascii", newline="") as f:
            out = csv.writer(f)
            out.writerow(["i", "row_sum", "bx", "by", "bz", "norm"])
            for i in range(23):
                nums = [r[i], *b[i], lengths[i]]
                assert all(x.rad() < arb("1e-29") for x in nums)
                out.writerow([i, *(x.str(25, radius=False) for x in nums)])
    print("PASS: classifier/feature response and separation of 1035 distances.")
    return b, r, q
