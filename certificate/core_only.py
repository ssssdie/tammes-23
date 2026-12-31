"""Standalone second proof of existence and strict core rigidity.

Only the Python standard library and 23 decimal triples are used.
By default use the supplement's rounded coordinates. Pass --reference FILE
to run instead on the unmodified coordinate file from Cohn's table.
There is no dependence on the elimination formulas, P, root boxes, or FLINT.
Decimal elimination SUGGESTS an approximate inverse. All decisions below
that step use integers and fractions. See the appendix in tammes23.pdf.
"""
import argparse
import csv
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

# The upper-neighbor lists in (2) of the paper, independently of the faces.
NEIGHBORS = [
    [4, 5, 6, 7, 12], [2, 6, 10, 14, 15], [3, 6, 10, 12],
    [10, 12, 18, 19], [6, 7, 11, 14], [7, 12, 18], [], [16],
    [9, 13, 18, 19], [13, 16, 20], [17], [14, 16, 20], [], [17, 19],
    [15], [21], [], [21], [], [], [21], []
]
E = [(i, j) for i, js in enumerate(NEIGHBORS) for j in js]
omit = (3, 12)
kept = [e for e in E if e != omit]
assert len(set(kept)) == len(kept) == 42
n = 67
S = 10**20            # scale of input triples and Jacobian
D = 10**32            # scale of the proposed inverse
rho = Q(1, 10**15)    # box half-width in all 67 scalar coordinates


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def cross(a, b):
    return [a[i]*b[j]-a[j]*b[i] for i, j in [(1, 2), (2, 0), (0, 1)]]


def preconditioner(J, scale=S):
    # No decimal approximation from here is trusted before the integer tests.
    n = len(J)
    with localcontext() as ctx:
        ctx.prec = 65
        A = [[Decimal(x)/scale for x in row] + [Decimal(i == k) for k in range(n)]
             for i, row in enumerate(J)]
        for k in range(n):
            m = max(range(k, n), key=lambda i: abs(A[i][k]))
            A[k], A[m] = A[m], A[k]
            r = A[k][k]
            A[k] = [x/r for x in A[k]]
            for i in range(n):
                if i != k and A[i][k]:
                    coeff = A[i][k]
                    A[i] = [x-coeff*y for x, y in zip(A[i], A[k])]
        return [[int((x*D).to_integral_value()) for x in row[n:]] for row in A]


def read_data(path):
    with path.open(encoding="utf-8") as f:
        rows = [[Q(token)*S for token in row] for row in csv.reader(f)]
    assert len(rows) == 23 and all(len(row) == 3 for row in rows)
    assert all(x.denominator == 1 for row in rows for x in row)
    return [[int(a) for a in row] for row in rows]


def check(path):
    # Distinguish core vertices by two rounds of neighbor-color refinement.
    # This also rules out counting the same labeled orbit more than once.
    adj = [[j for j in range(22) if (min(i,j), max(i,j)) in E]
           for i in range(22)]
    color = list(map(len, adj))
    assert min(color) == 3
    for _ in range(2):
        color = [(color[i], tuple(sorted(color[j] for j in row)))
                 for i, row in enumerate(adj)]
    assert len(set(color)) == 22
    X = read_data(path)
    c0 = 72284698486839966700  # scaled by S
    assert Q(7, 10) < Q(c0, S)-rho < Q(c0, S)+rho < Q(3, 4)
    J, F = [], []
    for i in range(22):
        u = [0]*n
        u[3*i:3*i+3] = [2*x for x in X[i]]
        J.append(u)
        F.append(dot(X[i], X[i])-S*S)

    def grad(i, j):
        row = [0]*n
        row[3*i:3*i+3] = X[j]
        row[3*j:3*j+3] = X[i]
        row[-1] = -S
        return row

    for i, j in kept:
        J.append(grad(i, j))
        F.append(dot(X[i], X[j])-S*c0)
    for k in range(3):
        row = []
        for x in X[:22]:
            for j in range(3):
                row.append(cross(x, [int(j == r) for r in range(3)])[k])
        J.append(row+[0])
        F.append(0)
    assert len(J) == len(F) == n and all(len(u) == n for u in J)
    M = preconditioner(J)

    # J/S is the Jacobian at the center and F/S^2 is the residual.
    cols = list(zip(*J))
    residual = max(abs(dot(row, F)) for row in M)
    eta = Q(residual, D*S*S)
    L = Q(max(sum(map(abs, row)) for row in M), D)
    defect = max(sum(abs(dot(row, col)-int(i == j)*D*S)
                     for j, col in enumerate(cols)) for i, row in enumerate(M))
    delta = Q(defect, D*S)
    kappa = delta + 6*rho*L
    assert eta < Q(134, 10**18) and L < 124 and delta < Q(4, 10**31)
    assert kappa < Q(75, 10**14)
    assert kappa < 1 and eta + kappa*rho < rho
    print("Exact contraction: eta = %.8g; L = %.8g; delta = %.8g; kappa = %.8g"
          % (eta, L, delta, kappa))

    # Independent reflection test: det(0,6,4) and det(2,6,1) have opposite signs.
    # Every coordinate is bounded by 1; changing one triple product costs <=3*rho.
    def det(i, j, k):
        return Q(dot(X[i], cross(X[j], X[k])), S**3)
    assert det(0, 6, 4) < -18*rho and det(2, 6, 1) > 18*rho
    # Reversing the seed handedness gives the other three triangle signs
    # of the construction too, without invoking a graph embedding algorithm.
    assert all(det(*tri) < -18*rho for tri in ((4,14,11),(1,15,14),(8,13,19)))
    assert all(abs(z) < S*(1-rho) for row in X for z in row)
    # At the exact solution all nonedges are separated.  Point 22 is the
    # normalized final stored vector, whose coordinate change is < rho.
    assert abs(Q(dot(X[-1], X[-1]), S**2)-1) < rho
    for i, j in combinations(range(23), 2):
        val = Q(dot(X[i], X[j]), S**2)
        assert val + 6*rho < Q(3, 4)
        if (i, j) not in E:
            assert val + 7*rho < Q(c0, S)-Q(19, 10**6)

    # Dual solve with prescribed weight 1/127 on the omitted rim edge.
    # b0 below is scaled by 127*S.  The error is measured in 1-norm.
    weight = Q(1, 127)
    b0 = [-x for x in grad(*omit)]
    b0[-1] -= 127*S
    y0 = [Q(dot(col, b0), D*127*S) for col in zip(*M)]
    bnorm = Q(sum(map(abs, b0)), 127*S)
    err = L*(kappa*bnorm + 6*rho*weight)/(1-kappa)
    minwt = min(weight, min(y0[22:64])-err)
    assert err < Q(1, 10**10) and minwt > Q(3, 10000)
    print("Exact dual bound: error <= %.8g; every stress weight > 0.0003" % err)
    print("PASS: standalone 67-variable existence and strict core rigidity checks.")
    # One exact step from the box centre. The distance in max norm from
    # its image to the fixed point is at most kappa*rho.
    center = [Q(t, S) for row in X[:22] for t in row] + [Q(c0, S)]
    return [z-Q(dot(r, F), D*S*S) for r, z in zip(M, center)], kappa*rho


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", type=Path,
                        default=Path(__file__).resolve().parent / "data" / "seed.csv")
    check(parser.parse_args().reference)
