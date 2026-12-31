"""Standard-library route to EVERY geometric input of the global search.

No resultant, algebraic root guesses, FLINT, or external coordinates.
See Appendix A.  This does not run the global subdivision; use parallel.py
afterwards, on the same certificate/data/cover.txt.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path

from core_only import E, D, check, dot, cross, preconditioner
from mesh import M, S, DATA, read_cover, verify_mesh

# Closed intervals with endpoints on a grid of denominator D = 10^32.
# The constructor takes *scaled* integers. Enclosures use no machine floats.
class I:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        assert type(lo) is int and type(self.hi) is int and lo <= self.hi

    @staticmethod
    def box(center, radius):
        return I(int((center-radius)*D//1), -int(-(center+radius)*D//1))

    def __add__(a, b):
        if type(b) is int:
            return I(a.lo+b*D, a.hi+b*D)
        return I(a.lo+b.lo, a.hi+b.hi)

    __radd__ = __add__

    def __neg__(a):
        return I(-a.hi, -a.lo)

    def __sub__(a, b):
        return a + (-b)

    def __rsub__(a, b):
        return -a + b

    def __mul__(a, b):
        if type(b) is int:
            return I(a.lo*b, a.hi*b) if b >= 0 else -a*(-b)
        t = (a.lo*b.lo, a.lo*b.hi, a.hi*b.lo, a.hi*b.hi)
        return I(min(t)//D, -(-max(t)//D))

    __rmul__ = __mul__

    def __truediv__(a, b):
        if type(b) is int:
            b = I(b*D)
        assert b.lo > 0 or b.hi < 0
        return a * I(D*D//b.hi, -(-D*D//b.lo))

    def sqrt(a):
        assert a.lo >= 0
        return I(isqrt(a.lo*D), isqrt(a.hi*D)+1)

    def above(self, a):
        return self.lo > D*a

    def below(self, a):
        return self.hi < D*a

    def abs_upper(self):
        return max(-self.lo, self.hi)

    def floor(self):
        n = self.lo//D
        assert self.above(n) and self.below(n+1)
        return n

    def nearest(self):
        return (self+I(D//2)).floor()


def tangent_matrix(X, edges):
    result = []
    for i, j in edges:
        row = [I(0)]*66
        row[3*i:3*i+3] = X[j]
        row[3*j:3*j+3] = X[i]
        result.append(row)
    return result


def local_bound(c, X):
    """Use a second Neumann bound, now for the rotation-orthogonal slice."""
    a, b = (2, 10), (8, 19)
    kept = [e for e in E if e != a and e != b]
    B = tangent_matrix(X, kept)
    for i in range(22):
        row = [I(0)]*66
        row[3*i:3*i+3] = X[i]
        B.append(row)
    for j in range(3):
        B.append([cross(x, [int(k == t) for t in range(3)])[j]
                  for x in X for k in range(3)])
    assert len(B) == 66 and all(len(row) == 66 for row in B)
    A = preconditioner([[(x.lo+x.hi)//2 for x in row] for row in B], D)
    L = max(sum(map(abs, row)) for row in A)
    # All A entries represent integer multiples of 1/D. Form D*I - A*B
    # with scaled integer A.  Interval endpoints introduce another factor D.
    cols = list(zip(*B))
    defect = max(sum((dot(r, col)-int(i == j)*D).abs_upper()
                     for j, col in enumerate(cols)) for i, r in enumerate(A))
    assert Q(defect, D*D) < Q(1, 10**20) and L < 20000*D
    err = (defect*L + D*D-defect-1)//(D*D-defect)
    assert err < D//10**15
    T = [[I(z-err, z+err) for z in row[:41]] for row in A]
    r, s = tangent_matrix(X, [a, b])
    weights = [-dot(col, [v+w for v, w in zip(r, s)]) for col in zip(*T)]
    total = 2+sum(weights)
    weights = [z/total for z in weights+[I(D), I(D)]]
    assert all(z.above(Q(37, 100000)) for z in weights)
    u = [sum(row) for row in T]
    C2 = dot(u, u)
    assert C2.above(Q(900691228, 100000)**2)
    assert C2.below(Q(900691229, 100000)**2)
    vertices = [u]
    for j in range(41):
        v = [z-row[j]/weights[j] for z, row in zip(u, T)]
        assert dot(v, v).below(6000**2)
        vertices.append(v)
    # D_*^2 = 4 / (1 + C^2 (1+c)^2)
    assert ((1+C2*(1+c)*(1+c))*1288**2).below(4*10**14)
    print("Rational inverse: positive stress, sharp constant and isolation radius certified.")
    return vertices


def polar(c, X):
    """Use signed minors for positive spanning; intersect three planes at a time."""
    def det(a, b, d):
        return dot(a, cross(b, d))

    tet = X[9:13]
    cof = [(-1)**j*det(*(tet[:j]+tet[j+1:])) for j in range(4)]
    assert all(x.above(0) for x in cof) or all(x.below(0) for x in cof)
    V = {}
    for label in combinations(range(22), 3):
        a, b, d = [X[i] for i in label]
        den = det(a, b, d)
        if den.lo <= 0 <= den.hi:
            continue
        v = [sum(z)*c/den for z in zip(cross(b, d), cross(d, a), cross(a, b))]
        if all((dot(v, X[i])-c).below(0) for i in range(22) if i not in label):
            V[label] = v
    assert len(V) == 40
    index = (5, 9, 16)
    w = V[index]
    assert dot(w, w).above(1)
    W = dot(w, w).sqrt()
    p = [z/W for z in w]
    high = c+I(D//10**6)
    dilation = high/c
    assert (c-c/W).above(Q(198, 10**7))
    corners = {}
    for k, v in V.items():
        if k == index:
            continue
        assert (dot(v, v)*dilation*dilation).below(1)
        pair = tuple(sorted(set(k) & set(index)))
        if len(pair) != 2:
            continue
        # Independently solve the two plane equations on the unit sphere.
        # The intersection of the two small circles has two branches.
        a, b = [X[i] for i in pair]
        n = cross(a, b)
        assert pair not in corners
        for level in (c, high):
            q = [level*(a[j]+b[j])/(1+dot(a, b)) for j in range(3)]
            height = ((1-dot(q, q))/dot(n, n)).sqrt()
            choices = [[x+sign*height*y for x, y in zip(q, n)] for sign in (-1, 1)]
            ok = [z for z in choices
                  if all((dot(X[i], z)-level).below(0) for i in range(22) if i not in pair)]
            assert len(ok) == 1
            diff = [x-y for x, y in zip(ok[0], p)]
            assert dot(diff, diff).below(Q(1, 4000)**2)
            if level is c:
                corners[pair] = ok[0]
    assert sorted(corners) == [(5, 9), (5, 16), (9, 16)]
    print("Rational polar: 40 vertices; unique outer vertex (5,9,16); both chambers certified.")
    return p, corners


def all_point_bound(c, X, pole, corners, vertices):
    """Normal directions for the whole optimal set; solve by signed minors."""
    # Inertia in the core frame, inverting a 3 by 3 matrix by cofactors.
    J = [[22*int(i==j)-sum(x[i]*x[j] for x in X) for j in range(3)] for i in range(3)]
    cof = [cross(J[(i+1)%3],J[(i+2)%3]) for i in range(3)]
    det = dot(J[0],cof[0])
    assert det.above(0)
    for z in vertices:
        for i in (5,9,16):
            # max(0,4-p.z_i) bounds the violation at any point of side i.
            b = 4-dot(pole,z[3*i:3*i+3])
            pos = I(max(0,b.lo),max(0,b.hi))
            assert (dot(z,z)+pos*pos/(1-c*c)).below(9038**2)
    for (i,j),y in corners.items():
        assert ((1+dot(X[i],X[j]))/2-c*c).above(Q(1,121))
        def gram(a,b):
            u = cross(y,X[a])
            v = cross(y,X[b])
            iv = [dot(row,v)/det for row in cof]
            # The active support equalities give n_a.n_b = x_a.x_b - c^2.
            return dot(X[a],X[b])-c*c+dot(u,iv)
        g,t,h = gram(i,i), gram(i,j), gram(j,j)
        den = g*h-t*t
        assert g.above(0) and den.above(0)
        for k,z in enumerate(vertices):
            r,s = (1-dot(y,z[3*a:3*a+3]) for a in (i,j))
            a,b = (h*r-t*s)/den,(g*s-t*r)/den
            norm2 = dot(z,z)+a*r+b*s
            if k:
                assert norm2.below(7500**2)
            elif (i,j)==(5,9):
                assert r.below(0) and s.below(0)
            elif (i,j)==(9,16):
                assert r.below(0) and t.above(0)
            else:
                assert (i,j)==(5,16) and a.above(0) and b.above(0)
                assert norm2.above(Q("9048.04355")**2)
                assert norm2.below(Q("9048.04356")**2)
    print("Rational normal-cone bound: 9048.04355 < C_all < 9048.04356.")


def check_frames(c, X, corners):
    rows = read_cover()
    h = I(7228469849*(D//10**10))
    assert (h-c).above(0) and (h-c).below(Q(317,10**13))
    assert c.above(Q(72, 100)) and h.below(Q(723, 1000))
    assert ((1+h/(1+h))/2).below(Q(17, 20)**2)
    assert 4*21*Q(3601, M)**2 + (2*Q(317,10**13))**2 < Q(123,10**6)**2
    r2 = (1+h)/(1-h)
    R = r2.sqrt()
    assert rows[0] == [z.floor() for z in (
        S*(1-h)/2, M*M*r2, S*h/(1-h*h).sqrt(), M*R/2, 17*M*R/20)]
    verify_mesh(rows[1:106], rows[0])
    sigma = (1-c*c).sqrt()
    pairs = [(i, j, X[j]) for u, v in E for i, j in ((u, v), (v, u))]
    pairs += [(i, -1, corners[k]) for k in sorted(corners) for i in k]
    assert len(pairs) == len(rows[106:]) == 92
    for (i, j, B), row in zip(pairs, rows[106:]):
        z = X[i]
        # The seed frame has negative orientation, unlike the oblique frame.
        x = [(u-c*v)/sigma for u, v in zip(B, z)]
        y = cross(x, z)
        image = [(M*dot(p, axis)/(1-dot(p, z))).nearest()
                 for t, p in enumerate(X) if t not in (i, j) for axis in (x, y)]
        assert row == [len(image)//2]+image
    print("Rational projection: all constants and all 92 frames agree.")


def run(path):
    centers, rad = check(path)
    assert rad < Q(1, 10**27)
    Z = [I.box(x, rad) for x in centers]
    c, X = Z[-1], [Z[3*i:3*i+3] for i in range(22)]
    assert c.above(Q("0.72284698486839966689606899"))
    assert c.below(Q("0.72284698486839966689606900"))
    s = ((1-c)/2).sqrt()
    r = s/(1-s)
    assert r.above(Q("0.59301280828395698476497238"))
    assert r.below(Q("0.59301280828395698476497239"))
    vertices = local_bound(c, X)
    pole, corners = polar(c, X)
    all_point_bound(c, X, pole, corners, vertices)
    check_frames(c, X, corners)
    print("PASS: standard-library geometric inputs. Global subdivision is separate.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", type=Path, default=DATA/"seed.csv")
    run(parser.parse_args().reference)
