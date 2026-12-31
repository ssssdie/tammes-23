"""Integer proof that the input polygons cover the domain, one point per cell."""
from collections import Counter
from fractions import Fraction
from pathlib import Path

M, S = 2**28, 2**46
DATA = Path(__file__).resolve().parent / "data"


def read_cover(path=None):
    if path is None:
        path = DATA / "cover.txt"
    rows = [list(map(int, line.split())) for line in path.read_text(encoding="ascii").splitlines()]
    assert len(rows) == 198 and len(rows[0]) == 5
    return rows


def orient(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def verify_mesh(rows, fixed):
    n, m = rows[0]
    assert n == 76 and m == 28 and len(rows) == 1+n+m
    V = rows[1:n+1]
    assert all(len(p) == 2 and all(100*abs(z) <= 252*M for z in p) for p in V)
    k, radius2, wall, _, _ = fixed
    arcs = Counter()
    margin = 1
    for count, *poly in rows[1+n:]:
        assert 3 <= count == len(poly) == len(set(poly)) <= 12
        assert all(0 <= i < n for i in poly)
        for i,j in zip(poly,poly[1:]+poly[:1]):
            assert all(orient(V[i],V[j],V[l]) > 0 for l in poly if l not in (i,j))
            arcs[i,j] += 1
        xs, ys = zip(*(V[i] for i in poly))
        delta = (max(xs)-min(xs))**2+(max(ys)-min(ys))**2
        for i in poly:
            a, b = V[i]
            h = k*(M*M+a*a+b*b)
            penalty = max(0,h-S*M*M)*delta
            for j in poly:
                u,v = V[j]
                value = 4*(h*(M*M+u*u+v*v)-S*M*M*((a-u)**2+(b-v)**2))-penalty
                assert value > 0
                margin = min(margin, Fraction(value,4*S*M**4))
    assert all(n == 1 for n in arcs.values())
    boundary = [(i,j) for i,j in arcs if (j,i) not in arcs]
    assert len(boundary) == 32 and margin > Fraction(429,100000)
    for i,j in boundary:
        a,b = V[i]
        u,v = V[j]
        if a==u and v>b:
            assert a*S > (wall+1)*M
        else:
            t = a*v-b*u
            assert t > 0 and t*t > (radius2+1)*((a-u)**2+(b-v)**2), (i,j)
    print('Boundary:',len(boundary), 'minimum corrected margin:',float(margin))
    print('Mesh: 28 single-occupancy polygons cover the truncated disk.')
