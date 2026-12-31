"""All linear relations among the angles of the 26 distinguished sites.

Called by verify.py after elimination, isolation and the chamber check.
Each finite-field row proposes a place of the same number field. We
verify lifting, all denominators, square signatures and seventh powers.
Only the optional CSV export evaluates angles themselves.
"""
import csv
from collections import Counter, defaultdict
from itertools import combinations, product
from math import isqrt
from flint import arb, nmod, nmod_poly
from geometry import E, Model, Rat, RING
from incidence import gram_colors, edge

PAIRS = list(combinations(range(26), 2))
CORNERS = [(5, 9), (5, 16), (9, 16)]  # sites 22, 23 and 24; p = 25
REDUCE = {
    (0,10): [(1, (0,2)), (1, (0,4))],
    (7,10): [(1, (0,2)), (2, (0,4))],
    (6,18): [(1, (6,12)), (1, (6,14))],
    (14,18): [(1, (6,12)), (2, (6,14))],
    (23,25): [(1, (7,25)), (-1, (7,23))],
}


def geometry(x, pole, corners):
    z = x + [corners[e] for e in CORNERS] + [pole]
    def orientation(a, b, d):
        t = z[a].dot(z[b].cross(z[d]))
        return int(t > 0)-int(t < 0)

    # Construct the classes from contacts and five-entry Gram rules.
    color = gram_colors(set(E), orientation)
    for e in PAIRS:
        if e not in color:
            color[e] = e
    for k, ij in enumerate(CORNERS, 22):
        for i in ij:
            color[i,k] = color[0,4]
    for i in (9,16):
        color[i,25] = color[5,25]
    # Same oriented rotation around 9 sends 8 to 13 and 16 to 24.
    assert all(color[edge(i,j)] == color[0,4] for i,j in
               [(9,8),(9,13),(9,16),(9,24),(8,13),(16,24)])
    assert orientation(9,8,13) == orientation(9,16,24) == -1
    color[13,24] = color[8,16]
    # Select the right square-root branches in the formulas for the corners.
    assert orientation(5,9,22) == orientation(9,16,24) == -1
    assert orientation(5,16,7) == -1 and orientation(5,16,23) == 1
    assert orientation(5,9,16) == -1

    # The three listed arcs lie in bisector planes through the origin.
    # Equal color proves incidence; signs certify order within a semicircle.
    flat = set()
    for arc, a, b, sign in [((7,0,2,10),6,12,1), ((14,6,12,18),0,2,-1),
                            ((7,23,25),5,16,1)]:
        assert all(color[edge(h,a)] == color[edge(h,b)] for h in arc)
        assert all(orientation(a,i,j) == sign for i,j in combinations(arc,2))
        flat.update(tuple(sorted(t)) for t in combinations(arc,3))
    assert len(flat) == 9 and color[6,14] == color[12,18]
    assert all(orientation(*e) for e in combinations(range(26),3) if e not in flat)
    cos = {(i,j):z[i].dot(z[j]) for i,j in PAIRS}
    assert all(-1 < a < 1 for a in cos.values())
    first = {}
    rep = {e:first.setdefault(color[e], e) for e in PAIRS}
    # Prove distinctness by strict inequalities, never equality by overlap.
    keys = sorted(first.values())
    assert len(keys) == 230 and set(REDUCE) <= set(keys)
    assert all(not cos[e].overlaps(cos[f]) for e,f in combinations(keys,2))
    for e in PAIRS:
        assert cos[e].overlaps(cos[rep[e]])   # consistency only
    return keys, rep, cos


def identities():
    """Two square identities and the class of (1,3), in Q(c,t)."""
    C, T = RING.gens()
    c = Rat(C)
    m = Model(c, Rat(T))
    def d(i,j):
        return m.dot(m.x[i],m.x[j])**2-1
    A = 25*c**5-7*c**4-18*c**3+2*c**2+5*c+1
    B = 8*c**4-3*c**3-c**2+3*c+1
    D = 9*c**4-4*c**3-4*c**2+2*c+1
    L = 1+2*c
    v = 16*L*D*(3*c+1)**2*c**3*(c-1)**3/(A*B)
    assert not (d(0,4)*d(1,3)*d(1,4)*d(4,16)-v**2).n
    assert not (d(1,3)-8*(c-1)*L*c**2/(1+c)**2).n
    w = (5*c**2-1)*A/(4*D*c**2)
    b = m.dot(m.x[5],m.x[16])
    assert not (L*d(7,11)-2*(b-1)*w**2).n


def coeffs(poly):
    return [(int(i),int(j),int(a)) for (i,j),a in poly.terms()]


def specialize(terms, r, p):
    out = [0]*(1+max(j for i,j,v in terms))
    powers = [1]
    for i,j,v in terms:
        while len(powers) <= i:
            powers.append(powers[-1]*r % p)
        out[j] += v*powers[i]
    return nmod_poly([v % p for v in out],p)


def place(polys, p, r, t):
    """P has a Hensel root; t is integral and has forced reduction."""
    F, H, P = polys
    assert p > 7 and all(p % a for a in range(2,isqrt(p)+1))
    assert 0 <= r < p and 0 <= t < p
    f = nmod_poly([a % p for a in P],p)
    assert f(r) == 0 and f.derivative()(r) != 0
    A, B = specialize(F,r,p), specialize(H,r,p)
    h = A.gcd(B)
    assert A.degree() == 4 and h.degree() == 1 and h(t) == 0
    c = nmod(r,p)
    m = Model(c, nmod(t,p))
    assert m.f == 0 and m.h == 0 and m.complete() != 0
    assert all(m.dot(y,y) == 1 for y in m.x)
    assert all(m.dot(m.x[i],m.x[j]) == c for i,j in E)
    d = m.dot(m.x[5],m.x[9])
    return m, (1+d-2*c*c)/(m.L*(1-d))


def residues(polys, p, r, t, root):
    m, a = place(polys,p,r,t)
    c, x, K, dot = m.c, m.x, m.K, m.dot
    s = nmod(root,p)
    assert 0 < root < p and s*s == a
    x += [((x[5]+x[9])*c+K(x[5],x[9])*s)/(1+dot(x[5],x[9])),
          (x[5]+x[16])*(2*c/(1+dot(x[5],x[16])))-x[7],
          ((x[9]+x[16])*c-K(x[9],x[16]))/(1+c)]
    for j, pair in enumerate(CORNERS,22):
        assert dot(x[j],x[j]) == 1 and all(dot(x[j],x[i]) == c for i in pair)
    u = K(x[9]-x[5],x[16]-x[5])
    U = dot(u,u)
    assert U != 0
    # For p, the clearance point, use cos(2 theta) instead of cos(theta).
    g = {(i,j):int(dot(x[i],x[j]) if j < 25 else 2*dot(x[i],u)**2/U-1)
         for i,j in PAIRS}
    assert all(v not in (0,1,p-1) for v in g.values())
    return g, int(U)


def rank(columns):
    pivots = {}
    for a in columns:
        while a:
            k = a.bit_length()
            if k not in pivots:
                pivots[k] = a
                break
            a ^= pivots[k]
    return len(pivots)


def seventh(p, g, base):
    """Absolute discrete log mod 7. The other square root negates it."""
    h = int(nmod(g*g-1,p).sqrt())
    assert (h*h-g*g+1) % p == 0
    z = pow((g+h) % p,(p-1)//7,p)
    a = next(j for j in range(7) if pow(base,j,p) == z)
    return min(a,7-a)


def independent(group, rows):
    """No nonzero exponents mod 7 survive even arbitrary square-root signs."""
    m = len(group)
    todo = {v for v in product(range(4),repeat=m) if any(v)}
    signs = list(product((-1,1),repeat=m))
    for p, g, base in rows:
        if pow((g[group[0]]**2-1) % p,(p-1)//2,p) != 1:
            continue
        a = [seventh(p,g[e],base) for e in group]
        todo = {v for v in todo if any(
            sum(s*b*t for s,b,t in zip(row,a,v)) % 7 == 0 for row in signs)}
        if not todo:
            return
    raise AssertionError((group, todo))


def check(polynomials, x, pole, corners, data, export=None):
    keys, rep, cos = geometry(x,pole,corners)
    identities()
    F,H,P = polynomials
    polys = coeffs(F), coeffs(H), [int(a) for a in P]
    _, a = place(polys,10007,2541,1157)
    assert pow(int(a),5003,10007) == 10006
    with (data/"places.csv").open(newline="",encoding="ascii") as f:
        reader = csv.reader(f)
        assert next(reader) == ["prime","c","t","s"]
        places = [tuple(map(int,r)) for r in reader]
    assert len(set(places)) == len(places) == 225
    sig = {e:0 for e in keys}
    norm = 0
    sevens = []
    for p,r,t,s in places:
        g, U = residues(polys,p,r,t,s)
        assert all(g[e] == g[rep[e]] for e in PAIRS)
        for e in keys:
            sig[e] = 2*sig[e]+int(pow((g[e]**2-1)%p,(p-1)//2,p) == p-1)
        norm = 2*norm+int(pow(U,(p-1)//2,p) == p-1)
        if p % 7 == 1:
            base = next(v for j in range(2,p) if (v:=pow(j,(p-1)//7,p)) != 1)
            assert pow(base,7,p) == 1
            sevens.append((p,g,base))
    assert all(sig.values())
    print("Angular arithmetic: 225 lifting rows,", len(sevens),"seventh-power rows.")
    print("  set      distinct   basis   square rank   with U if needed")
    for name, sub, counts in (
        ("core", [e for e in keys if e[1]<22], (145,141,138,138)),
        *((str(j), [e for e in keys if e[1]<22 or e[0]<22 and e[1]==j], row)
          for j,row in enumerate([(165,161,158,158),(165,161,157,157),
                                  (164,160,157,157),(165,161,157,158)],22)),
        ("union", [e for e in keys if e[0]<22], (224,220,215,216)),
        ("all", keys, (230,225,218,219))):
        cols = [sig[e] for e in sub]
        more = [norm] if any(e[1]==25 for e in sub) else []
        got = len(sub), len(set(sub)-set(REDUCE)), rank(cols), rank(cols+more)
        assert got == counts, (name, got)
        print("  %-8s %7d %7d %12d %12d" % (name,*got))
    groups = defaultdict(list)
    for e in keys:
        if e not in REDUCE:
            groups[sig[e]].append(e)
    assert Counter(map(len,groups.values())) == {1:216, 2:3, 3:1}
    for group in groups.values():
        independent(group,sevens)
    print("  All 220 signature groups passed; 225 independent angles modulo pi.")
    if export:
        with (export/"angles.csv").open("w",newline="",encoding="ascii") as f:
            w = csv.writer(f)
            w.writerow(["i","j","degrees","basis_combination"])
            for i,j in PAIRS:
                e = rep[i,j]
                terms = REDUCE.get(e,[(1,e)])
                assert all(q in keys and q not in REDUCE for b,q in terms)
                val = cos[i,j].acos()*180/arb.pi()
                assert val.rad() < arb("1e-36")
                w.writerow([i,j,val.str(30,radius=False),
                            " ".join(f"{b}*({a},{d})" for b,(a,d) in terms)])
    return rep, places
