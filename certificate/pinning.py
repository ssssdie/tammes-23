"""Finite displacements of the worst examples (called by cooperation.py).

At the limiting packing equal dot products are established by incidences
and Gram identities, NOT by overlap of intervals. Secants are enclosed
including arbitrarily small positive excess. Nonidentity assignments are
tested by integer separators; no LP solver is needed.
"""
import csv
from itertools import combinations
from fractions import Fraction as Q
from core_only import E, D, cross, dot
from rational import I
from incidence import EDGES, edge, gram_colors
from extremal import inverse, block, chord, quadratic, derivative, norm

FIRST = ((0,4),(2,10))
SECOND = ((8,13),)
PLANE = (6,12,14,18)
STEP = I(0,317*(D//10**13))


def det(a,b,c):
    return dot(a,cross(b,c))


def unit(a):
    size = norm(a)
    return [x/size for x in a]


def classes(z,contacts):
    assert len(z)==22
    def sign(a,b,c):
        t = det(z[a],z[b],z[c])
        return int(t.lo>0)-int(t.hi<0)
    return gram_colors(contacts,sign)


def second_congruences(x,exceptions):
    """The B motions preserve these congruences exactly, even away from c*."""
    r = 31*(D//10**8)
    z = [[I(a.lo-r,a.hi+r) for a in b] for b in x]
    color = classes(z, set(E)-set(SECOND))
    for p,q in exceptions:
        assert 22 not in p+q
        assert all(color[e]==color[edge(i,j)] for e,(i,j) in
                   zip(combinations(p,2),combinations(q,2)))
    print(len(exceptions),"alternate B assignments reduce to identical Gram matrices.")


def secants(c,z,rows,speed):
    """The equations are exact on the realized branch. Only enclosure,
    not existence of a branch from this linearization, is needed here.
    """
    L = inverse(z,rows)
    P = [sum(row) for row in L]
    h = [I(-speed*D,speed*D)]*(3*len(z))
    for _ in range(6):
        d = chord(STEP,z,h)
        q = quadratic(c,rows,d)
        v = [p+STEP*dot(row,q) for p,row in zip(P,L)]
        h = [I(max(a.lo,b.lo),min(a.hi,b.hi)) for a,b in zip(h,v)]
    d = chord(STEP,z,h)
    y = [[u+STEP*v for u,v in zip(x,block(d,i))] for i,x in enumerate(z)]
    slopes = {(i,j):derivative(z,(i,j),d)+STEP*dot(block(d,i),block(d,j))
              for i,j in combinations(range(len(z)),2)}
    return y,d,slopes


def disjoint(a,b):
    return a.hi<b.lo or b.hi<a.lo


def examples(c,x,pair,corner):
    """Test all 253 pairs of each example vs all 231 optimal core pairs."""
    color = classes(x,set(E))
    dots = {(i,j):dot(x[i],x[j]) for i,j in EDGES}
    assert len(set(color.values()))==145
    assert all(color[e]==color[f] or disjoint(dots[e],dots[f])
               for e,f in combinations(EDGES,2))
    rows = sorted(set(E)-set(FIRST))
    y,d,slopes = secants(c,x,rows,9070)
    for e,a in slopes.items():
        assert a.above(Q('0.99')) or a.below(-Q('0.99'))
        for f,b in dots.items():
            assert color[e]==color[f] or disjoint(dots[e]+STEP*a,b)
    # The exact signed triple products at the reference plane are zero
    # by reflection in the double fan. Compute their secants by telescoping.
    triples = []
    for i,j,k in combinations(PLANE,3):
        triples.append(det(block(d,i),y[j],y[k])+det(x[i],block(d,j),y[k])
                       +det(x[i],x[j],block(d,k)))
    a,b,r = (y[i] for i in (5,9,16))
    v = unit([sum(q) for q in zip(cross(a,b),cross(b,r),cross(r,a))])
    if dot(a,v).below(0):
        v = [-t for t in v]
    assert dot(a,v).above(0)
    assert all(disjoint(dot(u,v),val) for u in y for val in dots.values())
    # Only the extra 22 pairs need checking in the corner case.
    z = x+[corner]
    more = [(i,22) for i in pair]
    other,_,_ = secants(c,z,rows+more,70000)
    for i in range(22):
        if i in pair:
            continue  # equals c*+t by the definition of this example
        assert all(disjoint(dot(other[i],other[22]),val) for val in dots.values())
    print("145 distinct reference core cosines; both A examples avoid all of them.")
    return color,slopes,triples


def apply_row(r,a,b):
    """Accumulate an angular gradient on the 22 reference directions."""
    for i in range(3):
        r[i] += a*b[i]


def separator(x,q,mu,lam,nu,sigma):
    """Rows use angular variables: h_i=omega_i cross x_i.
    For the exceptional reflection add four signed determinant rows.
    """
    assert len(mu)==len(E) and min(mu)>=0 and sum(mu)>0
    assert len(lam)==6 and len(nu) in (0,4) and len(sigma)==len(lam)+len(nu)
    r = [[I(0) for _ in range(3)] for _ in range(22)]
    for (i,j),a in list(zip(E,mu))+list(zip(combinations(q,2),[-l for l in lam])):
        v = cross(x[i],x[j])
        apply_row(r[i],a,v)
        apply_row(r[j],-a,v)
    for f,a in zip(combinations(q,3),nu):
        for k in range(3):
            i,j,l = f[k:]+f[:k]
            apply_row(r[i],-a,cross(x[i],cross(x[j],x[l])))
    residual = sum(v.abs_upper() for row in r for v in row)
    upper = D*sum(mu)+(D//200)*(sum(mu)+sum(map(abs,lam+nu)))+9050*residual
    return Q(dot(lam+nu,sigma).lo-upper,D*sum(mu))


def first_exclusions(path,x,exceptions,color,slopes,triples):
    """A certificate for every extra labeling and the planar reflection."""
    assert len(exceptions)==198
    needed = set(exceptions)|{(PLANE,PLANE)}
    worst = None
    with path.open(encoding="ascii",newline="") as f:
        rd = csv.reader(f)
        assert next(rd)==["source","images","contacts","pairs","triples"]
        for fields in rd:
            p,q,mu,lam,nu = (tuple(map(int,s.split())) for s in fields)
            assert (p,q) in needed and 22 not in p+q
            needed.remove((p,q))
            assert all(color[e]==color[edge(i,j)] for e,(i,j) in
                       zip(combinations(p,2),combinations(q,2)))
            s = [slopes[e] for e in combinations(p,2)]
            if p==q:
                assert p==PLANE and len(nu)==4
                s.extend(-a for a in triples)
            else:
                assert not nu
            gap = separator(x,q,mu,lam,nu,s)
            assert gap>3, (p,q,gap)
            if worst is None or gap<worst:
                worst = gap
    assert not needed and Q(3,2)*Q(317,10**13)*9050**2+Q(317,10**13)**2*9050**3<Q(1,200)
    print("198 alternate A assignments and the reflected plane excluded; margin > 3.")
