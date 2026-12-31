"""Distance between distinct labeled components, and ambient reach.

Run with the standard library only. All assignment pruning uses Python
integers. The corner certificate uses the directed intervals of rational.py.
No table of pairings, floating-point frame, or singular values is input.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import lcm

from core_only import D, check, cross, dot
from rational import DATA, I, polar

SCALE, BUDGET = 4096, 5_000_000
ORDER = (15,6,8,0,5,13,10,4,12,7,19,9,3,18,22,16,20,11,21,17,14,2,1)
PERM = (16,14,4,0,20,22,11,9,18,19,6,21,7,3,15,1,13,2,5,12,17,10,8)
IDENTITY = tuple(range(23))


def invariants(M):
    """Squared Frobenius norm, sum of squared minors of order two, determinant."""
    a,b,c = M
    cof = (cross(b,c), cross(c,a), cross(a,b))
    return sum(dot(x,x) for x in M), sum(dot(x,x) for x in cof), dot(a,cof[0])


def excluded(M, n):
    # h = floor((sum of squared norms - budget)/2). Reject only if the
    # nuclear norm of the cross-moment matrix is strictly below h.
    h = (n-BUDGET)//2
    f,g,d = invariants(M)
    w = h*h-f
    return h > 0 and w > 0 and w*h > 2*abs(d) and w*w > 4*g+8*abs(d)*h


def assignments(X, pole):
    # Euclidean rounding error for a whole tuple, including the movement
    # of the free point away from the pole.
    assert 69 < (2*SCALE*(Q(13,10000)-Q(1,4000)))**2
    assert (SCALE*(Q(54,100)+2*Q(13,10000)))**2 < BUDGET
    A = [[(t*SCALE).nearest() for t in x] for x in X+[pole]]
    assert tuple(sorted(ORDER)) == tuple(sorted(PERM)) == IDENTITY
    norms = [dot(x,x) for x in A]
    products = [[[[v*w for w in b] for v in a] for b in A] for a in A]
    matches, counts = [], [0]*24
    choice = [None]*23

    def visit(M, n, unused, k):
        counts[k] += 1
        if k == 23:
            matches.append(tuple(choice))
            return
        i = ORDER[k]
        for j in unused:
            U = [[v+w for v,w in zip(r,s)] for r,s in zip(M,products[i][j])]
            t = n+norms[i]+norms[j]
            if not excluded(U,t):
                choice[i] = j
                visit(U,t,unused-{j},k+1)

    visit([[0]*3 for _ in range(3)],0,set(IDENTITY),0)
    inv = tuple(PERM.index(i) for i in IDENTITY)
    assert len(matches)==3 and set(matches)=={IDENTITY,PERM,inv}
    seen, cycles = set(), []
    for i in IDENTITY:
        if i in seen:
            continue
        a,j = [],i
        while j not in seen:
            a.append(j)
            seen.add(j)
            j = PERM[j]
        assert j==i
        cycles.append(a)
    assert lcm(*map(len,cycles)) == 12
    print("Assignment survivors by depth (including empty matching):",*counts)
    print("Only identity, pi, inverse pi; pi =",cycles)


def trans(A):
    return list(zip(*A))


def mm(A,B):
    return [[dot(r,s) for s in trans(B)] for r in A]


def shift(A, b):
    return [[v+b if i==j else v for j,v in enumerate(r)] for i,r in enumerate(A)]


def inverse(A):
    a,b,c = A
    det = dot(a,cross(b,c))
    return trans([[v/det for v in r] for r in (cross(b,c),cross(c,a),cross(a,b))])


def positive(A):
    """Sylvester test for the symmetric matrices used below."""
    x,y,z = A
    assert x[0].above(0)
    assert (x[0]*y[1]-x[1]*y[0]).above(0)
    assert dot(x,cross(y,z)).above(0)


def nuclear(M):
    """The true S lies in [21,23] by the singular-value and unit-vector bounds."""
    f,g,d = invariants(M)
    assert d.above(0)
    G = mm(trans(M),M)
    positive(shift(G,-49))
    assert (21*21-f).above(0) and ((21*21-f)*21-2*d).above(0)

    def phi(r):
        w = r*r-f
        return w*w-4*g-8*d*r

    l,h = 21*D,23*D
    assert phi(I(l)).below(0) and phi(I(h)).above(0)
    # Uncertain signs are never used for a bisection decision.
    while h-l > 10**10:
        t = (l+h)//2
        val = phi(I(t))
        if val.above(0):
            h = t
        elif val.below(0):
            l = t
        else:
            break
    assert h-l < 10**12 and phi(I(l)).below(0) and phi(I(h)).above(0)
    S = I(l,h)
    # Cayley-Hamilton for sqrt(G): H(G+qI) = SG+dI.
    q = (S*S-f)/2
    SG = [[v*S for v in row] for row in G]
    R = mm(mm(M,shift(G,q)),inverse(shift(SG,d)))
    return S,R


def coefficients(target,point,i,j,X):
    basis = trans([point,X[i],X[j]])
    t,u,v = [dot(row,target) for row in inverse(basis)]
    assert t.above(Q(7,10)) and u.above(Q(1,25)) and v.above(Q(1,25))
    return [str((a.lo*1000)//D) for a in (t,u,v)]


def evaluate(c,X,pole,corners):
    assert len(X)==22 and all(len(x)==3 for x in X)
    assert c.above(0) and c.below(Q(723,1000))
    positive(shift(mm(trans(X),X),-6))
    for i,j in combinations((5,9,16),2):
        assert ((1+dot(X[i],X[j]))/2-c*c).above(Q(1,121))
    assignments(X,pole)
    x,y = corners[5,9],corners[9,16]
    A,B = X+[x],X+[y]
    assert PERM[22]==8 and PERM[5]==22
    S,R = nuclear(mm(trans(A),[B[i] for i in PERM]))
    a = coefficients([dot(row,X[8]) for row in R],x,5,9,X)
    b = coefficients([dot(row,X[5]) for row in trans(R)],y,9,16,X)
    delta = (46-2*S).sqrt()
    assert delta.above(Q("0.5344242461553")) and delta.below(Q("0.5344242461555"))
    assert delta.below(Q(54,100))
    print("Lower bounds on the two radial/support triples (in thousandths):",*a,";",*b)
    print("Component distance in [%s,%s] / 10^32." % (delta.lo,delta.hi))
    print("Ambient reach in [%s,%s] / 10^32." % (delta.lo//2,(delta.hi+1)//2))
    print("PASS: first component contacts and reach; the global cover is separate.")


def main():
    center,rad = check(DATA/"seed.csv")
    entries = [I.box(x,rad) for x in center]
    c,X = entries[-1],[entries[3*i:3*i+3] for i in range(22)]
    pole,corners = polar(c,X)
    evaluate(c,X,pole,corners)


if __name__=="__main__":
    main()
