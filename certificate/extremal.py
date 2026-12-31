"""The two worst perturbations on the whole closed near-optimal interval.

Compute each inverse on a fixed normal slice, first in 66 and then in
69 coordinates. All decisions use the integer interval arithmetic of
rational.py. The inverse proposals are not trusted. See the section
'The farthest packings at a fixed separation' of the article.
"""
from fractions import Fraction as Q
from itertools import combinations
from core_only import E, D, check, cross, dot, preconditioner
from rational import I, DATA, polar

GAP = Q(317,10**13)
HIGH = Q("0.7228469849")
OMITTED = (2,10)
RELEASE = (8,19)
ROWS = [e for e in E if e not in (OMITTED,RELEASE)]
PAIR = (5,16)


def block(v,i):
    return v[3*i:3*i+3]


def norm(v):
    return dot(v,v).sqrt()


def sub(x,y):
    return [a-b for a,b in zip(x,y)]


def derivative(z,e,h):
    i,j = e
    return dot(z[i],block(h,j))+dot(z[j],block(h,i))


def inverse(z,rows):
    """First columns of the inverse after imposing radial and rotation rows."""
    n = 3*len(z)
    B = []
    for i,j in rows:
        r = [I(0)]*n
        r[3*i:3*i+3] = z[j]
        r[3*j:3*j+3] = z[i]
        B.append(r)
    for i,p in enumerate(z):
        r = [I(0)]*n
        r[3*i:3*i+3] = p
        B.append(r)
    for k in range(3):
        B.append([cross(p,[int(a==b) for a in range(3)])[k]
                  for p in z for b in range(3)])
    assert len(B)==n
    A = preconditioner([[(x.lo+x.hi)//2 for x in r] for r in B],D)
    cols = [[(i,x) for i,x in enumerate(col) if x.abs_upper()] for col in zip(*B)]
    defect = max(sum((sum(r[k]*x for k,x in col)-int(i==j)*D).abs_upper()
                     for j,col in enumerate(cols)) for i,r in enumerate(A))
    assert defect < D**2//10**20
    bound = max(sum(map(abs,r)) for r in A)
    # ||B^{-1}-A/D||_infty <= ||A/D||_infty defect/(D^2-defect).
    eps = (bound*defect+D**2-defect-1)//(D**2-defect)
    assert eps < D//10**14
    return [[I(x-eps,x+eps) for x in r[:len(rows)]] for r in A]


def stress(x,T):
    raw = [-derivative(x,OMITTED,col)-derivative(x,RELEASE,col) for col in zip(*T)]
    total = 2+sum(raw)
    w = dict(zip(ROWS,[a/total for a in raw]))
    w[OMITTED] = w[RELEASE] = I(D)/total
    assert all(a.above(0) for a in w.values())
    assert w[RELEASE].below(Q("0.000371"))
    for i in range(22):
        assert sum(w[e] for e in E if i in e).below(Q("0.176"))
    return w


def quadratic(c,rows,v):
    def q(i,j):
        a,b = block(v,i),block(v,j)
        return c*(dot(a,a)+dot(b,b))/2-dot(a,b)
    return [q(i,j) for i,j in rows]


def chord(t,z,h):
    # Use the conjugate expression; no cancellation or division by t.
    out = []
    for j,x in enumerate(z):
        a = block(h,j)
        k = dot(a,a)
        alpha = -t*k/(1+(1-t*t*k).sqrt())
        out.extend(b+alpha*u for b,u in zip(a,x))
    return out


def check_other_frames(c,x,p,corners,P,others):
    """Margins for excluding every projection except the (5,16) corner."""
    for j in (5,9,16):
        for v in [P]+others:
            b = 4-dot(p,block(v,j))
            pos = I(max(0,b.lo),max(0,b.hi))
            assert (dot(v,v)+pos*pos/(1-c*c)).below((9038 if v is P else 7500)**2)
    for pair in combinations((5,9,16),2):
        i,j = pair
        y = corners[pair]
        if pair==(5,9):
            assert all(dot(y,block(P,a)).above(50) for a in pair)
        if pair==(9,16):
            assert dot(y,block(P,9)).above(800)
        if pair==PAIR:
            assert all((c-dot(y,x[k])).above(Q(1,10**6)) for k in range(22) if k not in PAIR)
        # J inverse by cofactors, as in the rational normal-cone check.
        J = [[22*int(a==b)-sum(u[a]*u[b] for u in x) for b in range(3)] for a in range(3)]
        cof = [cross(J[(a+1)%3],J[(a+2)%3]) for a in range(3)]
        det = dot(J[0],cof[0])
        def gram(a,b):
            u,v = cross(y,x[a]),cross(y,x[b])
            return dot(x[a],x[b])-c*c+dot(u,[dot(r,v)/det for r in cof])
        g,k,h = gram(i,i),gram(i,j),gram(j,j)
        floor = I.box(Q("0.18" if pair==PAIR else "0.016"),0)
        assert (g-floor).above(0) and ((g-floor)*(h-floor)-k*k).above(0)
        if pair==(9,16):
            assert k.above(0)
        if pair==PAIR:
            r,s = (1-dot(y,block(P,a)) for a in PAIR)
            den = g*h-k*k
            assert ((h*r-k*s)/den).above(900) and ((g*s-k*r)/den).above(1500)
        for v in others:
            r,s = (1-dot(y,block(v,a)) for a in pair)
            assert (dot(v,v)+(h*r*r+g*s*s-2*k*r*s)/(g*h-k*k)).below(7500**2)


def certify(c,z,rows,L,w):
    n = len(z)
    P = [sum(r) for r in L]
    length = norm(P)
    assert length.above(9006 if n==22 else 9048)
    assert length.below(9007 if n==22 else 9049)
    cols = list(zip(*L))
    sizes = [norm(col) for col in cols]
    assert sum(sizes).below(9100)
    for i in range(n):
        assert sum(a for a,e in zip(sizes,rows) if i in e).below(1600)
    others = []
    for e,col,size in zip(ROWS,cols,sizes):
        assert (size/w[e]).below(12500)
        v = sub(P,[a/w[e] for a in col])
        assert norm(v).below(6000)
        others.append(v)
    def LQ(v):
        q = quadratic(c,rows,v)
        return [dot(r,q) for r in L]
    u = LQ(P)
    assert norm(u).below(6600000000)
    assert (dot(P,u)/length).above(6400000000)
    # At c+ the fixed point lies within 1 of P. A contraction with
    # constant 1/200 leaves error <= (1/200)^9 after nine iterations.
    t = I.box(HIGH,0)-c
    assert t.above(0) and t.below(GAP)
    h = P
    for _ in range(9):
        h = [a+t*b for a,b in zip(P,LQ(chord(t,z,h)))]
    R = norm(chord(t,z,h))
    err = Q(2,200**9)
    # Smallest enclosing interval at the displayed decimal precision.
    lo = (Q(R.lo,D)-err)*10**10//1
    assert (Q(R.hi,D)+err)*10**10<lo+1
    print("%d points: sharp ratio at c+ in (%d.%010d, %d.%010d)." %
          (n,lo//10**10,lo%10**10,(lo+1)//10**10,(lo+1)%10**10))
    return P,others,lo


def scalar_checks():
    assert GAP*9070**2*Q(862,1000)<Q("0.0023")
    assert GAP*9070**2*Q(862,1000)*Q("0.176")<Q("0.0004")
    assert GAP*9070**2*Q(862,1000)*1600<Q("3.6")
    assert Q("1.724")*9080*9100<144000000
    assert GAP*144000000*Q("1.000001")<Q("0.005")
    assert 9080**2*GAP<Q("0.003")
    assert Q("1.000001")*9080**2/2<42000000
    assert Q("0.0004")*12500==5
    assert Q("0.18")*Q("2.4")**2>1 and Q("0.016")*8**2>1
    assert 9038+Q("1.8")*Q("3.61")<9045
    assert 7500+9*9<7600


def main():
    scalar_checks()
    center,rad = check(DATA/"seed.csv")
    root = [I.box(x,rad) for x in center]
    c,x = root[-1],[block(root,i) for i in range(22)]
    p,corners = polar(c,x)
    T = inverse(x,ROWS)
    w = stress(x,T)
    U,others,lo22 = certify(c,x,ROWS,T,w)
    check_other_frames(c,x,p,corners,U,others)
    y = x+[corners[PAIR]]
    rows = ROWS+[(j,22) for j in PAIR]
    V = inverse(y,rows)
    _,_,lo23 = certify(c,y,rows,V,w)
    assert (lo22,lo23)==(90071167718080,90482489523714)
    print("PASS: inverse margins and endpoint ratios. The full search is separate.")


if __name__=="__main__":
    main()
