"""Optimal two-point linear programming bounds with no degree cutoff.

Called by verify.py with its enclosure of c*. The starting guesses
are neither exact input nor an assumption about which degrees suffice.
All signs, including the infinite tail, are verified with Arb balls.
"""
from flint import arb, arb_mat, arb_poly, fmpq
from math import comb

if not __debug__:
    raise SystemExit("Checks require assertions. Do not run Python with -O.")


def leg(t,n):
    """Legendre values and their first two derivatives."""
    p,dp,d2p = [arb(1),t],[arb(0),arb(1)],[arb(0),arb(0)]
    for j in range(1,n):
        p.append(((2*j+1)*t*p[j]-j*p[j-1])*(arb(1)/(j+1)))
        dp.append((2*j+1)*p[j]+dp[j-1])
        d2p.append((2*j+1)*dp[j]+d2p[j-1])
    return p,dp,d2p


def below(A,bound):
    # Comparisons of overlapping balls do not define a total order.
    return all(sum(abs(A[i,j]) for j in range(A.ncols()))<bound
               for i in range(A.nrows()))


def eye(n):
    return arb_mat([[int(i==j) for i in range(n)] for j in range(n)])


def evaluate(x,b,a,idx,unknown_s):
    """Equations for moments, simple/double zeros, and optionally total mass.
    Variable order: all masses b, free nodes x, nonconstant coefficients a.
    """
    k,m = len(x),len(a)
    p = [leg(t,max(idx)) for t in x]
    F,J = [],[]
    l = k if unknown_s else k-1
    for d in idx:
        v = [row[0][d] for row in p]
        F.append([1+sum(v[i]*b[i] for i in range(k))])
        J.append(v+[p[i][1][d]*b[i] for i in range(l)]+[0]*m)
    for order in (0,1):
        for i in range(k-order):
            v = [p[i][order][d] for d in idx]
            grad = [0]*l
            if i<l:
                grad[i] = sum(t*p[i][order+1][d] for t,d in zip(a,idx))
            F.append([1-order+sum(t*r for t,r in zip(a,v))])
            J.append([0]*k+grad+v)
    if unknown_s:
        F.append([1+sum(b)-23])
        J.append([1]*k+[0]*(k+m))
    return arb_mat(F),arb_mat(J)


def solve(nodes,weights,coefficients,idx,s):
    assert len(nodes)==len(weights) and len(coefficients)==len(idx)
    assert idx==sorted(set(idx)) and idx[0]>=1
    k,m = len(nodes),len(idx)
    unknown = s is None
    u = [arb(t) for t in weights+(nodes if unknown else nodes[:-1])+coefficients]

    def unpack(v):
        return (v[k:-m]+([] if unknown else [s]),v[:k],v[-m:])
    for _ in range(6):
        v,J = evaluate(*unpack(u),idx,unknown)
        step = J.solve(v)
        u = [(t-step[i,0]).mid() for i,t in enumerate(u)]
    v,J = evaluate(*unpack(u),idx,unknown)
    B = J.inv()
    r = fmpq(1,10**75)
    x,b,a = unpack([arb(t,r) for t in u])
    _,bigJ = evaluate(x,b,a,idx,unknown)
    assert below(B*v,r/2)
    assert below(eye(len(u))-B*bigJ,fmpq(1,2))
    assert all(t>0 for t in b+a)
    assert x[0]>-1 and x[-1]<1 and all(v<w for v,w in zip(x,x[1:]))
    # For the size-constrained case also check the Jacobian at fixed s.
    # Its coefficient columns give full column rank for interpolation.
    if unknown:
        _,J0 = evaluate(x,b,a,idx,False)
        assert below(eye(J0.nrows())-J0.inv()*J0,fmpq(1,2))
    return x,b,a


def positive_coefficients(poly,left,right):
    """Check every Bernstein coefficient on each subinterval."""
    n = poly.degree()
    assert n>=0
    h = (right-left)/128
    for j in range(128):
        q = poly(arb_poly([left+h*j,h]))
        for k in range(n+1):
            v = sum(q[i]*comb(k,i)/comb(n,i) for i in range(k+1))
            assert v>0, (j,k,v)


def polynomial(x,a,idx):
    m = max(idx)
    pol,_,_ = leg(arb_poly([0,1]),m)
    f = arb_poly([1])+sum((pol[d]*t for t,d in zip(a,idx)),arb_poly([]))
    # The exact node equations imply divisibility. Enclose the quotient
    # by synthetic division, without testing any residual for equality.
    g = f.coeffs()
    assert len(g)==m+1
    for t in x+x[:-1]:
        out = [g[-1]]
        for c in g[-2:0:-1]:
            out.append(c+t*out[-1])
        g = out[::-1]
    positive_coefficients(arb_poly(g),arb(-1),x[-1])
    slope = f.derivative()(x[-1])
    assert slope>0
    return slope


def moments(x,b,idx,stop=1024):
    """An energy inequality propagates the bound on the midpoint errors."""
    dev,pad = fmpq(1,10**50),fmpq(1,10**40)
    assert max(idx)<stop and 100*stop*dev<pad
    assert all(1-t*t>fmpq(1,10000) for t in x)
    a = [arb(1)]*len(x)
    u = [t.mid() for t in x]
    assert all(abs(t-p)<dev for t,p in zip(x,u))
    for j in range(1,stop+1):
        if j not in idx:
            z = 1+sum(w*arb(p,pad) for w,p in zip(b,u))
            assert z>0,(j,z)
        if j<stop:
            v = [((2*j+1)*t*y-j*z)/(j+1) for t,y,z in zip(x,u,a)]
            a,u = u,[t.mid() for t in v]
            assert all(abs(t-p)<dev for t,p in zip(v,u))
    total = arb(0)
    for t,w,p,q in zip(x,b,u,a):
        p,q = arb(p,pad),arb(q,pad)
        total += w*(p*p+(q-t*p)**2/(1-t*t)).sqrt()
    assert total<fmpq(68,100), (stop,total)
    print("  Inactive moments through",stop,"positive; subsequent deviations from 1 < 0.68.")


def certify(data,s=None):
    idx = data[-1]
    x,b,a = solve(*data,s)
    slope = polynomial(x,a,idx)*b[-1]
    moments(x,b,idx)
    value = 1+sum(b)
    print("  Endpoint",x[-1].str(28),"LP",value.str(26),
          "angle",(x[-1].acos()*180/arb.pi()).str(25),
          "chord",(2-2*x[-1]).sqrt().str(24),"slope",slope.str(12))
    return x[-1],value,b[0],slope


# Proposals: nodes, masses, coefficients and selected Legendre indices.
SIZE = (
    ('-0.9403991942611187 -0.899766877203465 -0.8313693843380312 -0.7127902145228547 '
     '-0.7008923098192845 -0.512763501425502 -0.4814804609263225 -0.44567310095892176 '
     '-0.10325848257305581 -0.06922220157100545 -0.004765673083516432 0.10295775856346252 '
     '0.21472888753049413 0.7020828679495844').split(),
    ('1.4330392788004627 0.5227874145118825 0.34408669959162963 1.188519572854143 '
     '0.33082531700482515 2.73947085034246 0.4907607361224868 1.6453217348400129 '
     '0.08576707726219268 0.3664286516665012 3.1818909458300415 0.6388869353611135 '
     '3.694176490408216 5.338038295404034').split(),
    ('2.847114968056308 4.195795417028207 4.719510617578231 4.263324520224665 '
     '3.055640996909232 1.6088662207454036 0.5053560592088028 0.16908781653738916 '
     '0.2679992488574089 0.21576069523275887 0.10518943580175796 0.02249954373949681 '
     '0.005529922038618927 0.007924741307877833 0.0072288669211696315 0.0016237528672568644 '
     '0.0009575916072710158 0.0004710816509228278 4.612077169202695e-06 0.00011389161005544596').split(),
    [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 20, 21, 22, 26, 35, 44, 91, 100])

STAR = (
    ('-0.9091653064718024 -0.8671430721780619 -0.760688911795969 -0.6393969374497588 '
     '-0.4473608826304249 -0.4007165102915566 0.04663503878624294 0.15494288633118775 '
     '0.2734503180562624 0.7228469848683997').split(),
    ('2.6137399997931143 0.2654253393172258 0.06226450482462182 2.1307075439910785 '
     '2.093628495655315 3.0272978876680052 3.640619519844388 1.2440149748139693 '
     '3.3560659679919334 5.375497272958583').split(),
    ('2.924722512901209 4.295054312630934 5.0181781298303445 4.586047908840229 '
     '3.598857725476835 1.969979828265981 0.8311593381311295 0.2282983482941243 '
     '0.16980822303937038 0.14790252214481117 0.014342968308402435 0.010577791721297062 '
     '0.0001577458847876046 0.000849857582739141 0.011398213867157345 0.0009395271098691657 '
     '0.0008276684394883233 0.00015888438952516685').split(),
    [1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 20, 22, 27, 29, 36, 47, 52, 96])


def bound23():
    s,value,mass,slope = certify(SIZE)
    assert 16 < 23*mass/2 < 17 and 83<slope<84
    assert arb("0.70208286794958434677")<s<arb("0.70208286794958434678")
    deg = s.acos()*180/arb.pi()
    assert arb("45.40564742188987478")<deg<arb("45.40564742188987479")
    assert arb("0.77190301469862864")<(2-2*s).sqrt()<arb("0.77190301469862865")
    return s


def check(c):
    s = bound23()
    assert s<c
    _,value,_,slope = certify(STAR,c)
    assert arb("24.80926150685823035")<value<arb("24.80926150685823036")
    assert 97<slope<98
    print("PASS: all-degree two-point bounds at size 23 and at the optimal cosine.")


if __name__=="__main__":
    from flint import ctx
    ctx.prec = 1024
    bound23()
    print("PASS: all-degree two-point crossing at size 23. Use verify.py for c*.")
