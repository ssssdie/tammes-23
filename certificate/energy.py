"""Low-temperature selection on the 23-point packing. No search or fitting.

Input: the enclosures already obtained by algebra_check.run, local.stability
and local.chamber. All inequalities use real balls; an unresolved comparison
is a failure. Edges here count unordered pairs.
"""
import csv
from itertools import combinations
from flint import arb, arb_mat, fmpq
from geometry import E, FAN, Vec
from local import sqnorm
import budget
import classifier

S = (5, 9, 16)
ALL = list(combinations(range(23), 2))


def near(x, digits):
    """The reported value is within one unit of its last decimal place."""
    assert abs(x-arb(digits)) < fmpq(1, 10**len(digits.split(".")[1])), (x,digits)


def column(v):
    return arb_mat([[a] for a in v])


def stress(c, basis, w):
    """Solve the strictly monotone entropy stationarity equation."""
    I, T, W = basis
    a = E.index((2, 10))
    z = [arb(k == a) for k in range(len(E))]
    for j, k in enumerate(I):
        z[k] = -W[a, j]
    # Exactly zero by the differentiated double fan; not inferred from a ball.
    assert sum(z).contains(0)

    def evaluate(u):
        y = [wk + (u-w[a])*zk for wk, zk in zip(w, z)]
        assert all(v > 0 for v in y)
        return sum(zk*yk.log() for zk, yk in zip(z, y)), y

    fan = [i for i,e in enumerate(E) if e in FAN]
    assert all(not z[i].contains(0) for i in fan)
    roots = [w[a]-w[i]/z[i] for i in fan]
    assert all(not x.overlaps(y) for x,y in combinations(roots,2))
    lo, hi = fmpq(1, 1000), fmpq(11, 10000)
    assert evaluate(lo)[0] < 0 < evaluate(hi)[0]
    for _ in range(136):
        t = (lo+hi)/2
        val, _ = evaluate(t)
        if val > 0:
            hi = t
        else:
            assert val < 0
            lo = t
    err, w = evaluate(arb(lo).union(arb(hi)))
    assert err.contains(0) and hi-lo < fmpq(1, 10**44)
    assert all(v > fmpq(37, 100000) for v in w)
    assert all(abs(u-v) > fmpq(17, 10**6) for u,v in combinations(w,2))
    end = (w[E.index((2,6))]*w[E.index((2,12))]/
           (w[E.index((0,6))]*w[E.index((0,12))]))
    assert fmpq(95,100) < end < fmpq(96,100)
    k = E.index((1, 10))
    assert all(v < w[k] for j, v in enumerate(w) if j != k)
    H = -sum(y*y.log() for y in w)
    F = H.exp()
    v = (T*column([(1-c)*(H+w[i].log()) for i in I])).entries()
    vel = [Vec(v[3*i:3*i+3]) for i in range(22)]
    near(w[a], "0.00101822934312178032")
    near(w[k], "0.06708896075650840909")
    near(H, "3.37678947970824749906")
    near(F, "29.27662686352342255242")
    near(sqnorm(v).sqrt(), "21.463974634518901")
    near((1-c)*(H+w[k].log()), "0.18709317162661676271")
    assert all((sum(W[k,j]*(H+w[I[j]].log()) for j in range(41))-
                H-w[k].log()).contains(0) for k in range(43))
    print("Entropy and infinitesimal displacement")
    print("  w_a", w[a].str(23), "w_max", w[k].str(23))
    print("  H", H.str(23), "exp(H)", F.str(23), "speed", sqnorm(v).sqrt().str(23))
    print("  maximal cosine speed", ((1-c)*(H+w[k].log())).str(23))
    return w, H, F, vel


def off(c, y, v):
    """Curvature term for the 43-contact energy in the normalized tangent chart."""
    return [((v[i].dot(v[j])-c*(sqnorm(v[i])+sqnorm(v[j]))/2)/(1-c),
             ((v[i].dot(y[j])+v[j].dot(y[i]))/(1-c))**2/2) for i,j in E]


def splitting(y, v):
    cos = {(i,j): y[i].dot(y[j]) for i,j in ALL}
    slopes = {(i,j): v[i].dot(y[j])+v[j].dot(y[i]) for i,j in ALL}
    diffs = [abs(slopes[e]-slopes[f]) for e, f in combinations(ALL, 2)
             if cos[e].overlaps(cos[f])]
    print("  overlaps", len(diffs), "minimum slope gap", min(diffs).str(20))
    assert len(diffs) == 1004 and all(g > fmpq(282,10**6) for g in diffs)
    pivots = []
    for i,j,k in combinations(range(23),3):
        if y[i].dot(y[j].cross(y[k])).contains(0):
            u = (v[i].dot(y[j].cross(y[k]))+v[j].dot(y[k].cross(y[i]))+
                 v[k].dot(y[i].cross(y[j])))
            pivots.append(abs(u))
    print("  undecided triples",len(pivots),"minimum determinant speed",min(pivots).str(20))
    assert len(pivots) == 8 and all(g > fmpq(142,1000) for g in pivots)
    return slopes


def rates(c, y, v, gamma, h, F, w, W, T, riesz):
    alpha = 1-c
    beta = 1-h if riesz else alpha

    def rate(z):
        return ((1-z)/alpha).log() if riesz else (c-z)/alpha

    lam = rate(h)
    others = [rate(y[i].dot(y[j]))/lam for i,j in combinations(range(22),2)
              if (i,j) not in E]
    farthest = [rate(y[i].dot(y[22]))/lam for i in range(22) if i not in S]
    assert 0 < lam < arb('0.000072')
    assert all(r > 26 for r in others) and all(r > 59 for r in farthest)
    oth,far = min(others),min(farthest)
    p = y[22]
    m = arb_mat([list(y[i]) for i in S])
    dx = [v[i].dot(p) for i in S]
    H = sum(g*(d/beta-g.log()) for g,d in zip(gamma,dx))
    R = H.exp()
    u = Vec(m.solve(column([beta*(H+g.log())-d for g,d in zip(gamma,dx)])).entries())
    assert u.dot(p).contains(0)
    grad = [arb(0)]*66
    for i,g in zip(S,gamma):
        for j in range(3):
            grad[3*i+j] = g*p[j]/beta
    G = arb_mat([[sum(F*w[k]*W[k,i]*W[k,j] for k in range(43))/(alpha*alpha)
                  for j in range(41)] for i in range(41)])
    vec = T.transpose()*column(grad)
    sol = G.solve(vec)
    susceptibility = (vec.transpose()*sol)[0,0]
    assert susceptibility > 0
    terms = off(c,y,v)
    A1 = F*sum(q*(a+b if riesz else a) for q,(a,b) in zip(w,terms))
    if riesz:
        near(lam, "0.000071751994525851800")
        near(A1, "-1081.58930439982456")
        near(R, "2897.43340228156204")
        near(susceptibility/2, "8.88707162454966")
        near(sqnorm(u).sqrt(), "7.32885907795")
    else:
        near(lam, "0.000071754568761779505")
        near(A1, "-1088.53390749723421")
        near(R, "2898.88423358700757")
        near(susceptibility/2, "8.88834704629064")
        near(sqnorm(u).sqrt(), "7.32888977304")
        near(R*(alpha/(1-h)).sqrt(), "2898.78023508971393")
    print("  Riesz" if riesz else "  Gaussian")
    print("  exponent",lam.str(22), "other rates",oth.str(14),far.str(14))
    print("  A1", A1.str(23), "R", R.str(23), "chi/2", (susceptibility/2).str(23))
    print("  free speed",sqnorm(u).sqrt().str(22))
    print("  last vector",*[z.str(18) for z in u])
    if not riesz:
        print("  Q amplitude",(R*(alpha/(1-h)).sqrt()).str(22))
    s = splitting(y,v+[u])
    return u,s


def check(c, X, p, weights, basis, export=None):
    _, T, W = basis
    w,H,F,v = stress(c,basis,weights)
    budget.check(c, weights, basis, w, export)
    y = X+[p]
    h = X[5].dot(p)
    m = arb_mat([list(X[i]) for i in S])
    gamma = m.transpose().solve(column([h*a for a in p])).entries()
    assert all(q > fmpq(13,100) for q in gamma)
    assert sum(gamma).contains(1)
    assert all((1+X[i].dot(X[j]))/2-c*c > fmpq(1,121) for i,j in combinations(S,2))
    assert all(X[i].dot(p) < h-fmpq(1,1000) for i in range(22) if i not in S)
    tris = [tuple(combinations(q,2)) for q in combinations(range(22),3)
            if all(e in E for e in combinations(q,2))]
    coeff = 27*sum((sum(H+w[E.index(e)].log() for e in tri)*4/9).exp()
                   for tri in tris)/(8*(3*arb.pi()).sqrt())
    assert len(tris) == 12
    near(coeff, "2.81016021768157162")
    near(h, "0.7228270978733178719644")
    near(F/43, "0.680851787523800524")
    assert arb("0.7228469849")-c < fmpq(317,10**13)
    assert ((1-c)/(1-arb("0.7228469849"))).log() > arb("1.1e-10")
    print("  ordered coefficient",(2*F).str(24),"ratio", (F/43).str(22))
    print("  clearance cosine", h.str(23), "weights",*[g.str(18) for g in gamma])
    print("  contact triangles",len(tris),"decoding correction",coeff.str(23))
    ur,sr = rates(c,y,v,gamma,h,F,w,W,T,True)
    ug,sg = rates(c,y,v,gamma,h,F,w,W,T,False)
    split_data = classifier.check(c,y,S,gamma,w,F,export)
    if export:
        with (export/"thermal.csv").open("w",newline="",encoding="ascii") as f:
            output = csv.writer(f)
            output.writerow(["i","j","core_weight","cosine","Riesz_slope","Gaussian_slope"])
            for e in ALL:
                i,j = e
                nums = [y[i].dot(y[j]),sr[e],sg[e]]
                assert all(z.rad() < arb("1e-30") for z in nums)
                output.writerow([i,j,w[E.index(e)].str(25,radius=False) if e in E else "",
                                 *(z.str(25,radius=False) for z in nums)])
    print("PASS: energy coefficients and first-order separation.")
    return sg, split_data
