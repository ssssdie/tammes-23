"""Unequal outer balls. Rigorous coefficient and endpoint checks in Arb.

The profile mode takes 23 positive decimal ratios in any order. The ratio
of the largest to smallest must be at most exp(9e-11). The returned scale
multiplies the *original* ratios. It reports an enclosure even at a tie.
The proof of global optimality also requires the Tammes cover.
"""
import argparse
import csv
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from flint import arb, arb_mat, ctx, fmpq
from geometry import E, Vec
from local import sqnorm

ORDER = (22, 19, 15, 12, 0, 2, 21, 6, 20, 4, 8, 13, 5, 17, 11, 7, 3, 16, 14, 18, 9, 1, 10)
SUPPORT = (5, 9, 16)
F, G = (2, 10), (0, 4)
OPEN = ((0, 5), (2, 3))
CAP = fmpq(7228469849, 10**10)
SPAN = fmpq(9, 10**11)
ERR = arb("1e-49")


def col(values):
    return arb_mat([[x] for x in values])


def close(x, s):
    assert abs(x-arb(s)) < fmpq(1, 10**len(s.split(".")[1])), (x, s)


def radius(s):
    return s/(1-s)


def sine(r):
    return r/(1+r)


def clear(X):
    U = arb_mat([list(X[i]) for i in SUPPORT])
    A = U.inv()
    v = Vec((A*col([1]*3)).entries())
    h = 1/sqnorm(v).sqrt()
    p = v*h
    gamma = (A.transpose()*col(p*h)).entries()
    return h, p, gamma, A


class System:
    """Selected edges, with the rotation and unit-vector rows appended.

    kind 'scale': one extra variable, derivative 1 on all retained rows.
    kind 'room': fixed 22 radii, no extra variable.
    kind 'sum' or 'pivot': one extra increment at site 19 or 15.
    """
    def __init__(self, X, omitted, kind):
        self.X, self.kind = X, kind
        self.edges = [e for e in E if e not in omitted]
        m = len(self.edges)
        n = m+25
        assert n == (66 if kind == "room" else 67)
        B = arb_mat(n, n)
        for k, (i,j) in enumerate(self.edges):
            for d in range(3):
                B[k,3*i+d],B[k,3*j+d] = X[j][d],X[i][d]
            if n==67:
                B[k,66] = int(kind=="scale" or (15 if kind=="pivot" else 19) in (i,j))
        for i,x in enumerate(X):
            for j in range(3):
                B[m+i,3*i+j] = x[j]
                ej = Vec(int(j==a) for a in range(3))
                for k,b in enumerate(x.cross(ej)):
                    B[m+22+k,3*i+j] = b
        T = B.solve(arb_mat([[int(i==j) for j in range(m)] for i in range(n)]))
        assert all(x.is_finite() and x.rad() < arb("1e-65") for x in T.entries())
        self.T = T
        self.cols = list(zip(*T.tolist()))
        self.lengths = [sqnorm(v).sqrt() for v in self.cols]
        self.total = (T*col([1]*m)).entries()

    def prices(self):
        assert self.kind == "scale"
        assert sum(self.lengths)<183 and all(a<8 for a in self.lengths)
        w = {e:v[-1] for e,v in zip(self.edges,self.cols)}
        assert all(a>arb(".00037") for a in w.values())
        assert sum(w.values()).contains(1)
        return [sum((w[e] for e in w if i in e), arb(0))/2 for i in range(23)]

    def solve(self, residual):
        """Project each proposal into the exact slice by applying T afresh.

        The last residual, not the number of steps, certifies the enclosure.
        The paper gives ||error|| <= 6100 ||residual||_infinity in all cases.
        """
        r = [arb(0)]*len(self.edges)
        for _ in range(24):
            z = (self.T*col(r)).entries()
            v = [Vec(z[j:j+3]) for j in range(0,66,3)]
            nodes = [x*(1-sqnorm(a)).sqrt()+a for a,x in zip(v,self.X)]
            extra = z[66] if len(z)>66 else arb(0)
            errors = residual(nodes,extra,self.edges)
            if all(abs(e)<arb("1e-55") for e in errors):
                break
            r = [(a-b).mid() for a,b in zip(r,errors)]
        else:
            raise ArithmeticError("No small residual in the certified slice.")
        lim = arb("1e-8") if self.kind=="scale" else arb("3e-7")
        assert sqnorm(z) < lim**2
        error = arb(0,ERR)
        v = [Vec(a+error for a in p) for p in v]
        nodes = [x*(1-sqnorm(a)).sqrt()+a for a,x in zip(v,self.X)]
        return nodes, extra+error


def check_order(c,X):
    assert sorted(ORDER)==list(range(23))
    scale = [System(X,[e],"scale") for e in (F,G)]
    p,q = [s.prices() for s in scale]
    for i,j in combinations(ORDER,2):
        assert q[j]-q[i] > arb(".00048")
        if (i,j)==(0,2):
            assert p[i]-p[j]>arb(".003")
        else:
            assert p[j]-p[i]>arb(".00048")
    assert q[2]-p[0]>arb(".00162")
    assert all(q[i]-p[i]>arb(".00114") for i in (4,5,7))
    assert all(pr[i]<arb(".039") for pr in (p,q) for i in ORDER[:10])
    assert all(pr[i]>arb(".046") for pr in (p,q) for i in ORDER[10:])
    assert arb(".03907") < (-arb(".009")).exp()/23
    assert arb(".04593") > arb(".009").exp()/23
    coeff = arb(10)/23-sum(q[i] for i in ORDER[:10])
    close(coeff,"0.26723564536002475")
    print("  Both inverse systems; only order reversal: slots 0 and 2.")
    print("  Optimal power mean, first log derivative",coeff.str(21))
    return scale,p,q


def assigned(c,systems,x):
    """x[i] is the log profile already assigned to label i."""
    r = radius(((1-c)/2).sqrt())
    d = 2*(1-c)/(1+r)

    def residual(nodes,tau,edges):
        S = [sine(r*(tau/d+a).exp()) for a in x]
        return [nodes[i].dot(nodes[j])+2*S[i]*S[j]-1 for i,j in edges]
    results = [system.solve(residual) for system in systems]
    (X1,a),(X2,b) = results
    lam = a.min(b)/d
    if a<b:
        return lam,X1,"2-10"
    if b<a:
        return lam,X2,"0-4"
    return lam,[Vec(u.union(v) for u,v in zip(i,j)) for i,j in zip(X1,X2)],"unresolved or tied"


def load_profile(profile):
    data = [Fraction(s) for s in profile]
    if len(data)!=23 or min(data)<=0:
        raise ValueError("Need 23 positive ratios.")
    a = min(data)
    v = sorted((u/a for u in data), reverse=True)
    x = [None]*23
    for i,r in zip(ORDER,v):
        x[i] = arb(fmpq(r.numerator,r.denominator)).log()
    if not x[22] <= SPAN:
        raise ValueError("The ratio spread exceeds the certified domain.")
    return x,arb(fmpq(a.numerator,a.denominator))


def derivatives(X, p, kind):
    """Uniform first and second derivative bounds with respect to support height.

    Differentiate in ambient space. Keep the same rotation slice throughout.
    A Neumann box is refined six times; no inverse at a rounded solution is
    taken as exact. The last m components are the extra size variables.
    """
    m=1 if kind=="room" else 2
    sites=[15,19][:m]
    core=[e for e in E if e not in (OPEN if m==1 else [F])]
    edges=core+[(i,22) for i in SUPPORT]
    N=69+m
    def matrix(Z):
        B=arb_mat(N,N)
        for k,(i,j) in enumerate(edges):
            for a in range(3):
                B[k,3*i+a]=Z[j][a]
                B[k,3*j+a]=Z[i][a]
            for r,v in enumerate(sites):
                B[k,69+r]=int(v in (i,j))
        for i,x in enumerate(Z):
            for j in range(3):
                B[len(edges)+i,3*i+j]=x[j]
        for i,x in enumerate(X):
            for j in range(3):
                ej=Vec(int(j==k) for k in range(3))
                for k,val in enumerate(x.cross(ej)):
                    B[N-3+k,3*i+j]=val
        return B
    B0=matrix(X+[p])
    T=B0.inv()
    Z=[Vec(u+arb(0,arb('3.1e-7' if i<22 else '1.6e-6')) for u in x) for i,x in enumerate(X+[p])]
    B=matrix(Z)
    C=arb_mat([[int(i==j) for i in range(N)] for j in range(N)])-T*B
    r=max(sum(abs(x) for x in row).upper() for row in C.tolist())
    assert r<fmpq(1,1000)

    def solve(b):
        q=T*col(b)
        d=max(abs(x).upper() for x in q.entries())
        y=arb_mat([[arb(0,2*d)] for _ in range(N)])
        for k in range(6):
            y=q+C*y
        return y.entries()
    z1=solve([0]*len(core)+[1]*3+[0]*26)
    v=[Vec(z1[a:a+3]) for a in range(0,69,3)]
    z2=solve([-2*v[i].dot(v[j]) for i,j in edges]+[-v[i].dot(v[i]) for i in range(23)]+[0]*3)
    mu=arb(".999").union(arb(1)); L=arb(4).union(arb(16))
    slope = 1-sum(mu*x for x in z1[-m:])
    bend = sum(mu*(a+L*b*b+L*b) for a,b in zip(z2[-m:],z1[-m:]))
    if m == 1:
        assert arb("-1.92") < slope < arb("-1.89") and bend > 700
    else:
        assert arb("-.04") < slope < arb("-.02") and bend > 1200
    print("  Arc",m,"inverse defect",r.str(9),"slope",slope.str(10),
          "curvature numerator",bend.str(10))


def incident(M,i):
    return [sum(v[j] for e,v in zip(M.edges,M.cols) if i in e)
            for j in range(len(M.total))]


def endpoint(c, X, h, p, gamma, r, big):
    f = [arb(0)]*66
    for i,g in zip(SUPPORT,gamma):
        f[3*i:3*i+3] = [g*z for z in p]
    U = System(X, OPEN, "room")
    V = System(X, [F], "sum")

    def value(vv,mu=0):
        return -sum(x*y for x,y in zip(f,vv))+(mu*vv[66] if len(vv)==67 else 0)

    assert sum(U.lengths)<447 and all(a<30 for a in U.lengths)
    assert all(value(v)>arb(".01") for v in U.cols)
    E15 = incident(U,15)
    assert sqnorm(E15)<36 and arb(".344")<value(E15)<arb(".345")
    assert all(value(v)>arb(".002")*a for v,a in zip(U.cols,U.lengths))
    for i in set(range(22))-{15}:
        z = incident(U,i)
        assert value(z)>arb(".46")+arb(".0009")*sqnorm(z).sqrt()
    gain = value(U.total)
    close(gain,"23.451324105008")
    for i,j in OPEN:
        speed = (X[i].dot(U.total[3*j:3*j+3])+X[j].dot(U.total[3*i:3*i+3]))
        rate = -X[i].dot(E15[3*j:3*j+3])-X[j].dot(E15[3*i:3*i+3])
        assert -54<speed<-53 and arb('.76')<rate<arb('.77')
    slope = -big*(1+big)/(r*(1+r))*(1+2*(1-c)*gain/(1-h))
    close(slope,"-47.90679687832")
    assert sum(V.lengths)<6000 and 358<V.total[-1]<359
    assert -282<value(V.total)<-281
    D15 = incident(V,15)
    assert sqnorm(D15)<85**2 and arb("5.04") < D15[-1] < arb("5.05")
    assert arb("3.93") < -value(D15) < arb("3.94")
    assert sqnorm([x-80*y for x,y in zip(V.total,D15)]) < 832**2
    for mu in (fmpq(999,1000),fmpq(1)):
        for xi in (fmpq(1),fmpq(104,100)):
            def row(v):
                return xi*value(v)+mu*v[66]
            assert 65<row(V.total)<78
            assert all(row(v)>arb(".002")*a for v,a in zip(V.cols,V.lengths))
            for i in set(range(22))-{19,15}:
                acc = incident(V,i)
                assert row(acc)>1+arb(".002")*sqnorm(acc).sqrt()
            if xi==1:
                assert row(D15)>arb("1.09")
            else:
                assert row(D15)<arb(".95")
    t = CAP-c
    low = ((1-c-t)/2).sqrt()
    assert arb("3.16e-11")<t<arb("3.17e-11")
    s0 = ((1-c)/2).sqrt()
    assert arb(".37225") < low < s0 < arb(".37226")
    # Ranges for any competing core ball and the relaxed largest ball.
    a = radius(low)
    b = radius(s0+arb("5e-7")/(2*low))
    d = radius((1-h-arb("4e-7"))/(2*s0))
    e = radius((1-h+arb("4e-7"))/(2*low))
    assert arb(".59301")<a<b<arb(".59302")<arb(".59307")<d<e<arb(".59309")
    assert (a/e)**2*((1+a)/(1+e))**2 > arb(".999")
    assert 4 < 2/(2*s0*(1-low))
    assert (2/sine(a)+2)/(2*low*(1-sine(e))) < 16
    for kind in ("room","sum"):
        derivatives(X,p,kind)
    print("  Largest-ball clearance gain",gain.str(22),"slope dR/dr",slope.str(22))
    print("  Sum optimum: extra site 19, normalized growth", V.total[-1].str(22))
    print("  Cosine-rate loss",(-value(V.total)).str(22))

    def residual(nodes,x,edges):
        return [nodes[i].dot(nodes[j])-c-t+(x if active in (i,j) else 0)
                for i,j in edges]
    out=[]
    # At the kink the inserted increment is at site 15 instead of 19.
    C15 = System(X,[F],"pivot")
    assert sum(C15.lengths)<340
    assert 71<C15.total[-1]<72
    for name,T in (("largest",U),("turn",C15),("sum",V)):
        active = 15 if name=="turn" else 19
        Z,u = T.solve(residual)
        H,P,_,_ = clear(Z)
        mid = radius(low+u/(2*low)) if name!="largest" else radius(low)
        last = radius((1-H)/(2*low))
        assert all(u.rad()<arb('1e-43') for u in [H,mid,last])
        assert all(Z[i].dot(Z[j]) < CAP for i,j in (OPEN if name=="largest" else []))
        assert all(Z[i].dot(P)<H-arb(".001") for i in range(22) if i not in SUPPORT)
        if name!="largest":
            assert mid>radius(low) and last>mid
        print(" ",name,"floor",a.str(23),"site",active,mid.str(23),"site 22",last.str(23))
        out.append((name,Z+[P],[mid if i==active else a for i in range(22)]+[last]))
    assert out[0][2][-1]>out[1][2][-1]>out[2][2][-1]
    return out


def check(c,X,export=None,profile=None):
    print("Unequal radii: sorting, the two-size design and minimum-radius constraints")
    s = ((1-c)/2).sqrt()
    r = radius(s)
    d = 2*(1-c)/(1+r)
    assert arb(".347")<d<arb(".349")
    assert 1-2*sine(r*(-arb(SPAN)).exp())**2 < c+arb('3.15e-11') < CAP
    assert 1-2*sine(r*arb(SPAN).exp())**2 > c-arb("3.15e-11")
    h,p,gamma,A = clear(X)
    close(h,"0.72282709787331787196")
    assert sqnorm(gamma) < arb(".7")**2
    assert sqnorm(A.entries()) < arb("2.34")**2
    assert all(g>arb(".137") for g in gamma)
    assert all(sum(i in e for e in E) <= 5 for i in range(22))
    assert (15,19) not in E and set(SUPPORT).isdisjoint([15,19])
    assert all(X[i].dot(p)<h-arb(".001") for i in range(22) if i not in SUPPORT)
    big = radius((1-h)/(2*s))
    close(big,"0.59308059605910789072")
    close(big/r,"1.00011431081117")
    assert radius((1-h)/(2*s)-arb("1.5e-8"))/(r*arb(SPAN).exp())>arb("1.0001142")
    print("  All core balls equal: last radius",big.str(23),"ratio",(big/r).str(21))
    scale,prices1,prices2 = check_order(c,X)
    results = endpoint(c,X,h,p,gamma,r,big)
    if profile is not None:
        x,base = load_profile(profile)
        lam,_,lost = assigned(c,scale,x)
        print("  Input assignment by decreasing radius:", *ORDER)
        print("  Maximal common multiplier", (r*lam.exp()/base).str(37))
        print("  Omitted edge:",lost)
    else:
        # Both open half-spaces and a balanced double fan.
        for k,want in [(5,"2-10"),(6,"unresolved or tied"),(10,"0-4")]:
            x = [arb(SPAN if i in ORDER[:k] else 0) for i in range(23)]
            lam,Z,lost = assigned(c,scale,x)
            assert lost==want and lam.rad()<arb("1e-45")
            assert all(x.rad()<arb("1e-43") for p0 in Z for x in p0)
            print("  Top",k,"at full log spread: log scale",lam.str(19),"omitted",lost)
            if k==10:
                small = r*lam.exp()
                large = small*arb(SPAN).exp()
                volume = (10*large**3+13*small**3)/(23*r**3)-1
                print("  Two-size design",large.str(24),small.str(24),"volume gain",volume.str(20))
                results.append(("ten",Z+[p],[large if i in ORDER[:10] else small for i in range(23)]))
    if export:
        export.mkdir(exist_ok=True,parents=True)
        with (export/"prices.csv").open("w",encoding="ascii",newline="") as file:
            out = csv.writer(file)
            out.writerow(["rank","slot","omit_2_10","omit_0_4"])
            for k,i in enumerate(ORDER,1):
                out.writerow([k,i,prices1[i].str(25,radius=False),prices2[i].str(25,radius=False)])
        with (export/"designs.csv").open("w",encoding="ascii",newline="") as file:
            out = csv.writer(file)
            out.writerow(["design","slot","radius","x","y","z"])
            for kind,nodes,radii in results:
                for i,(node,rad) in enumerate(zip(nodes,radii)):
                    assert all(z.rad()<arb("1e-40") for z in (*node,rad))
                    out.writerow([kind,i,*(z.str(35,radius=False) for z in (rad,*node))])
    print("PASS: unequal-radius coefficients, marginal orders, strict dual tests, arc curvatures and enclosures.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions are required.")
    from algebra_check import run
    ap=argparse.ArgumentParser(description=__doc__)
    group=ap.add_mutually_exclusive_group()
    group.add_argument("--profile",nargs=23,metavar="RATIO")
    group.add_argument("--export",type=Path)
    args=ap.parse_args()
    ctx.prec=1024
    check(*run(),args.export,args.profile)
