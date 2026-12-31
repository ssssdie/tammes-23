"""Certificates for the number of directions needed to improve a packing.

Only the standard library and the rational geometry checks are used.
The angular velocities, supports and separating multipliers are proposals;
all decisions are made with integers and enclosing rational intervals.
"""
import csv
from itertools import combinations
from fractions import Fraction as Q
from core_only import E, S, D, check, preconditioner, cross, dot, read_data
from rational import I, DATA, polar
from strata import patterns, neighbors
from pinning import (FIRST, SECOND, PLANE, unit, det, examples, first_exclusions,
                     second_congruences)

SEED = read_data(DATA/"seed.csv")
GROUPS = {"A":(FIRST,(5,16),4), "B":(SECOND,(5,9),6)}


def verify_moves():
    cases = list(dict.fromkeys(d for d,p in patterns()))
    assert len(cases)==106 and cases[28]==FIRST
    # Additional rows fix the last direction and work for the two
    # other corners and every subset of either support pair.
    wanted = {str(i):(drop,()) for i,drop in enumerate(cases)}
    wanted.update({"5 9":(FIRST,(5,9)), "9 16":(FIRST,(9,16))})
    with (DATA/"motions.csv").open(encoding="ascii",newline="") as f:
        rd = csv.reader(f)
        assert next(rd)==["case"]+[f"w{i}{k}" for i in range(22) for k in "xyz"]
        for key,*r in rd:
            drop,pair = wanted.pop(key)
            assert len(r)==66
            W = [tuple(map(int,r[j:j+3])) for j in range(0,66,3)]+[(0,0,0)]
            pins = 5 if len(drop)==1 else 3 if drop==FIRST else 4
            assert sum(not any(w) for w in W[:22])>=pins
            V = max(sum(map(abs,w)) for w in W)
            assert V>0
            for i,j in (set(E)-set(drop))|{(i,22) for i in pair}:
                w = [u-v for u,v in zip(W[i],W[j])]
                t = dot(w,cross(SEED[i],SEED[j]))
                err = 251 if j==22 else 1
                assert -10**6*t > S**2*(err*sum(map(abs,w))+3*V), (key,i,j)
    assert not wanted
    print("106 core motions and two with the last site pinned; normalized descent > 3e-6.")


def repair_pair(x,p,corners,c):
    """A fixed scalar product can be maintained throughout the entire path."""
    inner = {key:unit([49*t+u for t,u in zip(v,p)]) for key,v in corners.items()}
    assert all((c-dot(z,v)).above(Q(38,10**8)) for z in x for v in inner.values())
    gap = Q(2,10**6)
    for key,i in [((5,9),21),((5,16),2),((9,16),0)]:
        a = x[i]
        assert dot(a,p).abs_upper()<7*D//10
        assert all(det(a,p,x[j]).above(Q('0.02')) or det(a,p,x[j]).below(-Q('0.02'))
                   for j in (5,9,16))
        m = dot(a,corners[key])
        other = [v for v in corners if v!=key]
        lo,hi = sorted(other,key=lambda k:dot(a,corners[k]).lo)
        l,h = dot(a,corners[lo]),dot(a,corners[hi])
        assert (m-l).above(0) and (h-m).above(0)
        assert ((2*l+m)/3-dot(a,inner[lo])).above(gap)
        assert (dot(a,inner[hi])-(2*h+m)/3).above(gap)
    print("Two permanent pins: inner corners, projection margins and transversality certified.")


def midpoint(z):
    assert all(a.hi-a.lo<D//10**15 for v in z for a in v)
    return [[(a.hi+a.lo)//2 for a in v] for v in z]


def anchors():
    center,rad = check(DATA/"seed.csv")
    z = [I.box(x,rad) for x in center]
    c,x = z[-1],[z[3*i:3*i+3] for i in range(22)]
    p,corners = polar(c,x)
    for v,u in zip(x+[p],SEED):
        assert all((a-I(b*(D//S))).abs_upper()<D//10**14 for a,b in zip(v,u))
    assert all(dot(v,p).below(Q('0.722')) for i,v in enumerate(x) if i not in (5,9,16))
    for (i,j),y in corners.items():
        h = det(y,x[i],x[j])
        r = Q(1,4) if (i,j)==(5,16) else Q('0.065')
        assert h.above(r) or h.below(-r)
    # Each of the two extremal cores is shift-free with every core
    # site supported.  As in the star check, orientation cannot change.
    for drop,_,_ in GROUPS.values():
        for i,js in enumerate(neighbors(set(E)-set(drop))[:22]):
            assert len(js)>=3
            assert all(any(det(x[i],x[j],x[k]).above(Q('0.11'))
                           for k in js if k!=j) for j in js)
    repair_pair(x,p,corners,c)
    return c,x,p,corners


def label_test(key,graph,z,y,n):
    """z = reference core and corner; y = reference core and p.
    Work with the integer centers, denominator D, not machine floats.
    """
    a = [[dot(u,v) for u in z] for v in z]
    b = [[dot(u,v) for u in y] for v in y]
    allowed = {}
    for i,j in combinations(range(23),2):
        allowed[i,j] = opts = {}
        if (i,j) in graph:
            continue
        for k in range(23):
            opts[k] = [l for l in range(23) if k!=l and
                abs(a[i][j]-b[k][l])*10**7 <=
                (11+(25 if key=="A" else 90)*int(j==22)+2510*int(22 in (k,l)))*D**2]

    def extend(p,q):
        if len(p)==n:
            yield p,q
            return
        for i in range(p[-1]+1 if p else 0, 23-n+len(p)+1):
            if any(not allowed[j,i] for j in p):
                continue
            dest = allowed[p[0],i][q[0]] if p else range(23)
            for k in dest:
                if k not in q and all(k in allowed[p[h],i][q[h]] for h in range(1,len(p))):
                    yield from extend(p+(i,),q+(k,))
    matches = list(extend((),()))
    pinned = [p for p in combinations(range(23),n)
              if all(e not in graph for e in combinations(p,2))]
    assert [p for p,q in matches if p==q]==pinned
    exceptions = [(p,q) for p,q in matches if p!=q]
    assert all(22 not in p+q for p,q in exceptions)
    if key=="B":
        assert all(tuple(sorted(q)) in pinned for p,q in exceptions)
    triples = {(i,j,k) for i,j,k in combinations(range(23),3)
               if 100*abs(det(z[i],z[j],z[k]))>D**3}
    for p in pinned:
        assert any(j<22 and 100*abs(a[i][j])<73*D**2 for i,j in combinations(p,2))
        assert any(e in triples for e in combinations(p,3)) or (key=="A" and p==PLANE)
    print(key,len(pinned),"independent sets of",n,"sites;",len(exceptions),"additional assignments.")
    assert (len(pinned),len(exceptions))==((2570,198) if key=="A" else (3185,10))
    return pinned,exceptions


def obstruction(z,fixed,rows,graph,free_error):
    """Verify a positive weighting on rows, with fixed sites held still.
    Approximate inverse B of L = [A^T; ones]; its last column w sets
    the weights in the norm max |v_i|/w_i. All tests are on integers.
    """
    vertices = {i for e in rows for i in e}
    assert fixed<=vertices and set(rows)<=graph and len(set(rows))==len(rows)
    assert 22 not in vertices or 22 in fixed
    active = sorted(vertices-fixed)
    assert len(rows)==2*len(active)+1 and active
    axes = []
    for i in active:
        k = max(range(3),key=lambda j:abs(z[i][j]))
        assert 2*abs(z[i][k])>D
        axes.extend((i,j) for j in range(3) if j!=k)
    cols,touched = [],[]
    for i,j in rows:
        v = cross(z[i],z[j])
        cols.append([(int(i==a)-int(j==a))*v[k] for a,k in axes]+[D**2])
        touched.append([k for k,(a,_) in enumerate(axes) if a in (i,j)])
    B = preconditioner(list(zip(*cols)),D**2)
    w = [r[-1] for r in B]
    assert min(w)>0
    err = [(free_error if 22 in e else 450)*(D**2//10**9) for e in rows]
    ratio = Q(0)
    for i,r in enumerate(B):
        defect = 0
        for j,col in enumerate(cols):
            residual = abs(r[-1]*D**2 + sum(r[k]*col[k] for k in touched[j])-int(i==j)*D**3)
            loss = err[j]*sum(abs(r[k]) for k in touched[j])
            defect += (residual+loss)*w[j]
        ratio = max(ratio,Q(defect,D**3*w[i]))
    return ratio


def mask(f):
    return sum(1<<i for i in f)


def stresses(inputs):
    supports = {k:set() for k in GROUPS}
    worst = Q(0)
    with (DATA/"obstructions.csv").open(encoding="ascii",newline="") as f:
        rd = csv.reader(f)
        assert next(rd)==["case","pins","edges"]
        for line,(key,a,b) in enumerate(rd,2):
            graph,z,pinned = inputs[key]
            fixed = frozenset(map(int,a.split()))
            rows = [tuple(map(int,s.split("-"))) for s in b.split()]
            assert fixed not in supports[key] and 2<=len(fixed)<=GROUPS[key][2]
            supports[key].add(fixed)
            ratio = obstruction(z,fixed,rows,graph,4000 if key=="A" else 11000)
            assert 2*ratio<1, (line,a,ratio)
            worst = max(worst,ratio)
    for k,sets in supports.items():
        hit = [mask(p) for p in sets]
        assert len(hit)==(150 if k=="A" else 131)
        for p in inputs[k][2]:
            v = mask(p)
            assert any((q&v)==q for q in hit), p
    assert worst<Q("0.024")
    print("150 + 131 positive midpoint stresses; weighted defect <=",
          -(-10000*worst//1),"/ 10000.")


def main():
    verify_moves()
    c,x,p,corners = anchors()
    inputs = {}
    for key,(drop,pair,n) in GROUPS.items():
        graph = (set(E)-set(drop))|{(i,22) for i in pair}
        z = midpoint(x+[corners[pair]])
        pinned,exceptions = label_test(key,graph,z,midpoint(x+[p]),n)
        inputs[key] = graph,z,pinned
        if key=="A":
            color,slopes,triples = examples(c,x,pair,corners[pair])
            first_exclusions(DATA/"relabel.csv",x,exceptions,color,slopes,triples)
        else:
            second_congruences(x,exceptions)
    stresses(inputs)
    print("PASS: sparse motions, pinning obstructions and two-site repair. Global localization is separate.")


if __name__=="__main__":
    main()
