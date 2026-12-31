"""Direct constructions at c+ and a check on which roots can be genuine.

Each example is independently certified by a contraction for 69 variables.
The one or two absent core contacts and the free supports refer to the
labels of the paper. This is not an optimizer or a global proof checker.
"""
import argparse
import csv
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path
from core_only import E, S, D, read_data, preconditioner, dot, cross
from mesh import M, DATA, read_cover, orient
from rational import I
from strata import patterns

N = 69
C = 7228469849*(D//10**10)
REF = [[q*(D//S) for q in row] for row in read_data(DATA/"seed.csv")]
TRIALS = [(((1,14),),(5,9)), (((3,18),),(5,16))]
RAD = D//10**20
FAN_EDGE = (3,12)


def system(pts,kept):
    """Jacobian and residual, multiplied by D and D^2, respectively."""
    J,F = [],[]
    for i,v in enumerate(pts):
        row = [0]*N
        row[3*i:3*i+3] = [2*x for x in v]
        J.append(row)
        F.append(dot(v,v)-D*D)
    for i,j in sorted(kept):
        row = [0]*N
        row[3*i:3*i+3], row[3*j:3*j+3] = pts[j], pts[i]
        J.append(row)
        F.append(dot(pts[i],pts[j])-C*D)
    # Linear slice on just the core, through the rounded input.
    for k in range(3):
        row = [cross(x,[int(t==j) for t in range(3)])[k]
               for x in REF[:22] for j in range(3)] + [0]*3
        J.append(row)
        F.append(dot(row,[a for p in pts for a in p]))
    assert len(J)==len(F)==N and all(len(r)==N for r in J)
    return J,F


def construct(case):
    deleted,pair = case
    graph = (set(E)-set(deleted)) | {(i,22) for i in pair}
    kept = graph-{FAN_EDGE} if len(deleted)==1 else graph
    assert len(kept)==43
    pts = REF
    # Propose a box; success of the numerical iteration is never assumed.
    for step in range(8):
        J,F = system(pts,kept)
        if step in (0,3):
            B = preconditioner(J,D)
        move = [dot(row,F)//(D*D) for row in B]
        pts = [[x-move[3*i+j] for j,x in enumerate(p)] for i,p in enumerate(pts)]
    J,F = system(pts,kept)
    B = preconditioner(J,D)
    residual = Q(max(abs(dot(row,F)) for row in B),D**3)
    L = Q(max(sum(map(abs,row)) for row in B),D)
    cols = [[(k,x) for k,x in enumerate(col) if x] for col in zip(*J)]
    defect = Q(max(sum(abs(sum(row[k]*x for k,x in col)-int(i==j)*D**2)
                         for j,col in enumerate(cols)) for i,row in enumerate(B)),D**2)
    rad = Q(RAD,D)
    contraction = defect+6*rad*L
    assert residual < Q(1,10**24) and L < 10**7 and defect < Q(1,10**18)
    assert contraction < 1 and residual+contraction*rad < rad
    X = [[I(a-RAD,a+RAD) for a in p] for p in pts]
    # All points are distinct, all unprescribed edges strict. The single
    # redundant equality in the 44-edge case follows by reflection.
    for i,j in combinations(range(23),2):
        a = dot(X[i],X[j])
        if (i,j) not in graph:
            assert a.hi < C, (case,i,j)
        else:
            assert a.lo <= C <= a.hi and a.hi < D
    if len(deleted)==1:
        assert dot(X[0],cross(X[6],X[4])).hi < 0
        assert dot(X[2],cross(X[6],X[1])).lo > 0
    # Strictly inside the component's localization ball, after the common
    # isometry aligning the seed: the exact reference is within 1e-15 per entry.
    assert sum((abs(x-y)+RAD+D//10**15)**2 for a,b in zip(pts[:22],REF)
               for x,y in zip(a,b)) < (3*D//10**7)**2
    return X,graph


def rank(cells):
    assert len(set(cells))==len(cells)==21
    first = r = 0
    for j,i in enumerate(sorted(cells)):
        assert first <= i < 28
        r += sum(comb(27-k,20-j) for k in range(first,i))
        first = i+1
    return r


def unrank(r):
    assert 0 <= r < comb(28,21)
    out = []
    for k in range(28):
        if len(out)==21:
            break
        b = comb(27-k,20-len(out))
        if r < b:
            out.append(k)
        else:
            r -= b
    assert r==0 and len(out)==21
    return out


def polygons(rows):
    V = rows[2:78]
    return [[V[j] for j in row[1:]] for row in rows[78:106]]


def edges(cell):
    return zip(cell,cell[1:]+cell[:1])


def locate(cells,p):
    for i,cell in enumerate(cells):
        if all(orient(a,b,p).lo>0 for a,b in edges(cell)):
            return i
    raise ValueError("no strictly interior mesh cell for a witness")


def placements(X,graph,cells):
    """A subset of marked frames suffices. Use only strict tests on the arcs."""
    adj = [set() for _ in X]
    for i,j in graph:
        adj[i].add(j)
        adj[j].add(i)
    c = I(C)
    sigma = (1-c*c).sqrt()
    for a in range(23):
        if len(adj[a])<3:
            continue
        for b in sorted(adj[a]):
            wall = adj[b]-{a}
            if not wall:
                continue
            ez = X[a]
            ex = [(x-c*y)/sigma for x,y in zip(X[b],ez)]
            ey = cross(ez,ex)
            for sign in (1,-1):
                cand = adj[a]-{b}
                plus = [i for i in cand if (sign*dot(ey,X[i])).lo>0
                        and (2*dot(ex,X[i])+sigma).lo>0]
                minus = [i for i in cand if (sign*dot(ey,X[i])).hi<0
                         and (20*dot(ex,X[i])+17*sigma).lo>0]
                if not plus or not minus:
                    continue
                occupied = []
                for i,x in enumerate(X):
                    if i==a or i==b:
                        continue
                    div = 1-dot(x,ez)
                    assert div.lo>0
                    p = (M*dot(x,ex)/div,sign*M*dot(x,ey)/div)
                    occupied.append(locate(cells,p))
                r = rank(occupied)
                assert sorted(occupied)==unrank(r)
                yield r,[a,b,sign,min(plus),min(minus),min(wall)]


def prevented(r,rows,cells):
    """At an original cell a matched target must be within 3602 grid units.

    Even the test for one target at a time (without injectivity) suffices
    for the extra roots of the recorded computation.
    """
    active = [cells[i] for i in unrank(r)]
    def possible(p,cell):
        for a,b in edges(cell):
            det = orient(a,b,p)
            if det<0 and det*det > 3602**2*sum((v-w)**2 for v,w in zip(a,b)):
                return False
        return True
    for n,*xy in rows[106:]:
        assert len(xy)==2*n
        for sign in (1,-1):
            if all(any(possible((xy[2*i],sign*xy[2*i+1]),cell) for cell in active)
                   for i in range(n)):
                return False
    return True


def verify_ranks(path,found,rows,cells):
    with path.open(encoding="ascii",newline="") as f:
        rd = csv.reader(f)
        assert next(rd)==["rank","local_leaves"]
        local = {}
        for a,b in rd:
            r,n = int(a),int(b)
            assert 0<=r<comb(28,21) and n>0 and r not in local
            local[r]=n
    assert set(found) <= set(local), "missing certified placement"
    extra = sorted(set(local)-set(found))
    for r in extra:
        assert prevented(r,rows,cells), ("undecided placement",r)
    print("All witnessed ranks occur; other ranks with local leaves excluded:",extra)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--all",action="store_true",help="also certify all 318 vertex configurations")
    ap.add_argument("--coordinates",type=Path,help="export the 318 certified boxes; requires --all")
    ap.add_argument("--export",type=Path,help="write the marked frame for each witnessed root")
    ap.add_argument("--ranks",type=Path,help="check local ranks extracted from the primary forest")
    args = ap.parse_args()
    if args.coordinates and not args.all:
        ap.error("--coordinates requires --all")
    cases = patterns()
    rows = read_cover()
    cells = polygons(rows)
    found,coords = {},[]
    for j,case in enumerate(cases if args.all else TRIALS):
        X,graph = construct(case)
        if case in TRIALS:
            for r,record in placements(X,graph,cells):
                found.setdefault(r,[cases.index(case),*record])
        if args.coordinates:
            for i,p in enumerate(X):
                coords.append([j,i,*[(z.lo+z.hi)//2 for z in p]])
        if args.all and (j+1)%25==0:
            print("Constructed",j+1,"of",len(cases),flush=True)
    assert len(found)==123
    print("Two directly certified packings at c+ witness",len(found),"distinct marked roots.")
    if args.all:
        print("PASS: all 318 vertex configurations enclosed to 1e-20 per coordinate.")
    if args.ranks:
        verify_ranks(args.ranks,found,rows,cells)
    if args.export:
        with args.export.open("w",encoding="ascii",newline="") as f:
            w = csv.writer(f)
            w.writerow(["rank","case","A","B","sign","upper","lower","wall"])
            for r in sorted(found):
                w.writerow([r,*found[r]])
    if args.coordinates:
        with args.coordinates.open("w",encoding="ascii",newline="") as f:
            w = csv.writer(f)
            w.writerow(["case","point","x_times_1e32","y_times_1e32","z_times_1e32"])
            w.writerows(coords)


if __name__=="__main__":
    main()
