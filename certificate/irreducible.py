"""All shift-free contact graphs for c* < M = c <= c+.

Interval arithmetic supplies the orientation and flip margins. Enumeration
only branches over admissible incident stars, imposing each edge at both
ends. Realizability and recentering of isolated vertices use the article.
"""
import argparse
from collections import Counter
import csv
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

from core_only import E, S, D, cross, dot, read_data, rho
from rational import I, DATA
from strata import fan_classes, neighbors, signature

ADJ = neighbors(E)[:22]
ISOLATABLE = {0,2,6,12,19}
CAP = Q(1,10**5)
DRIFT = Q(31,10**8)
CPLUS = Q("0.7228469849")
C0 = Q("0.722846984868399667")


def geometric_checks():
    seed = read_data(DATA/"seed.csv")
    def balls(r):
        return [[I.box(Q(x,S),rho+r) for x in row] for row in seed[:22]]
    X,Z,U = balls(0),balls(DRIFT),balls(CAP)
    c = I(int((C0-rho)*D),int(CPLUS*D))
    # Reference clearance maximizer from the three active planes.
    a,b,d = (X[i] for i in (5,9,16))
    w = [sum(t)/dot(a,cross(b,d)) for t in zip(cross(a,b),cross(b,d),cross(d,a))]
    p = [t/dot(w,w).sqrt() for t in w]
    last = [z+I(-D//4000,D//4000) for z in p]
    assert all(dot(p,X[i]).below(Q(22,100)) for i in ISOLATABLE)
    assert Q(22,100)+CAP+Q(1,4000)<Q(23,100)
    # Every original neighbor is closer than every core nonneighbor.
    assert 4*CAP<Q(518,10**6)
    assert 1-CAP**2 > Q(99,100)**2
    assert Q(11,200)*Q(99,100)-CAP>Q(1,20)
    assert C0-rho+CAP/20-DRIFT > CPLUS
    assert 2*CAP**2+DRIFT**2 < Q(15,10**6)**2
    signs = {}
    tested = 0
    for i,nb in enumerate(ADJ):
        for j,k in combinations(nb,2):
            # U_i ranges over a full 1e-5 cap, Z_j,Z_k over the whole slice.
            det = dot(U[i],cross(Z[j],Z[k]))
            assert det.above(Q(11,100)) or det.below(-Q(11,100)), (i,j,k)
            signs[i,j,k] = det.lo>0
            signs[i,k,j] = det.hi<0
            # For a flip, i touches both j,k. Reflect it in their span.
            den = 1+dot(Z[j],Z[k])
            assert den.above(0)
            flip = [2*c*(y+z)/den-x for x,y,z in zip(Z[i],Z[j],Z[k])]
            assert any(dot(flip,x).above(Q(78,100)) for t,x in enumerate(Z+[last])
                       if t not in (i,j,k)), (i,j,k)
            tested += 1
    print(tested,"neighbor pairs: absolute determinant > 0.11; reflected dot > 0.78.")
    return signs


def subsets(items):
    for k in range(len(items)+1):
        yield from combinations(items,k)


def stars(signs):
    """Allow isolation, or require positive spanning in the tangent plane."""
    result = []
    for i,nb in enumerate(ADJ):
        allowed = [frozenset()]
        for s in subsets(nb):
            if len(s)>=3 and all(any(signs[i,j,k] for k in s if k!=j) for j in s):
                allowed.append(frozenset(s))
        assert frozenset(nb) in allowed
        result.append(allowed)
    return result


def compatible(star_lists):
    """List all subgraphs with the allowed stars, including the empty graph."""
    def extend(todo,chosen):
        if not todo:
            yield frozenset((i,j) for i,nb in chosen.items() for j in nb if i<j)
            return
        # Branch on one vertex; a star fixes inclusion AND exclusion at its neighbors.
        i = min(todo,key=lambda v:(len(todo[v]),v))
        for mask in todo[i]:
            child = dict(todo)
            del child[i]
            for j in ADJ[i]:
                if j in child:
                    child[j] = [s for s in child[j] if (j in mask)==(i in s)]
                    if not child[j]:
                        break
            else:
                yield from extend(child,{**chosen,i:mask})
    yield from extend(dict(enumerate(star_lists)),{})


def sphere(patterns,certificate=None):
    """Order by inclusion of missing-edge sets; remove points with a conical link.

    The order of trials is fixed by the CSV order, not by a set iterator.
    This computes and checks a reduction, not just a homology calculation.
    """
    n = len(patterns)
    assert len(set(patterns))==n==1018
    lo,hi = [set() for _ in range(n)],[set() for _ in range(n)]
    for j,b in enumerate(patterns):
        for i in range(j):
            a = patterns[i]
            assert len(a)<=len(b)
            if a < b:
                lo[j].add(i)
                hi[i].add(j)
    # Number of nonempty chains by size (a diagnostic before any deletion).
    ch = [1]*n
    counts = []
    while any(ch):
        counts.append(sum(ch))
        ch = [sum(ch[i] for i in l) for l in lo]
    assert counts==[1018,13756,52150,82552,58236,15096]

    active = set(range(n))
    deleted = []
    for _ in range(n):
        for i in range(n):
            if i not in active:
                continue
            # A greatest lower neighbor must have the largest index below i;
            # analogously for a least upper neighbor.
            if lo[i] and lo[i]==lo[j:=max(lo[i])]|{j}:
                kind = "below"
            elif hi[i] and hi[i]==hi[j:=min(hi[i])]|{j}:
                kind = "above"
            else:
                continue
            assert j in active and j!=i
            assert all(patterns[k]<=patterns[j] or patterns[k]>=patterns[j]
                       for k in lo[i]|hi[i])
            for k in lo[i]:
                hi[k].remove(i)
            for k in hi[i]:
                lo[k].remove(i)
            active.remove(i)
            deleted.append((i,kind,j))
            break
        else:
            break
    assert len(deleted)==920 and len(active)==98
    assert all(lo[i]=={j for j in active if patterns[j]<patterns[i]} for i in active)

    # Two pairs of suspension vertices followed by the five vertices in cycle order.
    def star(i):
        return frozenset(e for e in E if i in e)
    atoms = [frozenset([(4,11)]),frozenset([(0,12),(4,7)]),
             frozenset([(8,13)]),star(19)]
    atoms += [frozenset([(0,12),(2,j)]) if j>2 else frozenset([(0,12),(j,2)])
              for j in (1,3,6,10)]
    atoms.append(star(12))
    assert {patterns[i] for i in active if not lo[i]}==set(atoms)
    phi = {i:frozenset(k for k,a in enumerate(atoms) if a<=patterns[i]) for i in active}
    expected = set()
    for a in [0,1]:
        for b in [2,3]:
            for t in range(5):
                tetra = [a,b,4+t,4+(t+1)%5]
                expected.update(frozenset(s) for s in subsets(tetra) if s)
    assert len(expected)==98 and set(phi.values())==expected
    for i in active:
        assert lo[i]=={j for j in active if phi[j]<phi[i]}
    assert [sum(len(s)==k for s in expected) for k in range(1,5)]==[9,29,40,20]
    if certificate:
        with certificate.open("w",encoding="ascii",newline="") as f:
            wr = csv.writer(f)
            wr.writerow(["removed_row","witness_position","witness_row"])
            wr.writerows(deleted)
    print("Order complex:",counts,"-> 920 conical links removed -> 98 nonempty faces.")
    print("PASS: remaining order is the face poset of the twice-suspended pentagon.")


def main(export=None,certificate=None):
    lists = stars(geometric_checks())
    pos,neg,_ = fan_classes()
    seen,graphs = set(),set()
    pool = [dict() for _ in range(3)]
    isolated,count = Counter(),Counter()
    data = {}
    for g in compatible(lists):
        assert g not in graphs
        graphs.add(g)
        graph = neighbors(g)
        assert all(frozenset(graph[i]) in lists[i] for i in range(22))
        missing = set(E)-g
        # M=c requires at least one contact. The all-tight core occurs only at c*.
        if not g or not missing or bool(missing & pos)!=bool(missing & neg):
            continue
        iso = tuple(i for i in range(22) if not graph[i])
        assert set(iso)<=ISOLATABLE and len(iso)<=2
        assert not any(i in iso and j in iso for i,j in E)
        sig = signature(graph,pool)
        assert sig not in seen
        seen.add(sig)
        isolated[iso] += 1
        count[len(g)] += 1
        row = (len(g)," ".join(map(str,iso)),
               " ".join(f"{i}-{j}" for i,j in sorted(missing)))
        data[row] = frozenset(missing)
    assert len(seen)==1018
    assert [count[i] for i in range(32,43)]==[2,19,32,66,145,175,196,217,133,31,2]
    assert sum(count.values())==sum(count[i] for i in range(32,43))==1018
    assert set().union(*map(set,isolated)) == ISOLATABLE
    assert sorted(r[2] for r in data if r[0]==42)==["4-11","8-13"]
    print("Compatible stars before nonemptiness and slack tests:",len(graphs))
    print("Counts by number of contacts:",dict(sorted(count.items())))
    print("Counts by isolated core set:",dict(sorted(isolated.items())))
    ordered = sorted(data,key=lambda r:(-r[0],r[1],r[2]))
    sphere([data[r] for r in ordered],certificate)
    if export:
        with export.open("w",encoding="ascii",newline="") as f:
            wr = csv.writer(f)
            wr.writerow(["contacts","isolated_core","missing_core_edges"])
            wr.writerows(ordered)
    print("PASS: 1018 pairwise nonisomorphic shift-free graph patterns; no global search run.")


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export",type=Path,help="CSV of all patterns; vertex 22 is always isolated")
    parser.add_argument("--certificate",type=Path,help="export the 920 deletions in the order complex")
    args = parser.parse_args()
    main(args.export,args.certificate)
