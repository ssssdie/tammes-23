"""Rational bounds and contact-graph census for the positive-thickness chambers.

This check uses the existence box of core_only.py, not the large forest.
The analytic bijection between slacks and the polytope is proved in the
article. It does not follow from enumerating graphs or sampling packings.
"""
import argparse
import csv
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
from core_only import E, S, read_data, rho, dot, cross
from rational import I, DATA


def uniform_bounds():
    # Strict ranges for each derivative of a spherical azimuth.
    h, u = Q(722,1000), Q(724,1000)
    for a,b in [(h,u),(Q(445,1000),Q(447,1000))]:
        det = 1+2*h*h*a-2*u*u-b*b
        diff = max(abs(h-u*b),abs(u-h*a))
        crossdiff = max(abs(a-u*u),abs(b-h*h))
        assert det > Q(17,100) and 2*(2*diff+crossdiff) < 3
        assert h-u*b > Q(19,100) and 1-u*u > Q(47,100)
    assert Q(245,19)+Q(145,47)+Q(300,34) < 26
    delta = Q(5,10**7)
    # exp(x) <= 1/(1-x), 0 <= x < 1.
    bmax = 1/(1-26*delta)
    assert bmax-1 < Q(14,10**6) and 26*bmax*Q(3,2) < 40
    assert Q(2,10**6)+Q(14,10**6)*Q(3,2)+40*delta < Q(1,20000)
    assert Q(9007,20000) < 1
    # Circumradius, area and matrix bounds for perturbed polar vertices.
    assert Q(74,100)**2 < 2-2*u and Q(722,1000)/Q(100003,100000) > Q(72,100)
    assert Q(72,100)*Q(74,100)**3/2 > Q(14,100)
    assert 3 < (13*Q(14,100))**2
    change = Q(31,10**8)
    assert 13/(1-13*change) < 14
    vmove = 14*(change*Q(100003,100000)+2*Q(317,10**13))
    assert vmove < Q(5,10**6) and vmove+change*Q(100003,100000)<Q(2,10000)
    print("Uniform bounds: derivative defect < 1/20000; polar displacement < 5e-6.")


def polar_margin():
    """Apply the componentwise 1e-15 existence box directly, before refinement."""
    rows = read_data(DATA/"seed.csv")
    X = [[I.box(Q(x,S),rho) for x in row] for row in rows[:22]]
    c = I.box(Q("0.722846984868399667"),rho)
    d = dot(X[6],X[12])
    assert d.above(Q("0.4459")) and d.below(Q("0.4460"))
    assert all((dot(X[i],X[j])-c).below(-Q(518,10**6))
               for i,j in combinations(range(22),2) if (i,j) not in E)
    good = set()
    for triple in combinations(range(22),3):
        a,b,g = (X[i] for i in triple)
        den = dot(a,cross(b,g))
        if den.lo <= 0 <= den.hi:
            continue
        v = [c*sum(k)/den for k in zip(cross(a,b),cross(b,g),cross(g,a))]
        if not all((dot(x,v)-c).below(-Q(2,10000))
                   for i,x in enumerate(X) if i not in triple):
            continue
        good.add(triple)
        n2 = dot(v,v)
        if triple == (5,9,16):
            assert n2.above(Q("1.00002751")**2) and n2.below(Q("1.00002752")**2)
        else:
            assert n2.below(Q("0.999186")**2)
    assert len(good) == 40 and (5,9,16) in good
    print("Existence box: endpoint dot in (0.4459, 0.4460); 40 polar vertices with margin.")


def fan(hub,rim):
    return ({tuple(sorted((hub,i))) for i in rim},
            {tuple(sorted(e)) for e in zip(rim,rim[1:])})


def fan_classes():
    s1,r1 = fan(0,[6,4,7,5,12])
    s2,r2 = fan(2,[6,1,10,3,12])
    pos,neg = s1|r2,s2|r1
    outside = set(E)-pos-neg
    assert not pos & neg and len(pos)==len(neg)==9 and len(outside)==25
    assert set(E)==pos|neg|outside
    return pos,neg,outside


def patterns():
    pos,neg,outside = fan_classes()
    corners = list(combinations((5,9,16),2))
    choices = [(e,) for e in sorted(outside)] + list(product(sorted(pos),sorted(neg)))
    return list(product(choices,corners))


def neighbors(edges):
    a = [[] for _ in range(23)]
    for i,j in edges:
        a[i].append(j)
        a[j].append(i)
    return a


def signature(graph,pool):
    """Intern each round jointly across the entire family under comparison."""
    colors = list(map(len,graph))
    for ids in pool:
        keys = [(colors[i],tuple(sorted(colors[j] for j in nb))) for i,nb in enumerate(graph)]
        colors = [ids.setdefault(key,len(ids)) for key in keys]
    return tuple(sorted(colors))


def census(export=None):
    pool = [dict() for _ in range(3)]
    seen = set()
    rows = []
    for deleted,pair in patterns():
        graph = (set(E)-set(deleted)) | {(i,22) for i in pair}
        assert len(graph)==45-len(deleted)
        sig = signature(neighbors(graph),pool)
        assert sig not in seen
        seen.add(sig)
        rows.append([len(graph),*deleted[0],*(deleted[1] if len(deleted)>1 else ["",""]),*pair])
    assert len(seen)==318 and sum(row[0]==44 for row in rows)==75
    assert 7*((1+(2**9-1)**2)*2**25-1)==61332602748921
    print("Contact census: 318 different vertex graphs; 75 have 44 contacts, 243 have 43.")
    if export:
        with export.open("w",newline="",encoding="utf-8") as f:
            w = csv.writer(f)
            w.writerow(["contacts","drop1_i","drop1_j","drop2_i","drop2_j","support_i","support_j"])
            w.writerows(rows)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--export",type=Path,help="write the 318 labeled vertex patterns as a CSV")
    args = ap.parse_args()
    uniform_bounds()
    polar_margin()
    census(args.export)
    print("PASS: auxiliary checks for the face structure. No global search performed.")
