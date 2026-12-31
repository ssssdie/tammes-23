"""Equality of Gram entries from contacts and strict orientation tests."""
from itertools import combinations, permutations

EDGES = list(combinations(range(22),2))


def edge(i,j):
    return (i,j) if i<j else (j,i)


def gram_colors(contacts, sign):
    """Same color implies same scalar product on a set of 22 unit vectors.

    sign(a,b,c) is a certified strict orientation (+1 or -1), or
    zero when the triple is undecided. No zero is used to merge colors.

    The anchor pair is ordered. The remaining two points can be
    interchanged. The product of determinant signs determines the sign
    of the product of the two normal components.
    """
    color = {e:(-1 if e in contacts else j) for j,e in enumerate(EDGES)}
    orient = {q:sign(*q) for q in permutations(range(22),3)}
    assert set(orient.values()) <= {-1,0,1}
    rules = []
    for a,b in permutations(range(22),2):
        for u,v in EDGES:
            if a in (u,v) or b in (u,v):
                continue
            s = orient[a,b,u]*orient[a,b,v]
            if s:
                rules.append(((u,v),s,edge(a,b),edge(a,u),edge(b,u),edge(a,v),edge(b,v)))
    while True:
        parent = {i:i for i in color.values()}

        def root(a):
            while parent[a]!=a:
                a = parent[a]
            return a
        seen = {}
        for e,s,ab,au,bu,av,bv in rules:
            u = (color[au],color[bu])
            v = (color[av],color[bv])
            key = (s,color[ab],min(u,v),max(u,v))
            i,j = root(color[e]),root(seen.setdefault(key,color[e]))
            parent[max(i,j)] = min(i,j)
        new = {e:root(i) for e,i in color.items()}
        if new==color:
            return color
        color = new
