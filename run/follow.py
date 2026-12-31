"""Follow certified packings along selected paths of the position search.

This is a positive test, not a forest verifier. The path gives only signed
split bytes. Reconstruct all intermediate cells with unbounded integers,
recheck the witness after each change, and test the final template directly.
No C++, Rust, FLINT, binary proof files or precomputed coordinates required.
"""
import argparse
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "certificate"))
from core_only import E
from mesh import M, S, read_cover, orient
from witness import (C, D, I, TRIALS, construct, cross, dot, edges, locate,
                     placements, polygons, unrank)

Q = M*M
ROWS = read_cover()
K, R2, W, U, V = ROWS[0]
CELLS = polygons(ROWS)


def norm(v):
    return v[0]**2 + v[1]**2


def dist(a, b):
    return (a[0]-b[0])**2 + (a[1]-b[1])**2


def hull(points):
    def chain(seq):
        out = []
        for v in seq:
            while len(out) > 1 and orient(out[-2], out[-1], v) <= 0:
                out.pop()
            out.append(v)
        return out[:-1]
    pts = sorted(set(points))
    return chain(pts) + chain(reversed(pts))


class Cell:
    """Polygon with one enclosed interval point, in grid units."""
    def __init__(self, vs, point):
        self.point = point
        self.update(vs)

    def update(self, vs):
        # A two-dimensional witness box must be strictly inside every half-plane.
        # This is checked even for trims too small to request a new sweep.
        assert 3 <= len(vs) <= 18
        assert all(orient(a,b,self.point).lo > 0 for a,b in edges(vs))
        self.v = vs
        self.low = tuple(map(min,zip(*vs)))
        self.top = tuple(map(max,zip(*vs)))
        self.diam2 = dist(self.low,self.top)
        self.high = Q + sum(max(a*a,b*b) for a,b in zip(self.low,self.top))
        self.far = max(vs,key=norm)
        self.ell = [Q + norm(x) for x in vs]
        self.h = [K*l//S for l in self.ell]

    def trim(self, scores, axis=None):
        kept = [v for v,f in zip(self.v,scores) if f <= 0]
        assert kept, "A witnessed cell cannot be empty"
        if len(kept) == len(self.v):
            return False
        for (a,p),(b,q) in edges(list(zip(self.v,scores))):
            if (p > 0) == (q > 0):
                continue
            if p > 0:
                a,b,p,q = b,a,q,p
            k = axis if axis is not None else max(range(2),key=lambda j:abs(b[j]-a[j]))
            w = abs(b[k]-a[k])
            s = w - w*q//(q-p)
            x = a[k] + (s if a[k] < b[k] else -s)
            y = (w-s)*a[1-k] + s*b[1-k]
            for z in (y//w, -(-y//w)):
                kept.append((x,z) if k == 0 else (z,x))
        new = hull(kept)
        if len(new) > 18:
            assert axis is None
            return False
        lo,hi = self.low,self.top
        self.update(new)
        width = max(b-a for a,b in zip(lo,hi))
        return any(100*max(x-a,b-y) > width
                   for a,b,x,y in zip(lo,hi,self.low,self.top))

    def split(self, k):
        assert self.top[k]-self.low[k] > 1
        mid = (self.low[k]+self.top[k])//2
        # Determine the child from the exact witness, not from the signed path.
        if self.point[k].hi < mid*D:
            side = 1
        else:
            assert self.point[k].lo > mid*D, "Witness box meets the cutting line"
            side = -1
        if len(self.v) > 14:
            a,b = self.low
            c,d = self.top
            self.update([(a,b),(c,b),(c,d),(a,d)])
        self.trim([side*(v[k]-mid) for v in self.v], k)
        return side

    def unary(self, circle, wall):
        again = False
        if self.top[0] > W*M//S:
            again |= self.trim([M*x-(W+1)*Q//S for x,y in self.v])
        if norm(self.far) > R2+1:
            z = self.far
            again |= self.trim([2*dot(z,x)-norm(z)-R2-1 for x in self.v])
        if wall:
            again |= self.trim([W*Q//S-M*x for x,y in self.v])
        if circle:
            again |= self.trim([R2-sum((a+b)*x-a*b for a,b,x in zip(self.low,self.top,v))
                                for v in self.v])
        return again


def pair(a,b):
    gap = sum(max(0,x-v,u-y)**2 for x,y,u,v in zip(a.low,a.top,b.low,b.top))
    if gap > (K*a.high//S)*b.high//Q + 20:
        return False,False
    # Reduce the same nonsymmetric integer table along both axes.
    table = [[h*l//Q - dist(v,w) for l,w in zip(b.ell,b.v)]
             for h,v in zip(a.h,a.v)]

    def corrected(lines, hs, diameter):
        # floor(-x) = -ceil(x): subtract the rounded-up penalty.
        return [min(row) + (min(0,Q-1-h)*diameter)//(4*Q) for row,h in zip(lines,hs)]
    xs = corrected(table,a.h,b.diam2)
    ys = corrected(zip(*table),b.h,a.diam2)
    # Both tables use the same pre-trim cells.
    return a.trim(xs),b.trim(ys)


def marks(cells, carriers):
    upper,lower,wall = set(),set(),set()
    for i,c in enumerate(cells):
        if c.top[0] >= W*M//S:
            wall.add(i)
        if norm(c.far) >= R2:
            if c.top[1] >= 0 and c.top[0] >= -U-1:
                upper.add(i)
            if c.low[1] <= 0 and c.top[0] >= -V-1:
                lower.add(i)
    lists = (upper,lower,wall)
    assert all(i in ids for i,ids in zip(carriers,lists))
    u,l,w = (s if len(s) == 1 else set() for s in lists)
    return u|l,w


def propagate(cells, active, carriers):
    arcs,wall = marks(cells,carriers)
    active = active | arcs | wall
    for _ in range(12):
        again = set()
        while active:
            i = min(active)
            active.remove(i)
            if cells[i].unary(i in arcs,i in wall):
                again.add(i)
            for j,b in enumerate(cells):
                if j == i or j in active:
                    continue
                left,right = pair(cells[i],b)
                if left:
                    again.add(i)
                if right:
                    again.add(j)
        a,w = marks(cells,carriers)
        active = again | (a-arcs) | (w-wall)
        if not active:
            break
        arcs,wall = a,w


def matched(cells, labels, frame, corner):
    # Fix both anchors, the sign and the full label assignment in advance.
    # rational.check_frames uses x cross z, whereas placements uses z cross x.
    a,b,sign = frame[:3]
    templates = [(i,j,None) for u,v in E for i,j in ((u,v),(v,u))]
    templates += [(i,22,pair) for pair in combinations((5,9,16),2) for i in pair]
    number = templates.index((a,b,corner if b == 22 else None))
    n,*xy = ROWS[106+number]
    core = [cells[labels.index(j)] for j in range(22) if j not in (a,b)]
    assert len(core) == n
    worst = max(dist(v,(x,-sign*y))
                for cell,x,y in zip(core,xy[::2],xy[1::2],strict=True)
                for v in product(*zip(cell.low,cell.top)))
    assert worst <= 3600**2, "Expected template does not cover the witness cells"
    return number, -sign, worst


def follow(rank, paths, points, frame, corner, verbose):
    a,b,sign,*carriers = frame
    c = I(C)
    sigma = (1-c*c).sqrt()
    z = points[a]
    x = [(u-c*v)/sigma for u,v in zip(points[b],z)]
    y = cross(z,x)
    placed = []
    for j,v in enumerate(points):
        if j in (a,b):
            continue
        div = 1-dot(v,z)
        p = (M*dot(v,x)/div,sign*M*dot(v,y)/div)
        placed.append((locate(CELLS,p),j,p))
    ids,labels,coords = zip(*sorted(placed))
    assert list(ids) == unrank(rank)
    if verbose:
        print(f"Rank {rank}: anchors {a}, {b}; upper arc, lower arc, wall: {carriers}.")
        print("Occupied cells:", *ids)
    cells = [Cell([tuple(v) for v in CELLS[i]],p) for i,p in zip(ids,coords)]
    carriers = [labels.index(j) for j in carriers]
    active = set(range(21))
    history = []
    while True:
        propagate(cells,active,carriers)
        level = len(history)
        if len(paths) == 1 and level == len(paths[0]):
            number, flip, worst = matched(cells,labels,frame,corner)
            if verbose:
                print(f"After {level} splits: template {number}, reflection sign {flip}.")
                print(f"Largest squared corner distance: {worst} <= {3600**2} grid units squared.")
            return history
        choices = {abs(path[level]) for path in paths}
        assert len(choices) == 1, "Inconsistent alternatives at this node"
        op = choices.pop()
        assert 1 <= op <= 42
        i,k = divmod(op-1,2)
        signed = op*cells[i].split(k)
        paths = [path for path in paths if path[level] == signed]
        assert paths, "Missing child for the certified packing"
        history.append(signed)
        active = {i}


def read_paths(wanted, trees, parts):
    """Read a compact example or extract all candidate paths to hits in selected roots."""
    paths = defaultdict(list)
    if trees is None:
        for line in (HERE/"witness-paths.txt").read_text(encoding="ascii").splitlines():
            rank,*path = map(int,line.split())
            if rank in wanted:
                assert rank not in paths
                paths[rank].append(path)
    else:
        for r in sorted({i % parts for i in wanted}):
            raw = (trees/("tree-%06d.bin"%r)).read_bytes()
            pos = 0
            last = max(i for i in wanted if i % parts == r)
            for rank in range(r,last+1,parts):
                assert int.from_bytes(raw[pos:pos+4],"little") == rank
                pos += 4
                stack = []
                while True:
                    byte = raw[pos]
                    pos += 1
                    if 1 <= byte <= 42:
                        stack.append(byte)
                        continue
                    assert byte in (0,43,44)
                    if byte == 44:
                        pos += 1 + 8*raw[pos]
                    if byte == 43 and rank in wanted:
                        paths[rank].append(stack.copy())
                    while stack and stack[-1] < 0:
                        stack.pop()
                    if not stack:
                        break
                    stack[-1] *= -1
                assert pos <= len(raw)
    assert set(paths) == wanted, "Missing path to a local leaf"
    return paths


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--all", action="store_true", help="one path at each of the 123 witnessed ranks")
    mode.add_argument("--rank", type=int, default=77301, help="a witnessed rank (default: 77301)")
    ap.add_argument("--trees", type=Path, help="extract paths directly from a saved forest instead")
    ap.add_argument("--parts", type=int, default=503, help="modulus of the saved forest")
    ap.add_argument("--save", type=Path, help="write newly extracted and checked paths to a new file")
    args = ap.parse_args()
    if args.save and not args.trees:
        ap.error("--save requires --trees")
    if not 1 <= args.parts <= 1184040:
        ap.error("--parts must be between 1 and 1184040")

    # Same first witness as in tables/placements.csv; no table is trusted or read.
    examples = {}
    for case in TRIALS:
        X,G = construct(case)
        for rank,frame in placements(X,G,CELLS):
            examples.setdefault(rank,(X,frame,case[1]))
    assert len(examples) == 123
    if not args.all and args.rank not in examples:
        ap.error("choose a rank from tables/placements.csv")
    wanted = set(examples) if args.all else {args.rank}
    paths = read_paths(wanted,args.trees,args.parts)
    verified = {}
    for rank in sorted(wanted):
        verified[rank] = follow(rank,paths[rank],*examples[rank],verbose=not args.all)
        if len(verified) % 25 == 0:
            print("Checked",len(verified),"witness paths.",flush=True)
    if args.save:
        with args.save.open("x",encoding="ascii",newline="\n") as f:
            for rank,path in verified.items():
                print(rank,*path,file=f)
    print(f"PASS: checked {len(verified)} of 123 witness paths, {sum(map(len,verified.values()))} splits.")
    print("Positive examples only. Sibling subtrees and global exclusion are not checked here.")


if __name__ == "__main__":
    main()
