"""Compare run logs; optionally parse every stream without running the geometry.

This is a format and accounting check, NOT the integer proof checker.
The mathematical checks are in ../certificate/replay.rs and the article.
"""
import argparse
from collections import Counter
import csv
from math import comb
from pathlib import Path

N = comb(28,21)
FIELDS = ("residue","modulus","placements","entered","nodes","dual","local","depth")
HERE = Path(__file__).resolve().parent


def require(ok, why):
    if not ok:
        raise ValueError(why)


def read_log(path):
    rows = {}
    with path.open(encoding="ascii", newline="") as file:
        reader = csv.reader(file)
        require(tuple(next(reader)) == FIELDS, "Unexpected CSV header in "+str(path))
        for fields in reader:
            row = tuple(map(int,fields))
            require(len(row)==8 and min(row)>=0,"Invalid row: "+repr(row))
            r,m,p,e,n,d,l,h = row
            require(0 <= r < m <= N and r not in rows, "Invalid/duplicate residue")
            require(p==len(range(r,N,m)) and p>=e and n>=max(e,d+l) and h<=400,
                    "Invalid count: "+repr(row))
            rows[r] = row
    require(rows and set(rows)==set(range(len(rows))),"Missing residue")
    require(all(row[1]==len(rows) for row in rows.values()), "Inconsistent modulus")
    return rows


def syntax(path,r,m,ranks=None):
    """Read only the preorder grammar, skipping the contents of each dual."""
    data = path.read_bytes()
    pos = entered = nodes = dual = local = depth = 0
    summary = Counter(byte_count=len(data))
    for rank in range(r,N,m):
        require(int.from_bytes(data[pos:pos+4],"little")==rank, "Bad rank at "+str(pos))
        pos += 4
        stack = [0]
        start_nodes, start_local = nodes, local
        while stack:
            h = stack.pop()
            op = data[pos]
            pos += 1
            if op == 0:
                continue
            if h > depth:
                depth = h
            nodes += 1
            if op <= 42:
                if h >= 400:
                    raise ValueError("Invalid split depth")
                stack.append(h+1)
                stack.append(h+1)
            elif op == 43:
                local += 1
            elif op == 44:
                dual += 1
                count = data[pos]
                if not 1 <= count <= 43:
                    raise ValueError("Invalid dual size")
                pos += 1+8*count
                summary["weighted_rows"] += count
            else:
                raise ValueError("Unknown instruction")
        if nodes != start_nodes:
            entered += 1
        if local != start_local:
            summary["ranks_with_local_leaves"] += 1
            if ranks is not None:
                ranks[rank] = local-start_local
    require(pos==len(data),"Truncated or trailing data in "+str(path))
    return (r,m,len(range(r,N,m)),entered,nodes,dual,local,depth),summary


def audit(generated, replayed, trees, export=None):
    a,b = read_log(generated),read_log(replayed)
    require(a == b, "Generation and replay do not describe the same forest.")
    total = {FIELDS[k]:sum(row[k] for row in a.values()) for k in range(2,7)}
    require(total["placements"]==N, "Wrong number of placements")
    total["depth"] = max(row[7] for row in a.values())
    internal = total["nodes"]-total["dual"]-total["local"]
    total["splits"] = internal
    total["propagation_leaves"] = N+internal-total["dual"]-total["local"]
    total["instructions"] = N+2*internal
    require(total["propagation_leaves"] >= 0, "Inconsistent number of leaves")
    print("CSV agreement on all",len(a),"residues (counts only).")
    for k,v in total.items():
        print(f"{k}: {v:,}")
    if trees is None:
        require(export is None,"--ranks needs --scan")
        return
    sizes = Counter()
    ranks = {}
    for r in range(len(a)):
        row,info = syntax(trees/("tree-%06d.bin"%r),r,len(a),ranks)
        require(row==a[r],"Stream differs from the logs at residue "+str(r))
        sizes.update(info)
        if (r+1)%50==0:
            print(f"  parsed {r+1}/{len(a)}",flush=True)
    require(sizes["byte_count"] == 4*N+total["instructions"]+total["dual"]
            +8*sizes["weighted_rows"],"Byte accounting mismatch")
    for k,v in sorted(sizes.items()):
        print(f"{k}: {v:,}")
    require(sum(ranks.values())==total["local"], "Local count mismatch")
    if export is not None:
        with export.open("x",encoding="ascii",newline="") as f:
            w = csv.writer(f)
            w.writerow(["rank","local_leaves"])
            w.writerows(sorted(ranks.items()))
    print("Stream structure and counts agree. This does not check geometric exclusions.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--generated", type=Path, default=HERE/"generated.csv")
    p.add_argument("--replayed", type=Path, default=HERE/"replayed.csv")
    p.add_argument("--scan", metavar="TREES", type=Path,
                   help="also read every instruction, skipping dual record contents")
    p.add_argument("--ranks", metavar="NEW_CSV", type=Path,
                   help="with --scan, export ranks having local leaves and their counts")
    args = p.parse_args()
    audit(args.generated,args.replayed,args.scan,args.ranks)
