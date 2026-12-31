"""Transcribe the integer seed, edge list and proposed order reduction for Lean.

The kernel recomputes the allowed stars, enumerates compatible subgraphs,
compares the complete list, and checks the reduction; this script is not
used to infer the count or to accept any elementary deletion.
"""
import csv
from fractions import Fraction
from pathlib import Path
from mesh_input import literals

HERE = Path(__file__).resolve().parent
BASE = HERE.parent


def render():
    def read(path):
        with (BASE/path).open(encoding="ascii",newline="") as f:
            return list(csv.reader(f))
    seed = [[Fraction(x)*10**18 for x in row] for row in read("certificate/data/seed.csv")[:22]]
    if len(seed)!=22 or any(len(row)!=3 or any(x.denominator!=1 for x in row) for row in seed):
        raise ValueError("Expected 22 integer-scaled seed triples")
    points = [str(tuple(map(int,row))) for row in seed]
    edges = [(int(i),int(j)) for i,j,_ in read("tables/stress.csv")[1:]]
    if edges!=sorted(set(edges)) or len(edges)!=43 or not all(0<=i<j<22 for i,j in edges):
        raise ValueError("Unexpected core edge list")
    def mask(a):
        return sum(1<<edges.index(tuple(map(int,e.split("-")))) for e in a.split())
    patterns = [mask(row[2]) for row in read("tables/irreducible.csv")[1:]]
    active = set(range(len(patterns)))
    sequence = []
    for i,where,j in read("tables/collapse.csv")[1:]:
        i,j = int(i),int(j)
        active.remove(i)
        if j not in active or where!=("below" if patterns[j]<patterns[i] else "above"):
            raise ValueError("Bad index or direction")
        sequence.append(str((patterns[i],patterns[j])))
    last = [str(patterns[i]) for i in sorted(active)]
    return '''import Mathlib.Data.List.Permutation

/-! # Integer data for the contact stars and the proposed elementary deletions

Vertices are numbered from zero. Bit k denotes edge k in graphEdges.
A mask stores the MISSING edges. Each pair in removals gives first the
removed mask and then the proposed vertex to slide it to.
-/

namespace Tammes23.Stars
set_option maxRecDepth 16000

def centers : List (ℤ × ℤ × ℤ) := ''' + literals(points,1) + '''

def graphEdges : List (ℕ × ℕ) := ''' + literals(list(map(str,edges)),6) + '''

def removals : List (ℕ × ℕ) := ''' + literals(sequence,4) + '''

def finalMasks : List ℕ := ''' + literals(last,7) + '''

end Tammes23.Stars
'''


def check():
    if render()!=(HERE/"StarData.lean").read_text(encoding="utf-8"):
        raise SystemExit("StarData.lean differs from the seed or the proposed reduction.")
    print("Confirmed the Lean star data against the seed and CSV witnesses.",flush=True)


if __name__=="__main__":
    check()
