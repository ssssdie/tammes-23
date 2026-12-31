"""Convert just the integer mesh to Lean literals. No numerical search.

The proof does not rely on this program to find the correct cancellation
or boxes: the kernel checks the tests and the edge permutation itself.
"""
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT = HERE.parent / "certificate" / "data" / "cover.txt"


def literals(seq, n):
    return "[\n    "+",\n    ".join(", ".join(seq[i:i+n]) for i in range(0,len(seq),n))+"]"


def render(path=DEFAULT):
    rows = [list(map(int,s.split())) for s in Path(path).read_text(encoding="ascii").splitlines()]
    if rows[0] != [9751454808820,447926603225296684,73611050745541,334636595,568882211]:
        raise ValueError("Wrong enclosure constants")
    if rows[1] != [76,28]:
        raise ValueError("Expected 76 vertices and 28 polygons")
    points = [tuple(row) for row in rows[2:78]]
    cells = []
    edges = Counter()
    for n,*idx in rows[78:106]:
        if not (len(idx)==n and 3<=n<=12 and all(0<=i<76 for i in idx)):
            raise ValueError("Invalid vertex list")
        xs,ys = zip(*(points[i] for i in idx))
        lo,hi = (min(xs),min(ys)),(max(xs),max(ys))
        cells.append(f"⟨{idx}, {lo}, {hi}⟩")
        for i,j in zip(idx[1:-1],idx[2:]):
            a = idx[0]
            edges.update([(a,i),(i,j),(j,a)])
    rim,opposite = [],[]
    for i,j in sorted(edges):
        if i<j:
            opposite.extend([(i,j)]*min(edges[i,j],edges[j,i]))
        rim.extend([(i,j)]*max(0,edges[i,j]-edges[j,i]))
    return '''import GridChecker

/-! # The integer witness in certificate/data/cover.txt

Generated literal lists. The kernel proof is in MeshProof.lean.
-/

namespace Tammes23.Mesh
open Grid

def table : List Pt := ''' + literals(list(map(str,points)),3) + '''

def point (i : ℕ) : Pt := table.getD i (0,0)

def polygons : List Cell := ''' + literals(cells,1) + '''

def boundary : List Edge := ''' + literals(list(map(str,rim)),6) + '''

def interior : List Edge := ''' + literals(list(map(str,opposite)),6) + '''

end Tammes23.Mesh
'''


def check():
    if render() != (HERE/"MeshData.lean").read_text(encoding="utf-8"):
        raise SystemExit("MeshData.lean does not agree with the input mesh.")
    print("Confirmed the Lean data against certificate/data/cover.txt.", flush=True)


if __name__ == "__main__":
    check()
