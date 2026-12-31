"""Propose affine coordinates for one 45-contact realization in Lean.

Only the standard library is needed. The input decimals, proposed row choices
and preconditioner have no trusted role: the kernel checks the integer data
and a fixed-point theorem gives a statement about 23 real unit vectors.
"""
import csv
from decimal import Decimal as R, localcontext, ROUND_HALF_EVEN
from pathlib import Path
from mesh_input import literals

HERE = Path(__file__).resolve().parent
TABLES = HERE.parent/"tables"
SIG = 10**50
SLOPE = 10**11
N = 55


def read(name):
    with (TABLES/(name+".csv")).open(encoding="ascii",newline="") as f:
        return list(csv.reader(f))[1:]


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def cross(x,y):
    return [x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3] for i in range(3)]


def unit(x):
    d = dot(x,x).sqrt()
    return [a/d for a in x]


def proposal():
    data = read("points")
    p = [list(map(R,r[1:])) for r in data[:22]]
    p.append(next(list(map(R,r[2:])) for r in read("corners") if r[:2]==["5","16"]))
    # Put x6 on the x axis, x12 in the xy plane, so conjugate fan points
    # use identical x,y coordinates and opposite z coordinates.
    u = unit(p[6])
    w = unit(cross(u,p[12]))
    v = unit(cross(w,u))
    p = [[dot(a,b) for b in (u,v,w)] for a in p]
    mirrors = {2:0,1:4,10:7,3:5}
    codes = [None]*23
    seed = [R(0)]
    for i,x in enumerate(p):
        if i in mirrors:
            continue
        t = []
        for k,a in enumerate(x):
            if (i==6 and k>=1) or (i==12 and k==2):
                t.append(0)
            else:
                t.append(len(seed))
                seed.append(a)
        codes[i] = tuple(t)
    for i,j in mirrors.items():
        a,b,d = codes[j]
        codes[i] = a,b,-d
    seed.append(dot(p[0],p[6]))
    assert len(seed)==N+1
    edges = [(int(i),int(j)) for i,j,_ in read("stress")]+[(5,22),(16,22)]
    redundant = {tuple(sorted((2,i))) for i in (6,1,10,3,12)}
    redundant.update([(1,6),(1,10),(3,10),(3,12)])
    assert len(redundant)==9 and redundant<=set(edges)
    rows = [(i,i) for i in range(23) if i not in mirrors]+[e for e in edges if e not in redundant]
    assert len(rows)==N
    def sign(x):
        return int(x>0)-int(x<0)
    M = []
    for k,(i,j) in enumerate(rows):
        r = [R(0)]*(N+1)
        for a,b in zip(codes[i],codes[j]):
            s = sign(a)*sign(b)
            r[abs(a)] += s*seed[abs(b)]
            r[abs(b)] += s*seed[abs(a)]
        r[N] = R(-int(i!=j))
        M.append(r[1:]+[R(int(h==k)) for h in range(N)])
    for k in range(N):
        j = max(range(k,N),key=lambda i:abs(M[i][k]))
        M[k],M[j] = M[j],M[k]
        M[k] = [a/M[k][k] for a in M[k]]
        for i in range(N):
            if i!=k and M[i][k]:
                M[i] = [a-M[i][k]*b for a,b in zip(M[i],M[k])]
    def rnd(x):
        return int(x.to_integral_value(rounding=ROUND_HALF_EVEN))
    centers = [rnd(x*SIG) for x in seed[1:]]
    linear = [[rnd(x*SLOPE) for x in r[N:]] for r in M]
    return codes,edges,rows,centers,linear


def render():
    with localcontext() as ctx:
        ctx.prec = 85
        codes,edges,rows,centers,linear = proposal()
    aff = ["("+str(b)+", "+literals(list(map(str,r)),8)+")" for b,r in zip(centers,linear)]
    names = ["datum"+str(i) for i in range(N)]
    separate = "\n\n".join("def "+name+" : ℤ × List ℤ := "+row for name,row in zip(names,aff))
    return '''import Chart

/-! # An untrusted integer proposal for a 45-contact packing

One unknown is the cosine. The other 54 are Cartesian coordinates before
the affine change of variables. The first direction of the frame is x6;
the plane of x6 and x12 is the plane of reflection of the two fans.
-/

namespace Tammes23.Example

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

abbrev Idx := Fin 55
abbrev Label := Fin 23
abbrev Code := ℤ × ℤ × ℤ
abbrev Pair := ℕ × ℕ

def codes : List Code := '''+literals(list(map(str,codes)),4)+'''

def contacts : List Pair := '''+literals(list(map(str,edges)),6)+'''

def independentRows : List Pair := '''+literals(list(map(str,rows)),6)+'''

'''+separate+'''

def proposals : List (ℤ × List ℤ) := '''+literals(names,7)+'''

end Tammes23.Example
'''


def check():
    if render()!=(HERE/"ExampleData.lean").read_text(encoding="utf-8"):
        raise ValueError("ExampleData.lean does not match the proposed preconditioner")
    print("Reproduced the 55-variable proposal for the exact Lean realization.",flush=True)


if __name__=="__main__":
    check()
