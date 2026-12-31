"""Propose integer multipliers for a one-sided inverse at the formal packing.

Rows act on the 43 edge derivatives, 22 radial equations and three
rotation equations. The proof only needs bounds on the residuals, not a
proof that a decimal matrix has been inverted exactly.
"""
from decimal import Decimal as R, localcontext, ROUND_HALF_EVEN
from realization_input import HERE, SIG, proposal, cross
from mesh_input import literals

D = 10**20
TARGET = 900699*10**18


def dual():
    code,contacts,_,seed,_ = proposal()
    edges = contacts[:43]
    def point(i):
        return [R((int(j>0)-int(j<0))*([0]+seed)[abs(j)])/SIG for j in code[i]]
    X = [point(i) for i in range(22)]
    A = []
    for i,j in edges:
        a = [R(0)]*66
        a[3*i:3*i+3] = X[j]
        a[3*j:3*j+3] = X[i]
        A.append(a)
    for i in range(22):
        a = [R(0)]*66
        a[3*i:3*i+3] = X[i]
        A.append(a)
    for k in range(3):
        A.append([cross(x,[int(j==t) for t in range(3)])[k] for x in X for j in range(3)])
    f,g = edges.index((2,10)),edges.index((8,19))
    kept = [k for k in range(68) if k not in (f,g)]
    B = [A[i]+[R(int(j==i)) for j in range(68)] for i in kept]
    for k in range(66):
        j = max(range(k,66),key=lambda i:abs(B[i][k]))
        B[k],B[j] = B[j],B[k]
        B[k] = [x/B[k][k] for x in B[k]]
        for i in range(66):
            if i!=k and B[i][k]:
                B[i] = [x-B[i][k]*y for x,y in zip(B[i],B[k])]
    T = [r[66:] for r in B]
    w = [R(int(j in (f,g)))-sum((A[f][i]+A[g][i])*T[i][j] for i in range(66))
         for j in range(68)]
    w = [v/sum(w[:43]) for v in w]
    def rounded(row,amount):
        a = [int((x*D).to_integral_value(rounding=ROUND_HALF_EVEN)) for x in row]
        a[42] += amount-sum(a[:43])
        return a
    rows = [rounded([R(TARGET)*x/D for x in w],TARGET)]
    rows += [rounded([sum(r[:43])*x-y for x,y in zip(w,r)],0) for r in T]
    assert max(abs(q) for a in rows for q in a) < 10**25
    for j in range(43):
        assert rows[0][j]>0 and sum(r[j]**2 for r in rows[1:])<rows[0][j]**2
    for k,a in enumerate(rows):
        for j in range(66):
            err = sum(q*r[j] for q,r in zip(a,A)) + int(k==j+1)*D
            assert abs(err)<10**6
    return rows,edges


def render():
    with localcontext() as ctx:
        ctx.prec = 85
        rows,edges = dual()
    names = ["dualRow"+str(i) for i in range(len(rows))]
    data = "\n\n".join("def "+name+" : List ℤ := "+literals(list(map(str,row)),6)
                       for name,row in zip(names,rows))
    inc = [str([j for j,e in enumerate(edges) if k in e]) for k in range(22)]
    return '''import ExampleData

/-! # Integer dual witnesses in the reflection frame

Entry 0 is the positive scalar bound, the remaining entries give 66
coordinate formulas. Columns: 43 contacts, 22 radii, 3 rotations.
Every entry is scaled by 10^20. The incidences just shorten the sums.
-/

namespace Tammes23.Example
set_option maxHeartbeats 2000000

abbrev Site := Fin 22
abbrev Axis := Fin 3
abbrev Col := Site × Axis
abbrev Edge := Fin 43

def edgeList : List (Site × Site) := '''+literals(list(map(str,edges)),6)+'''

def incidents : List (List Edge) := '''+literals(inc,3)+'''

'''+data+'''

def dualRows : List (List ℤ) := '''+literals(names,7)+'''

end Tammes23.Example
'''


def check():
    if render()!=(HERE/"DualData.lean").read_text(encoding="utf-8"):
        raise ValueError("DualData.lean differs from the proposed one-sided inverse")
    print("Reproduced the integer dual witnesses for the formal core.",flush=True)


if __name__=="__main__":
    check()
