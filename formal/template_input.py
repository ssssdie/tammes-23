"""Read the 92 raw target lists and propose exact rational orthogonal frames.

The Lean proof checks these frames against the core of ExampleData. There
is no need to formalize the extraction of a quaternion or the precise
rounding of the unrounded targets. Only the resulting error matters.
"""
from decimal import Decimal as R, localcontext
from mesh_input import DEFAULT, literals
from realization_input import HERE, SIG, proposal, read, cross, dot, unit

M = 2**28
EAST = 669273191


def rational_rotation(columns):
    # Quaternion with scalar part proportional to 1 + trace.
    m = list(zip(*columns))
    q = [1+sum(m[i][i] for i in range(3))]
    q.extend(m[(i+2)%3][(i+1)%3]-m[(i+1)%3][(i+2)%3] for i in range(3))
    w,x,y,z = [round(a*10**16) for a in unit(q)]
    den = w*w+x*x+y*y+z*z
    a = w*w-x*x-y*y-z*z
    T = [(a+2*x*x,2*(x*y+w*z),2*(x*z-w*y)),
         (2*(x*y-w*z),a+2*y*y,2*(y*z+w*x)),
         (2*(x*z+w*y),2*(y*z-w*x),a+2*z*z)]
    assert all(dot(v,b)==int(i==j)*den**2 for i,v in enumerate(T) for j,b in enumerate(T))
    return den,T


def generate():
    codes,edges,_,seed,_ = proposal()
    p = [list(map(R,line[1:])) for line in read("points")[:22]]
    corners = {tuple(map(int,line[:2])):list(map(R,line[2:])) for line in read("corners")}
    u = unit(p[6])
    w = unit(cross(u,p[12]))
    v = unit(cross(w,u))
    roll = [(i,j,p[j]) for a,b in edges[:43] for i,j in ((a,b),(b,a))]
    roll += [(i,-1,corners[pair]) for pair in sorted(corners) for i in pair]
    rows = [list(map(int,s.split())) for s in DEFAULT.read_text(encoding="ascii").splitlines()[106:]]
    assert len(rows)==len(roll)==92
    for (i,j,x), (n,*values) in zip(roll,rows):
        assert 2*n==len(values) and n==20+int(j<0)
        ez = unit(p[i])
        ex = unit([a-b*dot(ez,x) for a,b in zip(x,ez)])
        ey = cross(ez,ex)
        cols = [[dot(f,g) for g in (u,v,w)] for f in (ex,ey,ez)]
        den,T = rational_rotation(cols)
        q = iter(zip(values[::2],values[1::2]))
        pts = [None if k==i else (EAST,0) if k==j else next(q) for k in range(22)]
        assert next(q,None) is None
        for k,b in enumerate(pts):
            if b is None:
                h,z = 1,(0,0,1)
            else:
                r,s = b
                h = M*M+r*r+s*s
                z = (2*M*r,2*M*s,r*r+s*s-M*M)
            for a,l in zip(zip(*T),codes[k]):
                center = (int(l>0)-int(l<0))*([0]+seed)[abs(l)]
                assert abs(dot(a,z)*SIG-center*den*h) <= 6*10**41*den*h
        yield i,den,T,pts


def render():
    with localcontext() as ctx:
        ctx.prec = 85
        rows = list(generate())
    names,parts = [],[]
    for k,(i,den,T,pts) in enumerate(rows):
        name = "chart"+str(k)
        targets = literals(["none" if z is None else "some "+str(z) for z in pts],3)
        parts.append("def "+name+" : ChartData := ⟨"+str(i)+", "+str(den)+",\n    ("+
                     ",\n     ".join(map(str,T))+"),\n  "+targets+"⟩")
        names.append(name)
    return '''import Targets
import Marks
import Component

/-! # Rational target frames

One row per template in the tree input, in the same order. A north
anchor is encoded by none. When both anchors are used the second has
the inserted chart coordinate (669273191,0). Each row is in core label
order. Each frame is given by a common denominator and three columns.
-/

namespace Tammes23.Example
open Grid

abbrev Z3 := ℤ × ℤ × ℤ
abbrev Mark := Option Pt
structure ChartData where
  north : Site
  scale : ℤ
  cols : Z3 × Z3 × Z3
  targets : List Mark

'''+('\n\n'.join(parts))+'''

def targetFrames : List ChartData := '''+literals(names,6)+'''

end Tammes23.Example
'''


def check():
    if render()!=(HERE/"TemplateData.lean").read_text(encoding="utf-8"):
        raise ValueError("TemplateData.lean does not agree with the 92 template rows")
    print("Reproduced the exact target frames from all 92 lists in cover.txt.",flush=True)


if __name__=="__main__":
    check()
