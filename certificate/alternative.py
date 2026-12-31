"""Alternative derivation of the angle polynomial (optional, SymPy 1.14).

Use a diagonal physical frame, intersect two pairs of circles in parallel,
then eliminate both signs. Interpolate an integer resultant from 2,001
univariate calculations. No FLINT, oblique-frame or determinant code is used.
"""
import os
os.environ["SYMPY_GROUND_TYPES"] = "python"

from sympy.external.gmpy import GROUND_TYPES
from sympy.polys.domains import QQ, ZZ
from sympy.polys.euclidtools import dup_resultant
from sympy.polys.fields import field
from sympy.polys.rings import ring
from field_check import check, variations

assert GROUND_TYPES == "python", "Run this program in a fresh interpreter"
K,t,c = field("t,c",QQ)
R,_,_ = ring("t,c",ZZ)
L,B = 1+2*c, 1-c*c


class V(tuple):
    """(x,y,z) represents (x, sqrt(B)y, sqrt(BL)z) in physical coordinates."""
    def __add__(p,q):
        return V(x+y for x,y in zip(p,q))

    def __sub__(p,q):
        return V(x-y for x,y in zip(p,q))

    def __mul__(p,k):
        return V(x*k for x in p)

    def __truediv__(p,k):
        return V(x/k for x in p)

    def __matmul__(p,q):
        x,y,z = p
        a,b,d = q
        return x*a+B*(y*b+L*z*d)

    def normal(p,q):
        """sqrt(L) times the physical cross product."""
        x,y,z = p
        a,b,d = q
        return V((B*L*(y*d-z*b),L*(z*a-x*d),x*b-y*a))


def circles(p,q):
    d = p@q
    return (p+q)*(c/(1+d)), p.normal(q)/(1+d), (1+d-2*c*c)/(L*(1-d))


def integral(p):
    assert p.clear_denoms()[0] == 1
    return R.from_dict({ij:int(z) for ij,z in p.items()})


def closures():
    x = {0:V((K.one,K.zero,K.zero)), 6:V((c,K.one,K.zero)),
         4:V((c,c/(1+c),1/(1+c)))}

    def reflect(i,j,k):
        p,q = x[i],x[j]
        return (p+q)*(2*c/(1+(p@q)))-x[k]

    def triangle(i,j):
        p,q = x[i],x[j]
        return ((p+q)*c+p.normal(q))/(1+c)

    x[7] = reflect(0,4,6)
    x[5] = reflect(0,7,4)
    x[12] = reflect(0,5,7)
    x[2] = reflect(6,12,0)
    x[1] = triangle(6,2)
    x[10] = reflect(2,1,6)
    x[3] = reflect(2,10,1)
    x[14] = reflect(1,4,6)
    x[18] = reflect(3,5,12)
    x[11] = triangle(4,14)
    x[15] = triangle(14,1)
    x[16] = reflect(7,11,4)
    # t here is the reciprocal of the parameter in the main text.
    a,b = x[18],x[3]
    x[8] = a*c+((b-a*c)*(L-t*t)-a.normal(b)*(2*t))/(L+t*t)
    x[19] = reflect(3,8,18)
    x[13] = triangle(19,8)
    x[9] = reflect(8,13,19)
    f = x[9]@x[16]-c
    x[20] = reflect(9,11,16)
    # x17 = U + s V1, x21 = W + r V2; enforce x17.x21 = c.
    U,V1,s2 = circles(x[10],x[13])
    W,V2,r2 = circles(x[15],x[20])
    terms = [U@W-c, V1@W, U@V2, V1@V2]
    assert all(z.denom == terms[0].denom for z in terms)
    a,b,d,e = [integral(z.numer) for z in terms]
    A,T,C,D = map(integral,(s2.numer,s2.denom,r2.numer,r2.denom))
    # a + b*s + d*r + e*s*r = 0. Clear denominators before taking norms.
    g = D*(T*a*a+A*b*b)-C*(T*d*d+A*e*e)
    h = 2*T*(D*a*b-C*d*e)
    F,H = integral(f.numer), T*g*g-A*h*h
    assert F.degrees() == (4,19) and H.degrees() == (52,253)
    return F,H


def matrix(p):
    """Descending in each variable, ready for Horner and dup_resultant."""
    u,v = p.degrees()
    return [[int(p.get((i,j),0)) for j in range(v,-1,-1)] for i in range(u,-1,-1)]


def specialize(M,x):
    out = []
    for row in M:
        a = 0
        for z in row:
            a = a*x+z
        out.append(a)
    assert out[0] != 0  # neither t-degree may drop at a sample
    return out


def resultant(f,h):
    m,d = f.degrees()
    n,e = h.degrees()
    bound = m*e+n*d
    assert bound == 2000
    F,H = matrix(f),matrix(h)
    vals = [int(dup_resultant(specialize(F,x),specialize(H,x),ZZ))
            for x in range(2,bound+3)]
    # Divided differences at consecutive integers: delta^k R(2)/k!.
    coeff,fac = [],1
    for k in range(bound+1):
        a,rem = divmod(vals[0],fac)
        assert rem == 0
        coeff.append(a)
        vals = [q-p for p,q in zip(vals,vals[1:])]
        fac *= k+1
    assert coeff[-1] != 0
    # Newton basis to monomials, in ascending order.
    v = [coeff.pop()]
    for j in reversed(range(len(coeff))):
        root = j+2
        v = [coeff[j]-root*v[0]]+[v[i-1]-root*v[i] for i in range(1,len(v))]+[v[-1]]
    return v


def run():
    p = check()
    print("Diagonal frame and two-circle norm...",flush=True)
    f,h = closures()
    print("Computing the degree-2000 resultant at 2001 distinct integers...",flush=True)
    v = resultant(f,h)
    q = [0]*(len(v)-len(p)+1)
    for i in reversed(range(len(q))):
        q[i],rem = divmod(v[i+len(p)-1],p[-1])
        assert rem == 0
        for j,z in enumerate(p):
            v[i+j] -= q[i]*z
    assert not any(v)
    assert len(q) == 1413 and variations(q,722,723,1000) == 0
    print("PASS: alternate resultant = P times a degree-1412 factor with no root in (0.722,0.723).")


if __name__ == "__main__":
    run()
