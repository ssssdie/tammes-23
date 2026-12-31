"""A second certificate for the polynomial's root and Galois data.

Python standard library only.  The file P.txt is treated as a candidate;
the link to the packing is checked by verify.py or alternative.py.
"""
from math import gcd, isqrt
from pathlib import Path
from struct import Struct

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

DATA = Path(__file__).resolve().parent / "data"


def variations(poly, a, b, d):
    """Descartes signs on (a/d,b/d), ascending integer coefficients."""
    # At stage k lift the Horner step homogeneously, scaling the new
    # coefficient by d^k (1+z)^k. No evaluation at approximate roots.
    assert 0 < d and a < b and poly[-1]
    vec, power = [poly[-1]], [1]
    for z in reversed(poly[:-1]):
        power = [d*(x+y) for x,y in zip([0]+power,power+[0])]
        vec = [a*x+b*y+z*u
               for x,y,u in zip(vec+[0],[0]+vec,power)]
    assert vec[0] and vec[-1]
    signs = [t > 0 for t in vec if t]
    return sum(u != v for u,v in zip(signs,signs[1:]))


def strip(v):
    while v and not v[-1]:
        v.pop()
    return v


def gcd_degree(a, b, p):
    """Euclidean division over F_p. Inputs are not modified."""
    a = strip([x % p for x in a])
    b = strip([x % p for x in b])
    while b:
        inv = pow(b[-1],-1,p)
        while len(a) >= len(b):
            offset = len(a)-len(b)
            t = a[-1]*inv % p
            for j,x in enumerate(b):
                a[j+offset] = (a[j+offset]-t*x) % p
            strip(a)
        a,b = b,a
    return len(a)-1


def prime(p):
    return p >= 2 and all(p%i for i in range(2,isqrt(p)+1))


def degrees(P, p, wanted):
    """Compute Frobenius as a matrix, packing columns in 32-bit digits."""
    n = len(P)-1
    assert prime(p) and P[-1] % p != 0 and sum(wanted) == n
    assert gcd_degree(P, [j*P[j] for j in range(1,n+1)], p) == 0
    inv = pow(P[-1],-1,p)
    tail = [(-x*inv) % p for x in P[:-1]]  # X^n = sum tail[j]*X^j
    # No carries between base-2^32 digits: at most p additions with
    # products ≤ (p-1)^2 in make_column, at most n in apply.
    assert max(n,p)*(p-1)**2+p < 2**32
    fmt = Struct("<%dI"%n)
    def pack(v):
        return int.from_bytes(fmt.pack(*v),"little")
    def digits(u):
        return [k%p for k in fmt.unpack(u.to_bytes(4*n,"little"))]

    shift = 32*(n-1)
    mask = (1 << shift)-1
    relation = pack(tail)
    def make_column(u):
        # Multiply by X, p times, reducing the outgoing top digit mod p.
        for _ in range(p):
            top = (u >> shift) % p
            u = ((u & mask) << 32) + top*relation
        return pack(digits(u))

    columns = [1]
    for _ in range(1,n):
        columns.append(make_column(columns[-1]))
    x = [0,1]+[0]*(n-2)
    y = x
    orders = {k for d in wanted for k in range(1,d+1) if d%k == 0}
    for k in range(1,max(orders)+1):
        y = digits(sum(v*col for v,col in zip(y,columns)))
        if k in orders:
            # X^(p^k)-X contains every irreducible of degree dividing k
            # exactly once. Check all divisors, including the proper ones.
            deg = gcd_degree(P,[v-w for v,w in zip(y,x)],p)
            assert deg == sum(j for j in wanted if k%j == 0), (p,k,deg)
    print("  Frobenius at %d:"%p, wanted, flush=True)


def check():
    P = list(map(int,(DATA/"P.txt").read_text(encoding="ascii").split()))
    assert len(P)==589 and gcd(*P)==1 and P[-1]>0 and P[0]==590490
    assert variations(P,650,724,1000)==4
    assert all(variations(P,j,j+1,1000)==1 for j in (660,682,690,722))
    sets = set(range(589))
    for p,ds in [(47,[4,7,577]), (397,[2,95,491]), (29,[1,1,1,2,4,579])]:
        degrees(P,p,ds)
        sums = {0}
        for j in ds:
            sums |= {x+j for x in sums}
        sets &= sums
        if p==397:
            assert sets == {0,588}
    assert prime(577)
    assert (P[-1]*sum(P)) % 29 == 18 and pow(18,14,29)==28
    assert sum(x*(-1)**j for j,x in enumerate(P))
    print("PASS: root counts by Descartes bounds and modular data for the field calculation.")
    return P


if __name__ == "__main__":
    check()
