"""Check the angular decimals in the shorter geometric proof, without FLINT."""
from fractions import Fraction as Q
from itertools import combinations
from math import factorial

from rational import I, DATA, D, check, dot, polar


def arctan_reciprocal(q, n):
    return sum(Q((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(n))


def cosine(x, n):
    return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(n))


def main():
    # Machin's formula and consecutive alternating sums.
    a = arctan_reciprocal
    pi0, pi1 = 16*a(5,24)-4*a(239,25), 16*a(5,25)-4*a(239,24)
    assert Q("3.1415926535897932384626433832795028") < pi0 < pi1 < Q("3.1415926535897932384626433832795029")

    def angle(product, low, high):
        x, y = Q(low)*pi1/180, Q(high)*pi0/180
        assert 0 < x < y < 1
        assert cosine(x,14) > Q(product.hi, D)
        assert cosine(y,15) < Q(product.lo, D)

    centers, rad = check(DATA/"seed.csv")
    z = [I.box(x, rad) for x in centers]
    c, X = z[-1], [z[3*i:3*i+3] for i in range(22)]
    pole, corners = polar(c, X)
    angle(c, "43.7099642052625509948", "43.7099642052625509949")
    h = dot(X[5], pole)
    angle(h, "43.711613134824", "43.711613134826")
    assert (c/h).above(Q("1.00002751")) and (c/h).below(Q("1.00002752"))
    for i, j in combinations(sorted(corners), 2):
        g = dot(corners[i], corners[j])
        if (i, j) == ((5,9), (5,16)):
            angle(g, "0.01572820297", "0.01572820298")
        else:
            angle(g, "0.004", "0.014")
    print("PASS: angular decimals for the packing, clearance and chamber diameter.")


if __name__ == "__main__":
    main()