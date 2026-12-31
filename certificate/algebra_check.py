"""Exact factor, real-root and Galois certificates for the 23-point code."""
from itertools import combinations
from pathlib import Path
from flint import arb, arb_poly, fmpq, fmpz_poly, nmod_poly
from geometry import Model, E, eliminate, univariate

DATA = Path(__file__).resolve().parent / "data"


def sign_changes(P, left, right):
    """Descartes' bound in (a/b,c/d), by homogeneous substitution."""
    a, b = left
    c, d = right
    A, B = fmpz_poly([a, c]), fmpz_poly([b, d])

    def homogeneous(coef):
        if len(coef) == 1:
            return fmpz_poly(coef)
        k = len(coef)//2
        return (homogeneous(coef[:k])*B**(len(coef)-k)
                + homogeneous(coef[k:])*A**k)

    Q = homogeneous(P.coeffs())
    assert Q[0] and Q[P.degree()]  # neither endpoint is a root
    signs = [a > 0 for a in Q.coeffs() if a]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def prime_divisors(n):
    for k in range(2, n+1):
        if n % k == 0:
            yield k
            while n % k == 0:
                n //= k
        if n == 1:
            break


def finite_field(P, p, degrees):
    """Verify the factor degrees using only gcd and modular powering."""
    assert list(prime_divisors(p)) == [p]
    g = nmod_poly([int(z) % p for z in P.coeffs()], p)
    X = nmod_poly([0, 1], p)
    assert g.degree() == sum(degrees) == 588
    assert g.gcd(g.derivative()).degree() == 0
    # At 29 there are three distinct linear factors.  The gcd at each
    # step collects *all* remaining factors of that degree.
    for d in sorted(set(degrees)):
        h = g.gcd(X.pow_mod(p**d, g)-X)
        assert h.degree() == d*degrees.count(d)
        for q in prime_divisors(d):
            assert h.gcd(X.pow_mod(p**(d//q), h)-X).degree() == 0
        g, rem = divmod(g, h)
        assert not rem
    assert g.degree() == 0
    print(f"  mod {p}: {degrees}")


def check_galois(P):
    options = set(range(589))
    for p, degrees in [(47, [4, 7, 577]), (397, [2, 95, 491])]:
        finite_field(P, p, degrees)
        subsums = {0}
        for d in degrees:
            subsums |= {j+d for j in subsums}
        options &= subsums
    assert options == {0, 588} and list(prime_divisors(577)) == [577]
    assert P(-1) != 0 and P(0) == 590490
    # A 577-cycle and a transposition: see the group argument in the paper.
    finite_field(P, 29, [1, 1, 1, 2, 4, 579])
    a = int(P.leading_coefficient())
    assert (a*int(P(1))) % 29 == 18 and pow(18, 14, 29) == 28
    print("  P is irreducible; even Frobenius at 29, nonsquare norm class.")


def box(s, width):
    """Closed interval with the printed decimal midpoint and radius 10^-width."""
    sign = -1 if s.startswith("-") else 1
    left, right = s.lstrip("-").split(".")
    mid = fmpq(sign*int(left+right), 10**len(right))
    rad = fmpq(1, 10**width)
    return mid-rad, mid+rad, arb(mid, rad)


def evaluate_in_c(A, c):
    """Evaluate a bivariate integer polynomial as a polynomial in t."""
    m, n = A.degrees()
    return arb_poly([arb_poly([A[i, j] for i in range(m+1)])(c)
                     for j in range(n+1)])


def opposite(p, a, b):
    assert p(arb(a))*p(arb(b)) < 0


def isolate(F, H, P, extra):
    interval = ((13, 20), (181, 250))
    for Q in extra:
        assert sign_changes(Q, (13, 20), (1, 1)) == 0 and Q(1) > 0
    assert sign_changes(P, *interval) == 4
    disc = arb_poly(univariate(F.discriminant(1)).coeffs())
    rows = (DATA / "boxes.txt").read_text(encoding="utf-8").splitlines()
    assert len(rows) == 4
    lower = fmpq(*interval[0])
    result = []
    for row in rows:
        cs, plus, minus = row.split()
        a, b, c = box(cs, 130)
        assert lower < a < b < fmpq(*interval[1])
        lower = b
        # Exact rational endpoint signs for P.  Its four roots are simple.
        assert P(a)*P(b) < 0
        f = evaluate_in_c(F, c)
        assert not f[4].contains(0) and disc(c) < 0
        l, r, t = box(plus, 100)
        u, v, neg = box(minus, 100)
        assert v < 0 < l
        opposite(f, l, r)
        opposite(f, u, v)
        assert not evaluate_in_c(H, c)(neg).contains(0)
        # A simple zero of the resultant and lc_t(F) != 0 force exactly
        # one common root; it is real, and cannot be the negative root.
        m = Model(c, t)
        assert m.z > 0 and not m.q.contains(0)
        det = m.complete()
        assert det.is_finite() and not det.contains(0)
        X = m.cartesian()
        assert all(z.is_finite() for x in X for z in x)
        # The equalities follow from the identities, not these sanity tests.
        assert all((a.dot(a)-1).contains(0) for a in X)
        assert all((X[i].dot(X[j])-c).contains(0) for i, j in E)
        witness = X[10].dot(X[19])
        print("  c =", c.str(18), "t =", t.str(16), "dot(10,19) =", witness.str(16))
        if len(result) < 3:
            assert witness > fmpq(9, 10) > c
        else:
            assert all(X[i].dot(X[j]) < c-fmpq(518, 10**6)
                       for i, j in combinations(range(22), 2) if (i, j) not in E)
        result.append((c, X))
    # Every off-diagonal entry differs from one of its real conjugates.
    c, X = result[-1]
    for i, j in combinations(range(22), 2):
        assert any(not X[i].dot(X[j]).overlaps(Y[i].dot(Y[j]))
                   for _, Y in result[:-1])
    print("  231/231 off-diagonal Gram entries distinguished from a conjugate.")
    return c, X


def run(*, with_polynomials=False):
    print("Exact elimination and arithmetic")
    F, H, P, extra = eliminate()
    given = fmpz_poly([int(s) for s in (DATA / "P.txt").read_text().split()])
    assert P == given
    print("  bidegrees", F.degrees(), H.degrees(), "; degree", P.degree())
    check_galois(P)
    print("Real branches")
    c, X = isolate(F, H, P, extra)
    s = ((1-c)/2).sqrt()
    print("  feasible cosine:", c.str(65))
    print("  angle in degrees:", (180*c.acos()/arb.pi()).str(26))
    print("  outer radius:", (s/(1-s)).str(26))
    if with_polynomials:
        return c, X, (F, H, P)
    return c, X
