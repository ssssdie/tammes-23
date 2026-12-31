"""The marked graph, the two-variable parametrization, and its eliminants.

The same construction works over Q(c,t), real balls and prime fields.
Coordinates are relative to the ordered, positively oriented basis (0,6,4).
Only python-flint is required.  This module does no floating-point fitting.
"""
from itertools import combinations
from flint import fmpz_mpoly_ctx, fmpz_poly


FACES = (
    (0, 6, 4), (0, 12, 2, 6), (0, 5, 12), (0, 7, 5), (0, 4, 7),
    (4, 6, 1, 14), (4, 11, 16, 7), (4, 14, 11), (5, 7, 16, 9, 8, 18),
    (5, 18, 3, 12), (6, 2, 1), (12, 3, 2), (1, 2, 10), (1, 15, 14),
    (1, 10, 17, 21, 15), (2, 3, 10), (10, 3, 19, 13, 17),
    (14, 15, 21, 20, 11), (3, 18, 8, 19), (19, 8, 13), (11, 20, 9, 16),
    (8, 9, 13), (9, 20, 21, 17, 13),
)


def edges(cycle):
    return zip(cycle, cycle[1:] + cycle[:1])


def edge(a, b):
    return (min(a, b), max(a, b))


E = sorted({edge(i, j) for face in FACES for i, j in edges(face)})
FAN = set()
for hub, rim in [(0, (6, 4, 7, 5, 12)), (2, (6, 1, 10, 3, 12))]:
    FAN.update(edge(hub, i) for i in rim)
    FAN.update(edge(i, j) for i, j in zip(rim, rim[1:]))


def check_graph():
    """Verify the rotation system, 3-connectivity, and trivial automorphisms."""
    vertices = set(range(22))
    adj = {i: set() for i in vertices}
    for i, j in E:
        adj[i].add(j)
        adj[j].add(i)
    assert len(E) == 43 and len(FAN) == 18 and FAN <= set(E)
    assert min(map(len, adj.values())) == 3 and 22 - len(E) + len(FACES) == 2
    arcs = [(i, j) for face in FACES for i, j in edges(face)]
    assert sorted(arcs) == sorted((i, j) for i in adj for j in adj[i])
    for i in adj:  # the link of each vertex must be a single cycle
        link = {}
        for face in FACES:
            if i in face:
                j = face.index(i)
                link[face[j - 1]] = face[(j + 1) % len(face)]
        v = min(adj[i])
        seen = set()
        while v not in seen:
            seen.add(v)
            v = link[v]
        assert seen == adj[i] and v == min(adj[i])
    for pair in combinations(vertices, 2):
        remaining = vertices - set(pair)
        todo = [remaining.pop()]
        while todo:
            new = adj[todo.pop()] & remaining
            remaining -= new
            todo.extend(new)
        assert not remaining
    colors = {i: len(adj[i]) for i in adj}
    for _ in range(2):
        colors = {i: (colors[i], tuple(sorted(colors[j] for j in adj[i])))
                  for i in adj}
    assert len(set(colors.values())) == 22
    for tri in [(0, 6, 4), (2, 1, 6), (4, 14, 11), (1, 15, 14), (8, 13, 19)]:
        assert any(tri[j:] + tri[:j] in FACES for j in range(3))


# A small field of fractions of Z[c,t].  Keeping fractions reduced makes
# "numerator" in the paper unambiguous, up to sign.
RING = fmpz_mpoly_ctx.get(["c", "t"])
ONE = RING.constant(1)


class Rat:
    __slots__ = ("n", "d")

    def __init__(self, n, d=ONE):
        if isinstance(n, int):
            n = RING.constant(n)
        if isinstance(d, int):
            d = RING.constant(d)
        if not d:
            raise ZeroDivisionError
        if d != ONE:
            g = n.gcd(d)
            n, d = n // g, d // g
            if d.leading_coefficient() < 0:
                n, d = -n, -d
        self.n, self.d = n, d

    def __add__(self, other):
        if isinstance(other, int):
            return Rat(self.n + other * self.d, self.d)
        if not isinstance(other, Rat):
            return NotImplemented
        if self.d == other.d:
            return Rat(self.n + other.n, self.d)
        return Rat(self.n * other.d + other.n * self.d, self.d * other.d)

    __radd__ = __add__

    def __neg__(self):
        return Rat(-self.n, self.d)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, int):
            return Rat(self.n * other, self.d)
        if not isinstance(other, Rat):
            return NotImplemented
        return Rat(self.n * other.n, self.d * other.d)

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, int):
            return Rat(self.n, other * self.d)
        return Rat(self.n * other.d, self.d * other.n)

    def __rtruediv__(self, other):
        return Rat(self.d * other, self.n)

    def __pow__(self, k):
        return Rat(self.n**k, self.d**k)


class Vec(tuple):
    def __add__(a, b):
        return Vec(x + y for x, y in zip(a, b))

    def __sub__(a, b):
        return Vec(x - y for x, y in zip(a, b))

    def __mul__(a, scalar):
        return Vec(x * scalar for x in a)

    def __truediv__(a, scalar):
        return Vec(x / scalar for x in a)

    def cross(a, b):
        """Ordinary cross product of the coordinate triples."""
        return Vec(a[i]*b[j] - a[j]*b[i] for i, j in ((1, 2), (2, 0), (0, 1)))

    def dot(a, b):
        return sum(x * y for x, y in zip(a, b))


class Model:
    def __init__(self, c, t):
        self.c, self.t, self.L = c, t, 1 + 2*c
        zero = c*0
        unit = zero + 1
        x = self.x = [None]*22
        x[0] = Vec((unit, zero, zero))
        x[6] = Vec((zero, unit, zero))
        x[4] = Vec((zero, zero, unit))

        def triangle(i, j, sign):
            a, b = x[i], x[j]
            return ((a+b)*c + self.K(a, b)*sign)/(1+c)

        def other(i, j, k):
            a, b = x[i], x[j]
            return (a+b)*(2*c/(1+self.dot(a, b))) - x[k]

        x[7] = other(0, 4, 6)
        x[5] = other(0, 7, 4)
        x[12] = other(0, 5, 7)
        x[2] = other(6, 12, 0)
        x[1] = triangle(2, 6, -1)
        x[10] = other(2, 1, 6)
        x[3] = other(2, 10, 1)
        x[14] = other(1, 4, 6)
        x[18] = other(3, 5, 12)
        x[11] = triangle(4, 14, +1)
        x[15] = triangle(1, 14, -1)
        x[16] = other(7, 11, 4)
        a, b = x[18], x[3]
        d = self.L*t*t
        x[8] = a*c + ((b-a*c)*(d-1) - self.K(a, b)*(2*t))/(1+d)
        x[19] = other(3, 8, 18)
        x[13] = triangle(8, 19, -1)
        x[9] = other(8, 13, 19)
        self.f = self.dot(x[9], x[16]) - c
        x[20] = other(9, 11, 16)  # valid as a unit vector once f = 0
        self.closure()

    def dot(self, a, b):
        return (1-self.c)*a.dot(b) + self.c*sum(a)*sum(b)

    def K(self, a, b):
        """sqrt(1+2c) times the physical cross product, in the same basis."""
        v = a.cross(b)
        return Vec(self.L*z - self.c*sum(v) for z in v)

    def closure(self):
        x, c, dot = self.x, self.c, self.dot
        a, b = x[10], x[13]
        d = dot(a, b)
        U = self.U = (a+b)*c/(1+d)
        V = self.V = self.K(a, b)/(1+d)
        z = self.z = (1+d-2*c*c)/(self.L*(1-d))
        # x[17] = U + s*V, s^2 = z.  The determinant for x[21] is p + q*s.
        i, j = x[15], x[20]
        h = 1-c*c
        u = dot(i, j) - c*c
        v0, v1 = dot(i, U)-c*c, dot(i, V)
        w0, w1 = dot(j, U)-c*c, dot(j, V)
        self.p = (h**3 + 2*u*(v0*w0 + z*v1*w1)
                  - h*(u**2 + v0**2 + w0**2 + z*(v1**2 + w1**2)))
        self.q = 2*u*(v0*w1 + v1*w0) - 2*h*(v0*v1 + w0*w1)
        self.h = self.p**2 - z*self.q**2

    def complete(self):
        x = self.x
        x[17] = self.U - self.V*(self.p/self.q)
        a, b, d = x[15], x[17], x[20]
        den = self.dot(a, self.K(b, d))
        x[21] = (self.K(b, d) + self.K(d, a) + self.K(a, b))*(self.c/den)
        return den

    def cartesian(self):
        """Positive orientation, x0 = (1,0,0), x6 in the upper xy half-plane."""
        c = self.c
        r = (1-c*c).sqrt()
        return [Vec((a+c*(b+d), r*b + c*(1-c)*d/r,
                     (1-c)*self.L.sqrt()*d/r)) for a, b, d in self.x]


def univariate(A):
    assert A.degrees()[1] == 0
    return fmpz_poly([A[i, 0] for i in range(A.degrees()[0]+1)])


def eliminate():
    """Return the two primitive closure polynomials and the degree-588 factor."""
    C, T = RING.gens()
    m = Model(Rat(C), Rat(T))
    x = m.x
    assert not (m.dot(x[3], x[12])-m.c).n  # redundant double-fan contact
    gap = m.dot(x[6], x[14]) - m.c
    assert gap.n == (C-1)*(C**2-2*C-1)*(7*C**3+C**2-3*C-1)
    assert gap.d == (C+1)*(9*C**4-4*C**3-4*C**2+2*C+1)
    F, rem = divmod(m.f.n, 4*C*(C-1)*(2*C+1))
    assert not rem and F.degrees() == (16, 4)
    H, rem = divmod(m.h.n, 256*C**4*(C-1)**6*(2*C+1)**4)
    assert not rem and H.degrees() == (156, 32)
    R = univariate(F.resultant(H, 1))
    assert R.degree() == 1136
    z = fmpz_poly([0, 1])
    D = 9*z**4-4*z**3-4*z**2+2*z+1
    B = 8*z**4-3*z**3-z**2+3*z+1
    A = 25*z**5-7*z**4-18*z**3+2*z**2+5*z+1
    extra = (16*z**35*(3*z+1)*(z-1)**20*(2*z+1)**34*(z+1)**122
             * D**40 * B**24 * A**16)
    P, rem = divmod(R, extra)
    assert not rem and P.degree() == 588 and P.content() == 1
    assert P.leading_coefficient() > 0
    return F, H, P, (A, B, D)
