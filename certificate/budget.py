"""Certify the ordered change of all contact slacks in the 3D tradeoff.

The proposed order is only a short witness. Solve each change equation
by interval arithmetic and verify the full arcs between the endpoints.
All scores below are dimensionless (B = cosine allowance / ((1-c)t)).
"""
import csv
from flint import arb, fmpq
from geometry import E, FAN, edge


# Simultaneous release of the two indicated spokes counts as one change.
ORDER = [
    [(8, 19)], [(0, 4), (2, 10)], [(13, 19)], [(3, 19)], [(14, 15)], [(1, 15)],
    [(0, 12)], [(2, 12)], [(4, 11)], [(15, 21)], [(0, 5)], [(5, 12)], [(3, 12)],
    [(0, 7)], [(1, 2)], [(2, 6)], [(2, 3)], [(0, 6)], [(8, 13)], [(4, 6)],
    [(17, 21)], [(20, 21)], [(1, 6)], [(9, 20)], [(11, 20)], [(4, 14)],
    [(4, 7)], [(8, 9)], [(9, 13)], [(11, 16)], [(7, 16)], [(8, 18)], [(5, 18)],
    [(5, 7)], [(13, 17)], [(11, 14)], [(9, 16)], [(10, 17)], [(3, 10)],
    [(3, 18)], [(1, 14)], [(1, 10)],
]


def direction(c):
    """Exact classes, from the two fans in the proof of Proposition 2.2."""
    z = dict.fromkeys(E, arb(0))
    rim = -(1+c)/(2*c)
    end = -(3*c+1)*(c+1)/(2*(c*c-2*c-1))
    for v, seq, sign in [(2, [6, 1, 10, 3, 12], 1), (0, [6, 4, 7, 5, 12], -1)]:
        for i, j in zip(seq, seq[1:]):
            z[edge(i, j)] = sign*rim
        for j in seq[1:-1]:
            z[edge(v, j)] = arb(sign)
        for j in (6, 12):
            z[edge(v, j)] = sign*end
    assert {e for e in E if not z[e].contains(0)} == FAN
    return z


def check(c, omega, basis, entropy, export=None):
    assert len(ORDER) == 42 and sorted(e for row in ORDER for e in row) == E
    I, _, W = basis
    w, z = dict(zip(E, omega)), direction(c)
    for j in range(len(I)):
        assert sum(z[e]*W[i, j] for i, e in enumerate(E)).contains(0)
    assert (w[2, 10]-w[8, 19]).contains(0)
    L, H = fmpq(3, 10000), fmpq(7, 10000)
    full = arb(L).union(arb(H))

    def weight(e, s):
        return w[e]+s*z[e]

    assert all(weight(e, full) > 0 for e in E)
    s0 = (w[0, 4]-w[2, 10])/2
    assert s0 > L and s0 < H
    assert z[2, 10] == 1 and z[0, 4] == -1
    first = w[8, 19]
    opened, records = set(), []
    for num, group in enumerate(ORDER):
        e = group[0]
        J = sorted(opened & FAN)
        T = sum((z[i] for i in J), arb(0))
        if not J:
            s = s0
        else:
            def score(r):
                u = weight(e, r)
                return sum(z[i]*(u/weight(i, r)).log() for i in J)

            lo, hi = L, H
            assert score(lo) > 0 > score(hi)
            for _ in range(120):
                m = (lo+hi)/2
                value = score(m)
                if value > 0:
                    lo = m
                else:
                    assert value < 0
                    hi = m
            s = arb(lo).union(arb(hi))
            assert score(s).contains(0)
        u = weight(e, s)
        assert all((u-weight(i, s)).contains(0) for i in group)
        y = {i: (u/weight(i, s)).log() if i in opened else arb(0) for i in E}
        assert all(y[i] > 0 for i in opened)
        assert all(weight(i, s) > u for i in set(E)-opened-set(group))
        assert sum(z[i]*y[i] for i in E).contains(0)
        b = sum(w[i]*y[i] for i in E)
        cost = 2*sum((b-y[i]).exp() for i in E)
        # Right derivative equals K - 2 e^b / u, by stationarity.
        slope = cost - 2*b.exp()/u
        if num:
            prev_s, prev_u, prev_b, prev_cost = records[-1][1:5]
            assert u > prev_u and b > prev_b and cost < prev_cost
            # Between consecutive endpoints the scalar root is monotone
            # or constant: the score decreases in s and is affine in log(u).
            # Check the derivative bounds on its entire enclosing rectangle.
            box = prev_s.union(s)
            if J:
                D = sum(z[i]**2/weight(i, box) for i in J)
                assert D > 0
                deriv = T/D
            else:
                deriv = arb(0)
            speeds = {i: 1-z[i]*deriv/weight(i, box) for i in E}
            assert all(a > fmpq(1, 4) for a in speeds.values()), (num, speeds)
            rate = sum(w[i]*speeds[i] for i in opened)
            assert rate > fmpq(1, 10000) and rate < 1
        else:
            assert (u-first).contains(0)
            assert b.is_zero() and cost == 86
        if num == len(ORDER)-1:
            assert slope.contains(0)
            assert abs(b-arb("0.675053711891893")) < arb("1e-14")
            assert abs(cost-arb("58.5532537270468451")) < arb("1e-16")
            assert all((weight(i,s)-entropy[j]).contains(0) for j,i in enumerate(E))
        else:
            assert slope < 0
        if num == 1:
            assert abs(b-arb("0.00029646511091308437")) < arb("1e-20")
            assert abs(cost-arb("84.922930999765066")) < arb("1e-15")
        if not num:
            assert abs(slope+arb("5317.6838429071265")) < arb("1e-13")
        assert all(a.rad() < arb('1e-28') for a in (u, s, b, cost, slope))
        opened.update(group)
        records.append((group,s,u,b,cost,slope,len(E)-len(opened)))
    assert opened == set(E)
    print("PASS: 42 slack changes in order; 41 positive breakpoints; all arc speeds > 1/4.")
    for k in (0, 1, 21, 40, 41):
        group,s,u,b,cost,slope,n = records[k]
        print("  release", group, "B", b.str(20), "ordered", cost.str(20), "derivative", slope.str(18))
    if export:
        with (export/"tradeoff.csv").open("w", encoding="ascii", newline="") as f:
            out = csv.writer(f)
            out.writerow(["step","opened","stress_shift","u","B","ordered_coefficient",
                          "right_derivative","tight_after"])
            for k,(group,s,u,b,cost,slope,n) in enumerate(records):
                out.writerow([k, " ".join("%d-%d"%i for i in group),
                              *(x.str(22,radius=False) for x in (s,u,b,cost)),
                              slope.str(22,radius=False) if n else "0", n])
    return records
