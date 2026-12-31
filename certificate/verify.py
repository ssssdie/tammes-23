"""Certify the 23-point construction and the inputs to the global search."""
import argparse
import csv
from itertools import combinations
from pathlib import Path

from flint import arb, ctx, fmpq

from algebra_check import DATA, run
from angular import check as check_angles
from cover import certify_search_input
from geometry import E, Vec, check_graph
from energy import check as check_energy
from thermal_density import check as check_twists
from local import chamber, full_metric, sqnorm, stability
from lpcert import check as two_point_limit
from parallel import launch
from radii import check as check_radii


def compare_tg(c, X, corners):
    """Locate the angle printed by Tarnai and Gáspár (1991), p. 263."""
    # Compare cosines to avoid taking acos near a possible straight angle.
    lower = (arb("98.9873175") * arb.pi()/180).cos()
    upper = (arb("98.9873165") * arb.pi()/180).cos()
    hits = []
    for ij, y in sorted(corners.items()):
        pts = X + [y]
        edges = list(E) + [(i, 22) for i in ij]
        for v in range(23):
            neighbors = sorted(a+b-v for a,b in edges if v in (a,b))
            for a,b in combinations(neighbors, 2):
                z = (pts[a].dot(pts[b])-c*c)/(1-c*c)
                if z < lower or z > upper:
                    continue
                assert lower < z < upper
                hits.append((ij, a, v, b))
                angle = z.acos()*180/arb.pi()
                assert arb("98.98731700137") < angle < arb("98.98731700138")
    assert hits == [((5, 9), 18, 5, 22)]
    print("Tarnai-Gaspar comparison: only angle 18-5-22 at corner (5,9):",
          angle.str(20), "degrees.")


def compare(X, reference):
    """Match all 23 labeled points to the decimals in Cohn's table."""
    with reference.open(encoding="utf-8") as f:
        Y = [Vec(arb(a) for a in row) for row in csv.reader(f)]
    assert len(Y) == 23 and all(len(row) == 3 for row in Y)
    q0 = Y[0]/sqnorm(Y[0]).sqrt()
    u = Y[6]-q0*q0.dot(Y[6])
    q1 = u/sqnorm(u).sqrt()
    q2 = q1.cross(q0)  # Cohn's stored orientation is the opposite one
    errors = [sqnorm(q0*a + q1*b + q2*d - y).sqrt() for (a,b,d), y in zip(X, Y)]
    assert all(z < fmpq(1, 10**15) for z in errors)
    print("Distance to the table after alignment: < 1e-15 for every point.")


def export(path, c, X, weights, U, corners):
    """Decimal conveniences only; no exported file is a proof input."""
    path.mkdir(exist_ok=True, parents=True)

    def write(name, columns, rows):
        with (path / name).open("w", newline="", encoding="utf-8") as f:
            writer = csv.writer(f)
            writer.writerow(columns)
            for row in rows:
                writer.writerow([z.str(50, radius=False) if isinstance(z, arb) else z
                                 for z in row])
    write("points.csv", ["i", "x", "y", "z"], [(i, *x) for i, x in enumerate(X)])
    write("corners.csv", ["i", "j", "x", "y", "z"],
          [(*ij, *p) for ij, p in sorted(corners.items())])
    write("stress.csv", ["i", "j", "w"], [(*e, w) for e, w in zip(E, weights)])
    write("release.csv", ["i", "vx", "vy", "vz"],
          [(i, *U[3*i:3*i+3]) for i in range(22)])
    write("gram.csv", ["i"] + list(range(23)), [
        [i] + [x.dot(y) for y in X] for i, x in enumerate(X)])
    print("Wrote decimal tables to", path)


def main():
    if not __debug__:
        raise SystemExit("Checks require assertions. Do not run Python with -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    parser.add_argument("--reference", type=Path,
                        help="optional: compare against Cohn's 23 decimal triples")
    parser.add_argument("--search", type=Path, metavar="EXE",
                        help="run every placement using this compiled cover_search")
    parser.add_argument("--jobs", type=int, default=4, help="parallel search workers")
    parser.add_argument("--parts", type=int, default=503, help="residue classes")
    parser.add_argument("--log", type=Path, help="new CSV file for search statistics")
    parser.add_argument("--replay", type=Path, metavar="EXE",
                        help="check every search tree with this Rust verifier")
    parser.add_argument("--save", type=Path, help="new directory for the proof trees")
    args = parser.parse_args()
    if (args.log or args.replay or args.save) and not args.search:
        parser.error("--log, --replay and --save require --search EXE")
    ctx.prec = 1024
    check_graph()
    print("Graph: 22 vertices, 43 edges, 23 faces; 3-connected, asymmetric.")
    c, X, polynomials = run(with_polynomials=True)
    w, vertices, basis = stability(c, X, with_matrices=True)
    pole, corners = chamber(c, X)
    compare_tg(c, X, corners)
    if args.export:
        args.export.mkdir(exist_ok=True, parents=True)
    angular_data = check_angles(polynomials, X, pole, corners, DATA, args.export)
    slopes, splitting = check_energy(c, X, pole, w, basis, args.export)
    check_twists(c, X, pole, basis, slopes, polynomials, angular_data, splitting)
    check_radii(c, X, args.export)
    two_point_limit(c)
    full_metric(c, X, pole, corners, vertices)
    certify_search_input(c, X, corners)
    if args.reference:
        compare(X+[pole], args.reference)
    if args.export:
        export(args.export, c, X+[pole], w, vertices[0], corners)
    print("PASS: elimination, arithmetic, rigidity, chamber and search input.", flush=True)
    if args.search:
        launch(args.search, DATA / "cover.txt", args.jobs, args.parts, args.log,
               args.replay, args.save)
    else:
        print("Global search NOT run. Use --search EXE to check the global bound.")


if __name__ == "__main__":
    main()
