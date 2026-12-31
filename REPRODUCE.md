# Reproducing the Tammes-23 calculations

The manuscript studies 23 equal nonoverlapping balls touching a unit ball. It gives an optimal
outer radius of 0.59301280828395698… and classifies the equality cases.
A movable point accounts for seven nonisomorphic contact graphs. The
subdivision is at the **rational** upper cosine 0.7228469849; its targets
are at the slightly smaller, exact algebraic optimum. The distinction
is needed for the near-optimal stability theorem.

This is an unsigned computer-assisted proof candidate. The numerical
packing is known. The new claims concern global exclusion, the equality
cases, stability, and the exact algebraic and rigidity properties of the
core. At each sufficiently close, strictly smaller ball radius the
quotient of all allowed packings is a 43-ball. Configurations at that
separation with no improving one-point shift have 1,018 graph types;
their quotient has the homotopy type of a 3-sphere.

## What to run

For the equal-ball result, run `--packing --quick` followed by
`--packing --jobs 8`. The first certifies the geometric inputs and printed
angles. The second regenerates and checks every proof tree. Neither requires FLINT.

Run from the directory containing this file. On Windows, `check.cmd`
can replace `python -B check.py` in the commands below. Add `--no-pause`
to the batch command in a terminal or script. Do **not** use Python
`-O`, `-OO` or `PYTHONOPTIMIZE`: assertions are part of the checks.

| Purpose | Command | Cost and scope |
| --- | --- | --- |
| Check just the geometric inputs and angles | `python -B check.py --packing --quick` | Standard-library Python; no subdivision. |
| Reproduce the equal-ball result from scratch | `python -B check.py --packing --jobs 8` | Standard-library Python, C++20 and Rust. All placements; no permanent tree directory. |
| Check the geometry, algebra and nearby-level calculations | `python -B check.py --quick` | Includes the extended paper's auxiliary tests and the two companion computations. No global search. |
| Follow one certified packing through its cuts | `python -B run/follow.py` | Standard-library Python; one positive path, not its siblings. Add `--all` for all 123 examples. |
| Inspect one occupied set, including a genuine template leaf | `python -B check.py --rank 77301` | One placement; compilers required. The argument can be any rank 0 through 1184039. |
| Test the tree implementations | `python -B check.py --smoke` | A single placement, two accepted proofs and ten deliberate corruptions. |
| Run the extended checks and the global search | `python -B check.py --jobs 8` | All placements, including Rust replay. Temporary tree files are discarded per worker. |
| Check a previously saved forest | `python -B check.py --packing --read trees --jobs 8` | Python standard library and Rust. Rebuilds the geometric input; no producer, optimizer, logs or FLINT. |
| Construct every vertex at the relaxed threshold | `python -B certificate/witness.py --all` | Direct rational enclosures of all 318 packings. No search. |
| Optional second algebraic calculation | `python -B certificate/alternative.py` | SymPy with Python integers. Separate coordinates, closure, resultant and modular calculations. |

The exhaustive runs take **hours**, not seconds, on a multicore PC.
See [the recorded run](run/README.md) for the machine, elapsed times,
sizes and counts. `python -B run/audit.py` compares the two logs; the
optional `--scan trees` also reads the stream grammar and checks the
byte counts. Neither procedure replaces the geometric replay.
The default is four concurrent workers and 503 residue classes. Use fewer
workers on a shared machine. To keep every tree, allow at least 15 GB of
working space; actual size depends on the tree choices. A successful
short test, a single shard or the statistics alone does not establish the
global bound.

## Prerequisites and build

Tested on 64-bit Windows with CPython 3.12.10, python-flint 0.9.0,
C++20 with signed 128-bit integers (GCC 13.1 and Clang via Zig 0.14.1)
and rustc 1.88.0. No third-party Rust crates, LP packages or network
calls are used by the proof programs. For the extended checks (without
`--packing`) install the additional dependency, preferably in a Python
virtual environment:

~~~sh
python -m pip install -r certificate/requirements.txt
~~~

The driver builds missing or stale executables in `build/` with
`g++` or `clang++`, and `rustc`, as needed. If neither C++ compiler
is on the path, the driver tries `zig c++` (tested with Zig 0.14.1).
On Windows the C++ compiler must support `__int128_t`; MSVC alone
does not suffice. Some MinGW linkers have trouble with non-ASCII
Rust installation paths. The driver uses a relative Rust sysroot when
possible; if linking still fails, use an ASCII-only toolchain path.
To compile manually on Linux or macOS:

~~~sh
mkdir -p build
g++ -std=c++20 -O3 certificate/cover_search.cpp -o build/cover_search
rustc --edition=2021 -O -C overflow-checks=yes certificate/replay.rs -o build/replay
~~~

On Windows add `.exe` to both output names. The Rust build must retain
**overflow checks**, even when optimized. To use your own builds, specify
`--producer PATH` and/or `--checker PATH`. The source archives contain
no executables. The scripts do not need administrator permissions.

## Inspect one nonempty placement

The same example can be checked at three different scales.

~~~sh
python -B certificate/witness.py --ranks run/local-ranks.csv
python -B run/follow.py
python -B check.py --rank 77301
~~~

1. **Placement.** Two packings constructed in Appendix C realize 123
   different ranks. The first command builds them and compares their
   ranks with the recorded inventory. In [placements.csv](tables/placements.csv)
   rank 77301 uses case 0, anchors 0 and 4, and positive handedness in
   the seed frame. Its three carriers are 6, 5 and 6: the same point
   can carry an arc and the wall.
2. **One path.** [follow.py](run/follow.py) reconstructs this packing,
   projects it and computes the integer cuts in Python. After every
   change of a cell it checks that the entire projected witness box
   remains strictly inside. At a split the box must lie on the indicated
   side of the line. After 198 splits the test matches template 0,
   reflected because the template and witness use opposite axis
   conventions. The largest squared box-corner distance is 10,216,872,
   below the limit 3,600² = 12,960,000 in grid units. The path contains
   no precomputed coordinates or answers to the exclusion tests.
3. **One tree.** The last command requires both compilers. It generates
   all descendants of the same placement and checks them with Rust,
   including siblings off the path. The driver sets the modulus to
   1,184,040 to isolate a single rank and deletes the temporary file.
   The [recorded run](run/README.md) reached a single template leaf at
   this rank. Counts can change with different builds.

The second command accepts `--rank R` for any rank in the witness table.
Use `python -B run/follow.py --all` to check all 123 stored paths, or
add `--trees trees --parts 503 --save fresh-paths.txt` to extract and
check the paths from a new forest. In [witness-paths.txt](run/witness-paths.txt)
a line gives the rank followed by split opcodes from
[the stream specification](TREE_FORMAT.md#1-root-and-byte-order),
positive for the lower child and negative for the upper one. The terminal
template instruction is implicit. The positive-path test does not
validate any sibling subtree, dual exclusion or completeness claim.

## Keep and replay the entire proof

To separate production and verification, use a new directory for the
trees and new log filenames:

~~~sh
python -B check.py --packing --generate trees --jobs 8 --parts 503 --log generated.csv
python -B check.py --packing --read trees --jobs 8 --parts 503 --log replayed.csv
~~~

Alternatively, `--keep trees` runs both steps per shard and keeps the
results. If using `--read`, set `--parts` to the number of streams in the
saved forest. The independent replay insists on all required ranks and on
exact end of file for every stream. It uses neither the generator's
floating-point LP solver nor its hull implementation. Failures are fatal;
the program never treats depth, grid or storage limits as certificates.
A complete replay ends with **PASS: integer-only replay of all 1184040
placements.** A combined run prints confirmation of the replay and the
exhaustive cover. Read [TREE_FORMAT.md](TREE_FORMAT.md) to audit or
replace the verifier.

The multipliers and tree shapes can differ between compilers. The proof
checks inequalities, not a prescribed node count. The two logs from one
forest must agree after sorting by residue; neither is read as input.
The large, regenerable forest is separate from the source archives.

## Which computation proves which statement?

1. **Core, existence and isolation.** `certificate/verify.py` reads
   `data/P.txt` (589 coefficients, constant first) and
   `data/boxes.txt` (four rows of proposed decimal midpoints for
   c, positive t and negative t). It reconstructs the polynomials in
   `geometry.py` and checks all factors, isolations, conjugacy and
   Frobenius data in `algebra_check.py`. It uses 1024-bit outward-rounded
   arithmetic for strict inequalities. The determinant, stress, nonlinear
   estimates, polar vertices and chamber bounds are checked in `local.py`.
   Its `full_metric` also checks the 42 stress-simplex candidates and the
   three normal cones at the corners of the free point's chamber. The
   two sharp **first-order** constants are different: **9006.91228…**
   for the 22-point core and **9048.04355…** for distance to the whole
   optimal set. The sharp uniform bounds on the closed interval are
   larger; see item 6.
2. **A second route to the geometry.** `certificate/rational.py` needs
   only the Python standard library. `core_only.py` works from
   `data/seed.csv`, 23 rounded triples derived from the constructed
   configuration. Decimal Gaussian elimination proposes preconditioners;
   integers and fractions certify the contraction and inverse bounds.
   Neither the polynomial nor a root table is used. It then encloses
   the core, stress, polar vertices, the two chambers, the full normal
   estimate and the planar targets by directed integer arithmetic.
   The exact-radius and contact
   classification arguments can therefore be checked without FLINT.
   `degrees.py` uses rational alternating series to bracket the displayed
   angles, including the diameter of the movable region.
3. **Input to the global proof.** Both routes recompute the five integer
   thresholds and 92 templates in `data/cover.txt`. They share the short
   program `mesh.py` for the integer mesh inequalities. The Lean
   proof separately checks the concrete mesh, not the Python output.
   The other data
   files and numerical exports are not read by the C++ or Rust programs.
4. **Global localization.** `cover_search.cpp` processes all increasing
   21-subsets of 28 cells; `parallel.py` schedules disjoint residues.
   `replay.rs` independently reconstructs each root and checks the
   propagation, dual exclusions, two-child splits and local matches.
   `replay_all.py` is the standalone forest entry point. See §§5–6 of
   the geometric paper, or §§7–9 of the extended paper including stability.
5. **Alternate polynomial and group data.** `field_check.py` is a
   standard-library modular check using a packed Frobenius matrix.
   `alternative.py` also rederives the angle factor in a diagonal
   frame by a degree-2000 interpolation. It requires
   `python -m pip install sympy==1.14.0` and selects the pure Python
   backend. Run it as a separate program. Neither alternate check
   replaces the global search.
6. **Nearby levels.** `extremal.py` verifies the inverse, derivative
   margins and endpoint enclosures in Appendix D: the sharp **uniform**
   constants up to 0.7228469849 are **9007.1167718080…** for the core
   and **9048.2489523714…** for the full packing. `strata.py` checks
   the uniform polar and slack estimates and the 318 vertex graphs of
   §10. `irreducible.py` verifies the signs, flip exclusions, mask
   enumeration, graph comparisons and order reduction in §11.
   `witness.py` constructs two packings in 69 coordinates and tests
   123 occupied sets. With `--all` it constructs all 318 vertices
   at the endpoint, separately from the proof by slack coordinates.
   `reach.py` uses an integer assignment search and a three-dimensional
   polar decomposition to certify the first contact between Euclidean
   tubes around distinct labeled components (Appendix E). It does not
   treat such tubes as packings at a different separation.
   `cooperation.py` and `pinning.py` check motions and obstructions to
   fixing sites (§12 and Appendix G). `lpcert.py` checks the sharp two-point
   LP bound (Appendix F), and `angular.py` and `incidence.py` check the
   angular relations and finite-field ranks (Appendix H).
7. **Formal checks.** See [formal/README.md](formal/README.md).
   Lean 4.24.0 proves existence of the stated components and their
   persistence without using a forest. Its global theorem
   [Chamber.solution](formal/Count.lean) assumes only a finite integer
   derivation at every occupied rank. [Tree.replay_forest](formal/ReplayStack.lean)
   derives this premise from integer stack transitions and complete
   residue streams. The [correspondence with the
   replay](TREE_FORMAT.md#8-reading-an-accepted-stream-as-an-integer-derivation)
   and actual execution remain external. With the same premise,
   [Chamber.sublevels](formal/Sublevels.lean) proves uniqueness of the
   nearest optimum, the joint equivariant retraction and the component
   count for all intermediate levels. Its constants are coarser. The
   polynomial calculation and several finer geometric results use
   separate checks; Lean does not certify the entire paper.
8. **Companions.** `verify.py` invokes `radii.py` for the unequal-ball
   orders, radius enclosures and frontier inequalities. `energy.py`,
   `thermal_density.py`, `classifier.py` and `budget.py` check the small
   matrix, field, interval and breakpoint calculations for the energy
   paper. The proofs interpreting these calculations are in the manuscripts.
   For prescribed radii use `python -B certificate/radii.py --profile`
   followed by 23 positive decimal ratios, in arbitrary order, with
   log(max/min) ≤ 9 × 10⁻¹¹. The reported common scale multiplies the
   original ratios, not a normalized list. Only the omitted-edge label can
   remain undecided at a tie.

A fresh global geometry check without FLINT can also be run directly,
using the two executables compiled above:

~~~sh
python -B certificate/rational.py
python -B certificate/parallel.py build/cover_search certificate/data/cover.txt --replay build/replay --jobs 8 --parts 503
~~~

## External comparison, tables and figures

No external coordinates are required. For the optional check against
[Henry Cohn's entry (3,23)](https://spherical-codes.org/code/3/23),
save the [coordinate file](https://spherical-codes.org/coordinates/3/23) locally
as `cohn.csv` without changing its order. Then:

~~~sh
python -B certificate/verify.py --reference cohn.csv
python -B certificate/rational.py --reference cohn.csv
~~~

The first comparison aligns all 23 labels by one isometry. The second
uses the external triples instead of the supplied seed. The tests refer
to the order and precision of the entry consulted on 12 December 2026.
Independently of this option, the verifier checks the angle reported on
p. 263 of [Tarnai and Gáspár (1991)](https://doi.org/10.1098/rspa.1991.0046).
Only angle 18–5–22 at the (5,9) corner rounds to 98.987317° among
the incident pairs of contact arcs at all three corners.

To regenerate all 16 tables, run the following in order:

~~~sh
python -B certificate/verify.py --export reproduced
python -B certificate/strata.py --export reproduced/vertices.csv
python -B certificate/witness.py --all --coordinates reproduced/nearby.csv --export reproduced/placements.csv
python -B certificate/irreducible.py --export reproduced/irreducible.csv --certificate reproduced/collapse.csv
~~~

The CSVs are not inputs to the global replay. Some are used to reproduce
the *proposals* embedded in Lean. Site labels and witness row indices start at zero; the ordering in `prices.csv` starts at rank 1.
The first five tables use the frame with x₀=(1,0,0), x₆ in the upper
xy half-plane and det(x₀,x₆,x₄)>0. The direct witnesses instead use
the rotation slice specified by the rounded seed.

| File in tables/ | Contents |
| --- | --- |
| points.csv | 22 core unit directions, then the clearance maximizer p |
| gram.csv | 23 by 23 matrix including p |
| stress.csv | 43 core edges and a normalized positive stress |
| release.csv | 22 velocity triples U for releasing edge {8,19} |
| corners.csv | Three chamber corners indexed by their two contacts |
| vertices.csv | Each row specifies deleted core edges and two contacts on the last point; the row number is the case index. |
| nearby.csv | For each of 318 cases, the 23 box centers as integers in units of 10⁻³²; use radius 10⁻²⁰ per coordinate. |
| placements.csv | Two cases, 123 ranks; anchor labels, reflected-axis sign and carriers of the two arcs and wall. |
| irreducible.csv | 1,018 shift-free patterns; contact count, isolated core labels and removed edges. The free point is always isolated. |
| collapse.csv | Ordered deletion and witness row indices in irreducible.csv for the reduction to 98 faces. |
| angles.csv | Angular values and basis combinations for pairs from the 22 core sites, three corners and clearance maximizer (Appendix H labels). |
| prices.csv | Slot indices and the two marginal costs for unequal radii, in descending order of the assigned radii. |
| designs.csv | Radii and direction triples for the unequal-ball examples. |
| thermal.csv | Cosines, core weights and first variations for Riesz and Gaussian energies. |
| splitting.csv | Row sums and splitting vectors for the classifier and feature problem. |
| tradeoff.csv | Positive breakpoints, contacts released, stress shifts and limiting error coefficients. |

To redraw the five main figures and the PNG preview, run
`python -B figures/draw.py`. This reads `tables/` and
`certificate/data/cover.txt`. For the energy figure and the two
unequal-radius figures, run `python -B figures/budget.py` and
`python -B figures/radii_plots.py`. The figure scripts use NumPy
and Matplotlib (tested with 2.5.5 and 3.11.2); the last also needs
python-flint to resolve the very small deviations from secants.
The manuscript source bundle includes all eight vector figures.
From the directory with the TeX sources, run `tectonic packing.tex`,
`tectonic tammes23.tex`, `tectonic radii.tex` or `tectonic selection.tex`.
Each source includes its own bibliography.

## Research status

OpenAI Codex was used for problem selection, literature search, mathematical
development, implementation, verification and drafting. The implementations
are separate checks produced in the same research session. The manuscript
contains a disclosure. A prospective author must personally substantiate
the claims, check priority and take responsibility for any submission in
accordance with the journal's policies.
