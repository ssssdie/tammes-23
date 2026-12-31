# Lean verification of the 23-ball problem

There are two main entry points. The distinction is important: a
geometrically isolated family of packings need not be globally optimal.

* **No search hypothesis.** [Chamber.certified_islands](Islands.lean)
  constructs real unit vectors at a specified cosine c and at least
  2 × 23! distinct labeled connected components at that threshold.
  Each component is homeomorphic to SO(3) times a closed triangle,
  and each realizes exactly the seven specified graph types. The
  components remain separate even at c + 3.5 × 10⁻⁹. Within each
  enlarged component no packing improves on c. See also
  [Chamber.constructed_balls](Balls.lean) for the actual touching balls.
* **With one discrete hypothesis.** [Chamber.solution](Count.lean)
  takes [Tree.Forest](Forest.lean). It proves the global optimum for
  arbitrary centers of 23 balls tangent to a unit ball, identifies the
  whole equality set, and counts its connected components. The theorem
  [Chamber.exhaustive_islands](Islands.lean) also identifies every
  optimal packing with exactly one of the exhibited components.
  [Tree.optimum_of_forest](Forest.lean) stops at global optimality
  and recovery of the core, before the chamber classification.
  With the **same** premise, [Chamber.sublevels](Sublevels.lean)
  proves existence, uniqueness and continuity of nearest optimal
  packings on M ≤ 0.7228469849. One equivariant strong deformation
  retracts every intermediate sublevel onto the optimum. All have
  exactly 2 × 23! components. Every neighborhood of a nonoptimum in
  this range contains a strictly better packing.

Names above have prefix `Tammes23.`. The exact value here is specified
by a real realization and rational intervals, independently of the
minimal-polynomial calculation. The enclosures are strict:

~~~text
0.7228469848683996668960689935151773 < c < 0.7228469848683996668960689935151774
0.59301280828395698476497238         < r < 0.59301280828395698476497239
~~~

[Touching](Balls.lean) means r > 0, squared center norms (1+r)²
and squared pair distances at least (2r)². The ambient space is
ℝ × ℝ × ℝ with explicit dot products; distances used in the statements
are Euclidean. [configs](Component.lean) is a set of labeled 23-tuples
of unit vectors with off-diagonal inner products at most the argument.
The 22 core labels are 0–21. The remaining slot may carry any label
after permutation. [Catalogue](Catalogue.lean) includes **existence,
exhaustion and uniqueness** up to orthogonal maps and permutations.
Its triangle map sends contacts to zero barycentric coordinates, in
the support order 5, 16, 9.

## What remains outside the kernel

`Tree.Forest` says that for every natural rank below 1,184,040,
there is an ordering of its occupied cells and a finite derivation
using only integer and finite incidence tests. It has no hypothesis
about the shape of an optimum or the validity of a real-variable
estimate. The [derivation rules](Derivation.lean) allow contradictions,
template hits, simultaneous contractions and two-child splits.

There is also a lower-level interface. [Tree.replay_forest](ReplayStack.lean)
deduces `Tree.Forest` from `Tree.Replay m` for **any** positive number
of streams. A run consists of integer tests and transitions on a stack
of pending states. It starts at a single ranked placement and may finish
only at the empty stack. Each stream advances by exactly its modulus.
The proof needs no separate assumption that the tree is complete.

**This repository does not contain a Lean proof of `Tree.Forest`.**
The exhaustive evaluation is by [replay.rs](../certificate/replay.rs),
not the Lean kernel. See the [rule-by-rule translation](../TREE_FORMAT.md#8-reading-an-accepted-stream-as-an-integer-derivation).
The file reader, scheduling, implementation of the integer checks,
compilation and the actual replay remain outside the formalization.
The complete proof requires that step or another proof of the finite
statement. No recorded PASS message, CSV or assumption of successful
execution is imported into Lean.

The formal retraction uses the distance bound 121000 (M − c) and
the decay factor (1 − t)(1 + t/2), not the sharper estimates of the
article. The algebraic elimination and Galois group, the sharp stability
constants, the near-optimal polytope model, the interpretation of the
star enumeration and the numerical comparisons are separate from
the global Lean theorems. Some auxiliary checks are listed below.

## Reproduce the formal check

Use Lean **4.24.0**, [mathlib v4.24.0](https://github.com/leanprover-community/mathlib4/tree/v4.24.0),
Python 3.12, Git and Elan. The Python driver uses only the standard
library. Keep this directory next to `tables/` and `certificate/`.
From a fresh mathlib checkout:

~~~sh
git clone --depth 1 --branch v4.24.0 https://github.com/leanprover-community/mathlib4.git
cd mathlib4
lake exe cache get
lake env python -B /path/to/Tammes23/formal/check_lemmas.py
~~~

Alternatively, fetch only the modules imported by this proof and their
dependencies, instead of running the full cache command:

~~~sh
lake exe cache get Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Analysis.Convex.Combination Mathlib.Analysis.Normed.Group.Constructions Mathlib.Analysis.Normed.Module.Basic Mathlib.Data.Finset.Card Mathlib.Data.Finset.Max Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.Fin Mathlib.Data.Fintype.Perm Mathlib.Data.List.Permutation Mathlib.Data.Nat.Choose.Basic Mathlib.Data.Real.Sqrt Mathlib.Logic.Equiv.Fin.Rotate Mathlib.SetTheory.Cardinal.Finite Mathlib.Tactic.FieldSimp Mathlib.Tactic.FinCases Mathlib.Tactic.Linarith Mathlib.Tactic.LinearCombination Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Topology.Connected.TotallyDisconnected Mathlib.Topology.Homeomorph.Lemmas Mathlib.Topology.MetricSpace.Contracting Mathlib.Topology.Order.IntermediateValue Mathlib.Topology.Order.Real
~~~

The driver checks that the input renderers reproduce the embedded
integer lists, compiles the project modules in a **new temporary
directory**, treats warnings as errors and requests an axiom report for
each named theorem. The allowed list is `Classical.choice`, `Quot.sound`,
`propext`. Concrete decisions use kernel reduction, not native code.
The renderers produce proposals; the proofs use the literals and verify
the needed inequalities. A prior project build, the tree files and the
compiled Rust and C++ programs are not needed for this command.

## Reading the proof

| Modules | Key step |
| --- | --- |
| ExampleData, ExampleBox, ExampleRows, ExampleProof | Use reflection in the plane of sites 6 and 12. A 55-variable right-preconditioned contraction gives a real packing with exactly 45 contacts, the free point touching 5 and 16. All other gaps exceed 10⁻⁶. |
| DualData, DualBound, DualRows, DualMatrix, DualAction, DualResidual, DualProof | A 67 × 68 integer multiplier matrix, 4,356 reconstruction entries plus an equilibrium row, and a uniform perturbation bound prove the one-sided estimate with denominator 9007. |
| Frames, Alignment, Component, Growth, Barrier | Attainment and continuity of the closest-frame distance, its stationarity, nonlinear growth and the excluded distance interval. The same core assignment works throughout each component at 0.7228469849. |
| RigidLevel, TurnMotion, ContactCut, ContactWalk, ContactBend, Hinge, Flex | A maximum-contact representative, a second neighbor at each vertex, and the exclusion of a thin network via a walk, two bends, continuous circle intersections and a rotation of the intervening block. |
| AnchorFrame, MarkedFrame, Representative, Reduction | Normalize one contact and order three neighbors to obtain the two arcs and the wall. No graph of the candidate packing is imposed. |
| Chart, Interpolation, Winding, Chains, GridRim, GridChecker, MeshData, MeshProof, Roots, Marks | Use signed ray crossings. The 28 cells give 118 fan triangles: their 354 directed edges cancel in 161 pairs leaving 32 outer edges. Check separation at 1,138 ordered vertex pairs, establish single occupancy including boundary cases, and obtain a root by binomial unranking. |
| Targets, TemplateData, TemplateRows, TemplateMap, TemplateHit | Verify 92 rational orthogonal matrices against the rounded chart targets. A successful match puts the chosen 22-tuple at distance at most 0.000123. |
| Trimming, Rounding, Exclusion, Plane, Retain, PairBound, Carriers, Unary, BoxRows, Farkas, Matching, Derivation, Forest | Prove the integer calculus sound for arbitrary real positions. In particular a pair of trims can use the same pre-state, a segment or singleton is legal, and the second handedness reflects the whole configuration. |
| Polygon, Crossings, LeafRows, ReplayStack | Convert cyclic vertex lists, segments and singletons to valid cells. Check the minimum scores, the absolute-value crossing rule, leaf offsets and extension of an injection. Reduce the individual stack actions and residue streams to the forest premise. |
| Bands, SupportCover, CutData, CapCut, RayMap, Triangle | Truncate the polar polyhedron at total slack 1/4000. Compare 42 intersections with three neighbors each. Normalize three slacks to obtain an explicit homeomorphism with the closed simplex. |
| CoreWalks, GraphTypes, Picture, Catalogue, Balls | Five-step walk counts distinguish all core labels. The seven graph types are attained and inequivalent. Convert the spherical statement to centers and radii. |
| Orthogonal, ProductSpace, PlaneTurn, Orientation, Components, Count | Parameterize the labeled equality set by labelings × O(3) × the closed simplex. Two plane reflections align each successive axis; volume separates the two components of O(3). |
| Collar, LabelRecovery, Persistence, ProperFrames, Islands | At distance 0.000064 the lower growth bound exceeds 3.5 × 10⁻⁹. Recover labels at equality and keep a specified triple noncoplanar throughout the collar. Obtain the component homeomorphisms and persistence independently of the forest. |
| Clearance, Restoration, ReturnPath | A second truncation certifies a rational interior point and radius 1/4000 even at cosine 0.722848. Repair the free point and prove a return path to any sufficiently close optimum. |
| ChordBounds, InnerArc, CapNormal, FrameChange | Take a short step toward a competing free point and repair it at quadratic cost. Use the determinant of sites 5, 16, 9 to bound changes of frame on every vector. |
| Nearest, ChordPair, Projection | Stationarity cancels the skew term. Within one labeling a competitor incurs at least half its squared distance from the nearest point in extra cost. All nearest optima have that same labeling by the return path and persistence. Use a closed graph and compact target for continuity. |
| Deformation, Sublevels | The normalized interpolation commutes with all isometries of the sphere and all relabelings. The same homotopy respects every intermediate sublevel, gives strict improvement and proves exhaustion of the component count. |

## Further checks

* **StarData, StarRules, StarProof, StarOrder, StarSlide, StarJoin.**
  For the given integer star data, verify the sign tests and enumerate
  all compatible masks. There are 1,236 before filtering and 1,018
  distinct masks after the fan and proper-support tests. Check all
  920 ordered deletions with their witnesses. The 98 remaining masks
  are order-isomorphic to the nonempty faces of the join of a square
  and pentagon. The interval transfer, graph comparisons and geometric
  interpretation are in the article and `certificate/irreducible.py`.
* **Stress, Normal, Repair, Slacks.** Verify abstract inequalities
  for the stress simplex, the normal-cone estimates, interpolation
  and the projective slack map, given the respective numerical or
  analytic hypotheses. See the manuscript and separate certificate
  programs for those hypotheses and the full near-optimal results.
