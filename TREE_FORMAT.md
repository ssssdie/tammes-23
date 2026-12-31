# Replay specification for the Tammes-23 forest

A forest is a list of instructions, **not** a list of trusted conclusions.
The checker reconstructs the sets on which all the instructions operate.
The paper proves why each rule is sufficient; this document fixes the
integer conventions and the order in which rules are invoked. The inputs
are the certified file `certificate/data/cover.txt` and the streams described
below. No floating-point values, CSV logs, vertex coordinates of child
polygons, proposed LP coefficients or claimed matches are accepted from
the streams.

## 1. Root and byte order

All indices are zero based. Enumerate increasing 21-tuples from
0,…,27 in lexicographic order. There are 1,184,040 tuples. File
`tree-000000.bin` holds residue 0, and similarly for the other residues.
For file number r of m, visit ranks r, r+m, … strictly below 1,184,040,
in that order. A file is a sequence of:

1. Four bytes, the **required** rank as a little-endian unsigned integer.
2. One tree in depth-first preorder.

No padding, magic number or footer is present. The verifier must exhaust
every tree, then require exact EOF after the final required rank. A full
check requires all residues 0,…,m−1. The usual m is 503; a proof for
one value of m cannot be checked by silently choosing another.

Each tree instruction is one byte. Apply the propagation in §4 first.

| Byte | Meaning | What must be checked |
| ---: | --- | --- |
| 0 | Propagation contradiction | A required mark has no possible carrier, or a trim has no retained vertex. |
| 1–42 | Split | For byte 1+2i+k bisect coordinate k of polygon i. Read both subtrees, lower first. |
| 43 | Local leaf | One target list, in one of the two handednesses, matches injectively as in §6. |
| 44 | Integer linear contradiction | Read one count byte n in 1,…,43, then n records as in §5. |
| 45–255 | Invalid | Reject. |

Only action 0 may accompany a propagation contradiction; in all other
cases action 0 is invalid. Depth starts at 0 and no split is permitted
at depth 400. A depth, capacity or grid limit cannot certify a leaf.

## 2. Input and integer units

`cover.txt` consists of 198 nonempty lines of decimal integers:

- the five floors K, R₂, D_w, U, V defined in the paper, in that order;
- 76 28, then 76 grid points (two signed coordinates per line);
- 28 counterclockwise polygons: vertex count followed by indices;
- 92 target lists: count followed by that many grid pairs. The first 86
  lists have 20 targets, the last six have 21. The reflected lists negate
  the second coordinates.

The five floors use **c₊ = 0.7228469849 exactly**. The target lists use the
exact reference configuration at **c★**, not c₊. Certify the whole input
with `rational.py` or `verify.py` before replay. The polygon data have no
special trust status: coverage, orientations and the single-occupancy
margin are checked by `mesh.py`.

Let M=2²⁸, Q=M², S=2⁴⁶. Coordinates in the streams' reconstructed state
are in units of 1/M. Scores below are in units of 1/Q. Division marked
floor is toward negative infinity, even for negative operands. Division
marked truncation is toward zero. Use sufficiently wide integers; in the
Rust checker both intermediate overflow and out-of-range narrowing fail.

For a grid vertex v define L(v)=Q+|v|², h(v)=floor(K L(v)/S). For a box
B=[l₀,u₀]×[l₁,u₁], define

~~~text
width(B) = max_k (u_k-l_k)
delta(B) = sum_k (u_k-l_k)^2
high(B)  = Q + sum_k max(l_k^2,u_k^2)
pen(v,B) = ceil(max(0,h(v)+1-Q) delta(B)/(4Q))
P(v,w)   = floor(h(v) L(w)/Q) - |v-w|^2.
~~~

For a polygon, its box is the smallest axis-parallel rectangle containing
its vertices. A segment and a singleton are legal polygons. On input,
check that every listed vertex is on the nonnegative side of every
directed edge of its cell. After **every** construction of a cyclic list
of length at least three, including on input, check that each consecutive
triple (also across the wrap) has strictly positive signed area. Require
distinct endpoints for a segment.

## 3. Trimming and splitting

Given integer lower scores f on the cyclic list of vertices, retain all
vertices with f≤0. Keep the polygon unchanged if they all qualify. No
such vertex is a contradiction. On each edge from a retained endpoint a
to a discarded endpoint b (interchange endpoints as needed), set
p=f(a)≤0, q=f(b)>0, d=b−a. Choose axis k with greatest |d_k|, ties going
to axis 0; for a split always use its specified axis. Set

~~~text
w = |d_k| > 0
s = ceil((-p) w / (q-p)).
~~~

Add two points with coordinate k equal to a_k+sign(d_k)s. For coordinate
1−k take the floor and ceiling of a_(1−k)+d_(1−k)s/w. Take the convex hull
of the proposed and retained points. The output cyclic list is
counterclockwise starting at its lexicographically smallest point, with
duplicates and intermediate collinear points removed. Use the ordered
endpoints for a segment. The initial polygon lists, until a trim changes
them, have the order in the input.

If an ordinary trim would give more than 18 vertices, keep the old polygon
instead. A trim triggers another sweep only if the inward change of **some**
box face, multiplied by 100, exceeds the old width. A smaller improvement
is kept but does not itself request another sweep.

The Rust verifier also tests every output supporting half-plane directly on
each retained vertex and on each exact rational crossing. If its affine
functional g is nonnegative inside, the crossing test is
q g(a)−p g(b) ≥ 0. For output segments it tests both line orientations and
all four box bounds; for a singleton the box bounds suffice.

For a split, first require u_k−l_k>1. Set m=l_k+floor((u_k−l_k)/2).
If the polygon has more than 14 vertices, replace it by its bounding box
before the cut. Use the trim with f(v)=v_k−m for the lower child and
f(v)=m−v_k for the upper child; check the corresponding closed bound.
Both children therefore include the cutting coordinate. A split must
succeed. The root starts with every index active; children start with
only the split index active.

## 4. Propagation at a node

Recompute three carrier lists from the current polygons. For B as above
and H the largest squared vertex norm in the polygon:

~~~text
wall:       u_0 >= floor(D_w M/S)
upper arc:  H >= R2, u_1 >= 0, u_0 >= -U-1
lower arc:  H >= R2, l_1 <= 0, u_0 >= -V-1.
~~~

An empty list is a contradiction. A singleton wall list forces that index
onto the wall. The union of the indices in singleton arc lists is forced
onto the circle. The same index may be forced onto both wall and circle.

Repeat the following at most 12 times, stopping if the active set is empty:

1. In the first sweep only, add all forced indices to the active set.
   Start an empty next set. The forced lists stay fixed during the sweep.
2. Remove the smallest active index i. For this polygon, in order, apply
   the following trims, recomputing the current box after each change.
   Here z is the first vertex of largest squared norm at the time of the
   tangent trim.

| Code | When applied | Score at v |
| ---: | --- | --- |
| 21 | u₀ > floor(D_w M/S) | M v₀ − (D_w+1) Q/S |
| 22 | H > R₂+1 | 2v·z − \|z\|² − (R₂+1) |
| 23 | forced onto the wall | D_w Q/S − M v₀ |
| 24 | forced onto the circle | R₂ − Σ_k ((l_k+u_k)v_k−l_k u_k) |

3. For j in increasing order, if j≠i and j is **not still active**,
   process that pair. For boxes B and C, skip the pair if the minimum
   squared distance between the boxes exceeds
   floor(floor(K high(B)/S) high(C)/Q)+20. Skipping can only weaken
   contraction. Otherwise, with vertices v and w of the two polygons,
   form both lists before either trim:

~~~text
f(v) = min_w P(v,w) - pen(v,C)
g(w) = min_v P(v,w) - pen(w,B).
~~~

   The second expression uses P(v,w), not P(w,v). Trim the first polygon
   with f and the second with g. Put each index whose trim triggered
   another sweep in the next set. This also applies to the unary trims.
4. Repeat steps 2–3 until the active set is empty. Recompute the three
   carrier lists. Add to the next set each index newly forced onto the
   circle or newly forced onto the wall. The next set becomes active.

A failed trim or empty carrier list ends propagation immediately. For
ordinary scores, the tested feasible subset is preserved even when an
approximation extends beyond an original mesh edge. Never infer proximity
to an exact core from a mesh index.

## 5. Linear contradiction (44)

A record is an unsigned 16-bit tag and an unsigned 48-bit weight, both
little endian. Require weight ≤ 2⁴⁰. Decode tag = 25i+j, 0≤i<21.

- For 0≤j<21 require i≠j. Use the 16 corners of boxes B_i,B_j, in
  coordinate order i₀,i₁,j₀,j₁, low bit first. The score is
  P(v,w)−pen(v,B_j).
- For 21≤j≤24 use the four corners of B_i and the single-point score of
  that code. For 22 use z_k=trunc((l_k+u_k)/2), not the farthest vertex.
  Codes 23 and 24 require the corresponding current forced mark.

Each bit 0 selects a lower endpoint, 1 an upper endpoint. Replace each
corner score by its floor after division by 4096, denoting the result
by F(ν). For each of the q=2 or 4 axes, take the sum of F on its upper
face minus the sum on its lower face and divide by 2^(q−1), truncating
toward zero. These are the slopes a. Set b=max_ν(a·ν−F(ν)).
Extend each row by zeros to the 42 positions (0₀,0₁,…,20₀,20₁).

Let A,B be the weighted sums of the extended slopes and intercepts.
Accept only if Σ_j min(0,A_j)>B. All these calculations are integer
calculations; choosing the rows, directions or weights is not trusted.

## 6. Local leaf (43) and counts

For one target list in one handedness, match every target to a **distinct**
polygon, testing that all four corners of the polygon's current box have
squared distance ≤3600² from that target. One polygon is unrestricted in
a 20-target match. The input certification bounds target rounding by
less than one additional grid unit. The proof needs a successful match,
not uniqueness. A feasible point is not required to exist in a local leaf.

The CSV fields are residue, modulus, placements, entered, nodes, dual,
local and depth. “Entered” counts roots that survive propagation; “nodes”
counts actions 1–44, not action 0. “Depth” is the greatest depth of a
nonzero action. With R roots, N nodes, D dual leaves and L local leaves
there are I=N−D−L internal nodes, R+I−D−L zero actions and R+2I total
actions. These counts say nothing about the number of distinct optimal
configurations. The replay verifier never reads a statistics file.

## 7. Small test

`certificate/data/sample.hex` contains one unpadded tree stream in hex
(rank 294920, modulus 1184040). It has 748 nonzero actions, including
two dual leaves, and maximum nonzero depth 20. `python -B check.py --smoke`
checks this stream and a freshly produced tree, then tests the rejection
of wrong ranks, spurious leaves, malformed or ineffective duals, truncation
and trailing garbage. This is an implementation test, not the full forest.

## 8. Reading an accepted stream as an integer derivation

The lower-level interface is [Tree.Replay](formal/ReplayStack.lean).
The theorem `Tree.replay_forest` reduces these integer stack transitions
to [Tree.Forest](formal/Forest.lean), whose soundness for arbitrary real
positions is also proved in Lean. Connecting the Rust code and the
particular bytes to the transitions below is a code-review and execution
obligation, **not** an axiom about the result of an executable.

* **Roots.** The loop in `placement` includes the next index exactly when
  the residual rank is smaller than the size of its include block. This
  is `Mesh.unpack` in [Roots](formal/Roots.lean). The increasing sequence
  gives the injection in `Tree.Root`. The vertex tests in `load` give
  `Enters`; the initial tag set is empty. The outer driver requires every
  residue, with each stream checked in its prescribed order through EOF.
* **Cells.** For a directed side a→b take as row the integer affine form
  det(b−a, x−a), nonnegative inside. In [Valid](formal/Plane.lean) its
  endpoints are a,b. Normals sum to zero around the cycle. The positive
  turns tested in `Poly::refresh` give the required transverse rows:
  predecessor at a and successor at b. For a segment use both directed
  sides and the two coordinate bounds on one axis of nonzero span. Each
  bound has its endpoint listed twice; the two line rows are transverse
  there with opposite signs. For a singleton use all four box rows, each
  with the same point twice. These representations use no extra vertices.
  [Polygon](formal/Polygon.lean) verifies all three cases. There is no
  need to infer global convexity from local turns.
* **Trimming.** Use the actual vertex scores for the finite table
  `Sheet`. Equal vertices get equal scores. For a new row, `retained`
  tests the two endpoint implications and the two cleared crossing
  implications of [Retained](formal/Retain.lean). For the extra rows
  of a segment or singleton, a degenerate input edge requires only its
  endpoint test. The output half-planes thus satisfy `Encloses`.
  An all-positive table gives `Derives.empty`. An unchanged cell needs
  no inference. A box reset before a split is a separate step with the
  zero table and `Available.zero`, since the old endpoints are in the box.
  [Crossings](formal/Crossings.lean) proves the implications from
  the absolute-value check and the scores, taking the minimum before
  subtracting the curvature penalty in each direction.
* **Marks.** `marks` uses [Possible](formal/Carriers.lean). A missing mark
  gives `Derives.missing`. Insert a tag-only step on computing singletons,
  retaining the particular arc (upper or lower) that justified a circle
  bit. These tags can be carried through the sweep even if later rounding
  expands a cell. They can be discarded before recomputing singleton
  lists. Both operations satisfy `TagsOK`.
* **Steps.** Each unary reduction uses [Available](formal/Unary.lean).
  In `clip_pair`, the two tables come from the *same* state. Their
  [PairTest](formal/PairBound.lean) flags are false for the first and
  true for the second. Use one [Batch](formal/Derivation.lean) for both.
  If either table is all positive, use it in the pre-state instead.
  Skipped tests and iteration limits add no inference. A split uses
  `Derives.fork` with row xₖ−m and its negative and requires both proofs.
* **Dual.** At each corner the offset chosen as the maximum in §5
  satisfies [OneRow or TwoRow](formal/BoxRows.lean) by construction,
  regardless of how the slopes were chosen. The coordinates of
  [Dual](formal/Farkas.lean) are indexed by a site and a bit. The signed
  sum of the negative entries is the right side of its strict test.
* **Local match.** Insert the north anchor and, in a 20-target list,
  also the east anchor, at the slots recorded in `TemplateData`.
  The used-bit mask exhibits an injection assigning all 22 core slots;
  assign the one remaining label to the last slot. This gives the
  permutation in [LocalLeaf](formal/Matching.lean). The same reflection
  bit is used throughout the list. Greedy matching need not find every
  possible match; only a successful injection can close the branch.
  [LeafRows](formal/LeafRows.lean) proves the offset and injection steps.

View the currently processed state as the top of the pending stack.
Each change of polygons or marks is a replace action, including any
box reset common to the two split children. A split replaces the top by
the lower child followed by the upper one. Only a justified leaf pops
the top without replacement. Thus `Tree.Run` goes from a singleton
stack to the empty list. The proof of `Tree.run_root` transports
solvability backwards along this trace. The stream proof covers the
first rank of each residue and each successive rank below 1,184,040.
Neither a count of instructions nor a trace of only some paths can
stand in for this check.
