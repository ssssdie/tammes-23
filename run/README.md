# Exhaustive position check: recorded run

The main proof uses **c₊ = 0.7228469849**, an exact rational.
The templates are built at the algebraic optimum c★, not at c₊.
The [source and build instructions](../REPRODUCE.md) and
[integer rules](../TREE_FORMAT.md) are part of the same supplement.

## What the two logs establish

[generated.csv](generated.csv) is the C++ production inventory.
[replayed.csv](replayed.csv) is the independent Rust replay inventory,
including the initial half-plane, strict-turn and retained-crossing
checks. They agree after indexing by residue, including every per-file
placement count and maximum nonzero depth. Completion order is immaterial.
Neither log is an input to either verifier. A CSV comparison alone does
not check the geometric proof.

| Item | Primary run |
| --- | ---: |
| Residues, all present | 503 |
| Initial placements, lexicographic rank starting at zero | 1,184,040 |
| Roots surviving initial propagation | 1,074,581 |
| Splits | 224,575,219 |
| Leaves excluded by propagation | 197,942,820 |
| Leaves excluded by weighted integer rows | 27,810,858 |
| Leaves localized by templates | 5,581 |
| Instructions other than immediate contradiction | 252,391,658 |
| Total instructions | 450,334,478 |
| Maximum depth of a nonzero instruction, root at zero | 268 |
| Weighted rows in the dual leaves | 952,426,897 |
| Ranks with any local leaf | 126 |
| Uncompressed bytes | 8,102,296,672 |

Every split produces two children, giving 1,184,040 + 2 × 224,575,219
instructions. The byte count is four bytes per rank, one per instruction,
one extra count byte per dual and eight bytes per weighted row.

## Direct witnesses for all feasible ranks

[local-ranks.csv](local-ranks.csv) was extracted by parsing the whole
recorded forest. The two directly certified packings in Appendix C give
[123 distinct placements](../tables/placements.csv), all found in that
file. The other 3 ranks (311931, 382603, 1034463) have local leaves but cannot
contain a feasible tuple in the original mesh cells. For each template
and handedness at least one rounded target is farther than 3602 grid
units from every occupied cell. Outward rounding can enlarge a cell.
The argument for exactly 123 genuine ranks uses the full verified
forest, the direct witnesses and the additional distance check.

### A nonempty example

Rank **77301** belongs to stream 342 (modulo 503). Its four-byte rank
begins at byte offset 31,198, counting from zero. A fresh single-root
generation using the recorded compiler produced the same 34,842,387
bytes as that segment of the stream. The integer replay reported
304,634 nonzero actions, 125,332 dual leaves, one template leaf and
maximum nonzero depth 198. See [the single-rank check](../REPRODUCE.md#inspect-one-nonempty-placement)
for the witness and reproduction commands.

For a separate positive check, [follow.py](follow.py) reconstructs one
certified packing at each of the 123 feasible ranks. It follows the
corresponding [signed path](witness-paths.txt), checking containment after
every cell change and testing the final template with the actual labels.
These paths have 158 to 262 splits each, 25,157 in total. Reading only
these paths omits sibling subtrees. The complete replay above is what
checks those branches.

## Conditions and timings

The recorded machine ran 64-bit Windows, Intel Core i7-14700HX, 64 GB
RAM and CPython 3.12.10. C++20 production used Clang via Zig 0.14.1
with optimization. The verifier was built with rustc 1.88.0, edition
2021, optimization and **integer overflow checks enabled**. The
separate Rust implementation uses no third-party crates. In particular
it does not call the C++ optimizer or accept the producer's statistics.

Production took approximately 2.6 active wall-clock hours across two
sessions (98 streams retained at a pause, then 405 completed).
The enhanced replay used seven workers in three sessions. The first
two retained 41 and 327 newly completed files respectively (about
20 and 168 minutes, from the run records). The last 135 took
4296.9 seconds. Each restart reused only fully finished files
after checking the unchanged inputs, verifier and per-residue counts.
The final inventory was checked against all 503 production records
and the earlier baseline replay of the same forest. Active replay
time was about 4.3 hours, excluding the two pauses.
The [first](replay-1.txt), [second](replay-2.txt) and [final](replay-3.txt)
console records show the two interruptions and final pass. Progress
is printed only periodically; the next session's retained count is
the number of complete rows, not the last progress message. The
[Lean check](lean-check.txt) is separate. It does not consume these logs.
These are observations on a shared laptop, not benchmark estimates.
The original 503 streams were also archived locally (6,337,417,493
bytes in ZIP64) and compared after decompression. The large binary
streams are not in this repository; use the commands below to generate
a new forest.

## Reproducing the checks

From the supplement root, use a new directory and new log names for
any new run. The usual command is `python -B check.py --packing --jobs 8`.
If the recorded streams are already available, the following commands
also check their exact inventories. Do not overwrite the supplied evidence.

~~~sh
python -B run/audit.py
python -B check.py --packing --read trees --parts 503 --jobs 8 --log fresh.csv
python -B run/audit.py --replayed fresh.csv --scan trees --ranks fresh-ranks.csv
python -B certificate/witness.py --ranks fresh-ranks.csv
python -B run/follow.py --all --trees trees --save fresh-paths.txt
~~~

Here `trees` must be the directory containing the recorded
`tree-000000.bin` through `tree-000502.bin`, not their parent.
The first command compares the two supplied inventories. The second
performs the proof replay. The third checks the log against production,
parses the preorder grammar and tests all instruction and byte counts.
The fourth certifies the rank comparison. The fifth extracts the paths
and tests them against the direct constructions. Only the second command
checks the geometric validity of every exclusion.

If generating a new forest instead, run the following. Compiler and
floating-point choices can change the search tree and its counts.
Always compare inventories from the **same** forest.

~~~sh
python -B check.py --packing --generate my-trees --jobs 8 --parts 503 --log my-gen.csv
python -B check.py --packing --read my-trees --jobs 8 --parts 503 --log my-replay.csv
python -B run/audit.py --generated my-gen.csv --replayed my-replay.csv --scan my-trees
~~~
