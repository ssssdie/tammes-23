# The Tammes problem for 23 points

[Geometric proof (PDF)](packing.pdf) · [Extended version (PDF)](tammes23.pdf) · [Reproduce the checks](REPRODUCE.md) · [中文说明](README.zh-CN.md)

**How large can 23 equal balls be if all of them touch a unit ball and their interiors do not overlap?** The proposed maximum radius is **0.59301280828395698476…** in units of the central radius. Equivalently, the largest possible minimum angle between 23 directions in three dimensions is **43.7099642052625509948…°**.

A packing attaining this value was known. The claim here is a **global upper bound and classification of every equality case**. This is an unsigned computer-assisted proof candidate, open for independent review.

![View toward the movable site 22 and the magnified triangular region of all its positions. The three corner labels are the pairs of supporting core sites.](figures/chamber.png)

*The 22-point core is rigid. The last point, shown in red, can move by up to 56.62 arcseconds. The point p maximizes its distance to the nearest core site. In the magnified view a point in the interior makes no additional contacts, a point on an open side makes one and a corner makes two. These give 1 + 3 + 3 = 7 nonisomorphic contact graphs.*

This would answer [Musin and Tarasov's Question 2 (§6)](https://arxiv.org/pdf/1410.0744#page=13) negatively for 23 points. Their “maximal” graph means a graph of a configuration attaining the best separation. Even restricting to the **most contacts** leaves three different graphs.

## Start with the geometric proof

[The short paper](packing.pdf) ([TeX](packing.tex)) contains the complete geometric argument. Its starting coordinates are printed in Table 1. [The extended version](tammes23.pdf) ([TeX](tammes23.tex)) is the same study with arithmetic, sharp stability, topology and other results. It is not a second independent proof of the global search.

For the exact value, let c★ be the unique root in (0.722, 0.723) of the [degree-588 polynomial](certificate/data/P.txt) (coefficients in ascending order). Put s = √((1 − c★)/2). The radius is s/(1 − s). The short paper defines the same c★ by a system of 67 equations, so checking the geometric proof does not require high-degree elimination.

1. **Construct the core.** A rational contraction isolates an exact solution near the given decimals. A reflection supplies the missing contact. A one-sided rigidity estimate forbids a whole interval of distances from this core.
2. **Reduce all possible competitors.** Allow a maximum cosine of `0.7228469849`, slightly larger than c★ ≈ 0.7228469848684. Each connected component has a representative with enough contacts to normalize two points and put the other 21 in a truncated disk. No contact of the proposed optimum is assumed.
3. **Locate those representatives.** The disk is covered by 28 cells of capacity one. The C++ generator subdivides the 1,184,040 possible placements. A separate Rust implementation checks the resulting proof trees by integer inequalities. Connectedness brings the entire component inside the rigidity barrier.

## Reproduce the result

From the repository root, try these two checks with Python 3.12 and assertions enabled. Both use only the standard library.

~~~sh
python -B check.py --packing --quick
python -B run/follow.py
~~~

The first checks the geometric inputs and angular decimals. The second follows a certified packing through **198 splits** of [one real example](REPRODUCE.md#inspect-one-nonempty-placement), checking that no cut loses it. Neither checks all branches.

For the **global bound**, install `rustc` and a C++20 compiler supporting signed 128-bit integers (`g++`, `clang++` or `zig c++`). The driver builds both executables. Test the verifier first, then generate and replay the full forest:

~~~sh
python -B check.py --smoke
python -B check.py --packing --jobs 8
~~~

The full run takes hours. Lower `--jobs` on a shared machine. Each stream is removed after verification. No download of the original 8.1 GB forest is required. For saved trees, alternative builds, the extended checks and table exports, see the [reproduction guide](REPRODUCE.md).

### What was checked

| Evidence | Scope |
| --- | --- |
| [Run record](run/README.md) · [generator](certificate/cover_search.cpp) · [verifier](certificate/replay.rs) | All 1,184,040 initial placements in 503 streams passed the enhanced integer replay. The 450,334,478 instructions and all per-stream counts agreed with production. |
| [Lean 4](formal/README.md) · [build record](run/lean-check.txt) | 103 modules, 799 audited theorems. The construction, seven graph types and separation of the exhibited components do not assume search results. |
| [Integer rules and their implementation](TREE_FORMAT.md#8-reading-an-accepted-stream-as-an-integer-derivation) | The global Lean theorem [`Chamber.solution`](formal/Count.lean) has one discrete premise, [`Tree.Forest`](formal/Forest.lean). [`Tree.replay_forest`](formal/ReplayStack.lean) derives it from complete integer traces. The Rust implementation, file reading and execution on the full forest are outside Lean. |

The CSV logs describe the run; they cannot replace the replay. The separate programs were developed in the same project. An independent implementation or review of the integer rules would be particularly valuable.

## Further results

- [Prescribed radii and volume](radii.pdf) ([TeX](radii.tex)). For nearly equal radii, which ball belongs at which site? The stated uniform assignment applies when the log ratio of the largest to the smallest radius is at most 9 × 10⁻¹¹.
- [Steep repulsions, selection and analytic independence](selection.pdf) ([TeX](selection.tex)). Which optimum is selected by Riesz energy, Gaussian energy and decoding error? The manuscript also studies classifier and feature vectors.

Both companion manuscripts use the equal-ball result. Their additional analytic arguments are not part of the Lean development.

## Review and provenance

The starting point is the construction of [Tarnai and Gáspár (1991)](https://doi.org/10.1098/rspa.1991.0046). Compare [Cohn's spherical-code table](https://spherical-codes.org/code/3/23) and the [bounds recorded for T(23)](https://leapsinbounds.org/constants/tammes-23/). The papers distinguish earlier numerical work from the proposed proof.

The human brief was to select and investigate a 23-ball problem. OpenAI Codex (session model `gpt-6.3-astra`) selected the problem, searched the literature, developed the mathematics and software, ran the checks, produced the figures and drafted the manuscripts. See each paper's Methodology statement. There has been no peer review.

For a mathematical objection, please give the manuscript, section and step at issue. For a reproduction failure, please include the command, operating system, compiler versions and the first failing residue or rank, if available.
