# Computations and finite certificates

[中文](computations.zh.md) · [Contents](index.en.md) · [Catalogue](library.en.md) · [Lean scope](lean.en.md) · [Programs and data](../computations)

The archive separates explicit graph data, finite case checks, and search programs. The 85 commands below were replayed from the public files. They are a selection. A verified example gives an upper bound, a closed search excludes a stated set of cases, and a search that runs out of time gives no exclusion. The linked arguments explain why the finite cases suffice when a claim covers graphs of unbounded order.

## Replaying the selected checks

Start at the repository root with Python 3 and Node.js on the search path. The replay was tested with Python 3.13.5 and Node.js 24.18.0. The selected suites need no third-party Python modules or JavaScript packages. Leave Python assertions enabled. The [runner](../computations/replay.py) resolves inputs relative to its own directory and runs subprocesses in sequence. It stops at the first nonzero exit. Use one suite for a shorter check.

~~~sh
python -B computations/replay.py --list
python -B computations/replay.py constructions
python -B computations/replay.py all
~~~

| Suite | Commands | Selected observations and limits |
| --- | ---: | --- |
| `blocks` | 11 | Pentagon returns, 50 triangle cases, 11,040 mixed gluings, hexagon patch counts $1,26,12,0$, 297 small-theta chain gluings, and rooted and unrooted [five-port kernels](notes/eg64-five-port-good-transitions.en.md). [Short cycle arguments](chapters/short-cycles.en.md) · [Theta factors](chapters/factors.en.md) |
| `constructions` | 6 | The three explicit graphs below and a mod-two obstruction for a different base. [Bounds](chapters/constructions.en.md) |
| `covers` | 2 | Check 18 abelian certificate files and six nilpotent theta files. These are fixed inputs to the covering arguments. [Covers and monodromy](chapters/symmetry.en.md) |
| `monodromy` | 6 | Two class-two checks agree on 3,817 subgroups. For distinct class-three labels, the first pass leaves 178 of 31,127 lattices and the next resolves all 6,165 marked classes. The repeated-label branch has separate checks. Use `covers` for the abelian certificates. [Statement and reductions](notes/eg64-class-three-matching-monodromy.en.md) |
| `planar` | 5 | Weighted plane graphs, triangle configurations at a degree-six vertex, and the diameter-four **triangle branch** certificate with 20,932 states and 21,781 surviving child checks. [Planar theorem](notes/eg64-six-hub-theorem.zh.md) · [Diameter](notes/diameter-cycles.en.md) |
| `cactus` | 10 | Two types of marks, recursive cactus records, terminal cycles and finite restrictions on theta cores. The main check gives seven rooted cycle records, ten bridge records and fourteen exceptional site records. The branch-depth parity counts for unordered triples are 2,268, 1,162 and 0. [Cactus argument](notes/eg64-dec10-two-mark-all-cacti.en.md) · [Independent checks](notes/eg64-dec10-recursive-cactus-audit.en.md) |
| `chords` | 19 | Chord span densities and equality cases, a twelve-leaf test, projection checks and local squares. The span computation uses 80 cases and 9,276 transitions. Further checks cover [two sharp window sizes](notes/eg64-hamiltonian-chord-spans.en.md) and [568 layer profiles up to order 26](notes/eg64-hamiltonian-short-chord-density.zh.md). Python and Node.js independently check each of the [four projection cases](notes/eg64-dec10-projection.en.md). [Later results](chapters/latest.en.md) |
| `shores` | 6 | Independent tests of short two-terminal shores, radius-two shortcuts and leaf factors. The unrestricted diameter-four C search is separate below. [Two-terminal shores](notes/eg64-dec10-compact-shore.en.md) |
| `local` | 3 | All 263 reachable states for [leaf block spectra](notes/eg64-cut-vertex-leaf-spectra.en.md), matchings on [two open paths](notes/eg64-cycle-permutation-rung-obstruction.en.md) of up to 20 vertices each, and three sharp windows with three examples for [tripods](notes/eg64-cycle-tripod-shapes.en.md). |
| `further` | 17 | A marked-graph check through order 12, short terminal ears through 11, a 451-state pathwidth recurrence, a two-span window ending at 28, and further small cases. [Path expansions](notes/eg64-cubic-path-expansions.en.md) compare two exact calculations at all lengths for three inputs. [Matching results](chapters/matchings.en.md) |

In the [pentagon cluster check](../computations/verify_pentagon_clusters.py) a single return can fail only at lengths 2 through 6. No pair of exits makes all three candidate cycles fail. [N393 (Chinese)](notes/pentagon-cluster-reset.zh.md) and [Lean entry 04](fidelity.en.md#f04) use B on an ordinary pentagon $P$ only at phase 2 and reset the phase to 0 after $T$ or $K$. A separate run of the [AAAB checker](../computations/verify_pentagon_cluster_returns.py) advances the phase by position throughout and uses B on $P$ at phase 3. It leaves two labeled exceptions that are reflections of the same suffix. That version still needs the longest-path rerouting argument at the top of the script.

For the [compressed odd-theta test](../computations/verify_dec10_short_theta_compressed.py), 52 of 156 allowed length classes contain a power cycle, while 104 fail the tested depth assignments. These counts apply to the encoded conditions. Extending the compression to every attached tree of a general rank-two core requires a separate argument. [Scope of the short-theta analysis](notes/eg64-dec10-short-theta.en.md)

A separate [height check for attached trees](notes/eg64-dec10-odd-theta-branches.en.md) assumes the long-arm reduction. Up to height 30 the 14,119 candidate arm words give 6,001 compatible unordered pairs and no pairwise compatible triple. This yields necessary height and order bounds. Arbitrary heights remain open.

## Three cubic graphs

Here $f(k)$ minimizes the order of a cubic graph avoiding $4,8,\ldots,2^k$. The files give **$f(5)\le370$ and $f(6)\le8862$**. The argument for optimality at 370 is restricted to a specified base and a specified replacement library. [Fixed-base proof](notes/tutte-optimum.zh.md)

| Order | Edges | Excluded powers | First power | Primary input |
| ---: | ---: | --- | ---: | --- |
| 370 | 555 | 4, 8, 16, 32 | 64 | [Edge list](../computations/erdos64_370_edges.txt) · [Lean witness](../lean/Erdos64/Witness370.lean) |
| 9,076 | 13,614 | 4, 8, 16, 32, 64 | 128 | [620-vertex base](../computations/k3_g15_n620.g6) · [Choices](../computations/k3_g15_n620.choices) |
| 8,862 | 13,293 | 4, 8, 16, 32, 64 | 128 | [610-vertex base](../computations/splice-f6-ranked.g6) · [Choices](../computations/splice-f6-ranked.choices) |

The [370-vertex checker](../computations/verify_erdos64_370.py) reconstructs the graph, compares it with the distributed edge list and checks forbidden lengths. The explicit 64-cycle alone proves existence at 64. For the two larger graphs [direct verification](../computations/verify_f6.py) tests the expanded graph, its blocks and short alternatives to external edges. Separate programs enumerate base cycles and attainable lengths. Each crossed piece has only three outgoing edges, so a simple cycle uses exactly two and projects to a simple base cycle. Each step contributes at least three, so 21 base edges suffice for the exclusion through 64. For [9,076](../computations/crosscheck_9076.py) the check counts 100,037 base cycles, and for [8,862](../computations/crosscheck_splice_f6.py) it counts 101,634. Both return minimum crossing length 65 and an expansion to length 128.

The 620-vertex base is from [House of Graphs](https://houseofgraphs.org/data/cages/k3_g15_n620.g6), SHA-256 `717228022c6efc0eb8a332e2ead749c7e2cc97ba56bcd9d4b02239d914b7540f`. The 9,076-vertex graph uses 592 pieces of order fifteen and 28 of order seven. Starting from the [orientation](../computations/k3_g15_n620.orientation), [greedy shrinking](../computations/shrink_f6.py) reproduces all 620 choices. The [splice construction](notes/f6-splice.zh.md) removes five adjacent pairs of base vertices and changes eight more pieces. The final graph uses 574 pieces of order fifteen and 36 of order seven. Use a separate copy of the inputs for searches and regeneration. They can overwrite output files with the same name. The replay above only checks the existing data.

## Two independent native runs

The [two-terminal diameter-four argument](notes/eg64-dec10-native-shore-d4.en.md) uses a **real** graph $H$ and measures distances in $H+st$. The added edge cannot be used to certify a cycle in $H$. Compile the [C program](../computations/verify_dec10_d4.c) in the computations directory with GCC and ordinary development headers. The second argument is the per-run time limit in seconds.

~~~sh
cd computations
gcc -O3 -std=c11 verify_dec10_d4.c -o shore4
for k in 1 2 3 4 5 6 7 8; do ./shore4 "$k" 3600 4 || break; done
~~~

All eight full roots returned `CLOSED` with no real degree cap. In increasing terminal distance the node counts were 2,130,915, 2,635,229, 4,656,475, 11,642,952, 2,218,417, 752,508, 48,940 and 1,016. The total is **24,086,452 search nodes**. The largest state had 35 vertices. This is an observed search size. The theorem imposes no host order bound. A capacity limit, timeout or completion candidate produces `UNDECIDED`.

The [independent JavaScript checker](../computations/crosscheck_dec10_compact_shore_d4.mjs) closed all eight distances both with real degrees capped at three and without that cap. With no cap it visited 1,549,214, 2,024,979, 3,712,286, 9,319,555, 1,845,278, 609,469, 44,118 and 981 states in increasing order of terminal distance, **19,105,880 states** in total. This implementation skips some previously closed states. These PowerShell commands run from `computations` separately from the routine replay. The default state limit per run is 4,000,000. Reaching any limit gives no closure.

~~~powershell
$env:EG64_REAL_MAX_DEGREE=3
node crosscheck_dec10_compact_shore_d4.mjs 240 1 2 3 4 5 6 7 8
$env:EG64_REAL_MAX_DEGREE=0
$env:EG64_MAX_STATES=24000000
node crosscheck_dec10_compact_shore_d4.mjs 12600 1 2 3 4 5 6 7 8
~~~

Separately the [nauty cross-check](../computations/crosscheck_dec10_max_orbits_nauty.c) uses [nauty 2.9.3](https://users.cecs.anu.edu.au/~bdm/nauty/). Copy the C file to a configured nauty source directory, follow its header and use `./gengfd -cf N` without `-u` for each order 2 through 15. The connected unlabeled graphs avoiding 4- and 8-cycles at orders 13, 14 and 15 numbered 179,430, 797,282 and 3,636,897 respectively. There were no feasible markings at any tested order. [Marking rules and implications](notes/eg64-dec10-largest-orbits.en.md)

## 27 additional checks

Each program below ran successfully outside the 85 commands above. From `computations` run `python -B -E -X utf8 verify_abelian_rectangles.py`, substituting any filename in the table. None takes positional arguments for these checks. The first program tested 12,600 overlapping cycle pairs in $K_6$. The matching check `verify_two_span_cycle_matching.py` covered 400 templates. The corresponding notes specify the assumptions and scope of each calculation.

<details><summary>View all 27 programs by topic</summary>

| Topic | Files |
| --- | --- |
| Covers and groups | [`verify_abelian_rectangles.py`](../computations/verify_abelian_rectangles.py) · [`verify_cap_lifts.py`](../computations/verify_cap_lifts.py) · [`check_split_27.py`](../computations/check_split_27.py) · [`verify_prime_affine_covers.py`](../computations/verify_prime_affine_covers.py) |
| Pentagons and polygon factors | [`verify_pentagon_cluster_turns.py`](../computations/verify_pentagon_cluster_turns.py) · [`verify_pentagon_cluster_returns.py`](../computations/verify_pentagon_cluster_returns.py) · [`verify_pentagon_cluster_singleton.py`](../computations/verify_pentagon_cluster_singleton.py) · [`heptagon_factor_turns.py`](../computations/heptagon_factor_turns.py) · [`polygon_factor_returns.py`](../computations/polygon_factor_returns.py) |
| Ports and small cuts | [`verify_defect_thirteen_boundary.py`](../computations/verify_defect_thirteen_boundary.py) · [`verify_defect_thirteen_ports.py`](../computations/verify_defect_thirteen_ports.py) · [`eg64_three_cut_odd_core_verify.py`](../computations/eg64_three_cut_odd_core_verify.py) · [`eg64_six_port_crosscheck.py`](../computations/eg64_six_port_crosscheck.py) |
| Faces, hexagons and weighted graphs | [`eg64_288_verify.py`](../computations/eg64_288_verify.py) · [`facial_patch.py`](../computations/facial_patch.py) · [`verify_hex_patch.py`](../computations/verify_hex_patch.py) · [`verify_hex_patch_odd_pair.py`](../computations/verify_hex_patch_odd_pair.py) · [`verify_hexagon_edge_defects.py`](../computations/verify_hexagon_edge_defects.py) |
| Matchings and chord spans | [`verify-two-spans.py`](../computations/verify-two-spans.py) · [`verify_low_multiplicity_chords.py`](../computations/verify_low_multiplicity_chords.py) · [`verify_matching_period_width.py`](../computations/verify_matching_period_width.py) · [`verify_two_span_cycle_matching.py`](../computations/verify_two_span_cycle_matching.py) |
| Circumference, packing and spectral bounds | [`foundry-circumference.py`](../computations/foundry-circumference.py) · [`verify_feedback_six.py`](../computations/verify_feedback_six.py) · [`verify_local_walk_obstruction.py`](../computations/verify_local_walk_obstruction.py) · [`verify_short_rank_four.py`](../computations/verify_short_rank_four.py) · [`verify_spectral_deletion.py`](../computations/verify_spectral_deletion.py) |

</details>

## Two independent checks of terminal paths

Let $H$ be finite and simple. The two distinct terminals $s,t$ have degree at least two and all other vertices have degree at least three. Suppose $H+st$ is 2-connected and $H$ contains no cycle of length 4, 8 or 16. The [ear reduction (Chinese)](notes/eg64-long-terminal-paths-in-two-ended-networks.zh.md) and [extended checks](notes/eg64-dec10-external.en.md) imply a simple $s,t$-path of length at least 16, with no diameter bound. Run the following separately from the 85 commands above, starting in `computations`. The [first checker](../computations/verify_dec10_terminal_ears.mjs) enumerates disjoint legs. The [second](../computations/crosscheck_short_terminal_ears.mjs) tests terminal paths directly after an ear is added.

~~~sh
node verify_dec10_terminal_ears.mjs 12 13 14 15
node crosscheck_short_terminal_ears.mjs 15
~~~

Once the direct test finds an overlong path, it skips longer ears between the same two vertices. The old graph had no such path, so the witness traverses the entire new ear. Substituting a longer ear preserves this violation. The state and leaf counts agree for each maximum length from 12 through 15. The direct run can take several hours and can be split. Use `node crosscheck_short_terminal_ears.mjs 15 15` for the last case alone, which visits 284,444 states and 155,305 leaves. This gives no exclusion for maximum length 16.

## Other programs

The [directory](../computations) includes additional search and verification code outside the selected suites. Use each linked note for arguments and parameter ranges. Some standalone programs write data, use additional software such as `z3-solver`, C++, C# or [plantri](https://users.cecs.anu.edu.au/~bdm/plantri/), or rely on external catalogues. In commands from a note, start in `computations` unless another directory is specified. Enumeration logs, executables and external paper files are omitted. [Separate Lean dependency checks](declarations.en.md)
