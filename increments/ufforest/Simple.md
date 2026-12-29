# Simple realizations and the original sign

Liuning Peng (@Magicalliuning), 29 December 2026 UTC. Developed and formalized with OpenAI Codex (GPT-6). Apache-2.0. This is a reduction of an open conjecture. It supplies neither a proof of the remaining inequality nor a counterexample.

## Turning each test into a simple graph

[The nineteen-test criterion](Nineteen.md) allows repeated labelled contacts. For each occurrence of a contact xy, use three two-edge x–y paths with private internal vertices. In a single path three choices do not connect x to y and one does. Among the three paths at most one can be complete. Consequently 27 choices act like deletion and another 27 like contraction if the latter is allowed. An illegal contraction contributes nothing. The counts after any further forced probes are multiplied by 27 per replaced contact. The slack is multiplied by the square of that factor.

[PathLink.lean](PathLink.lean) proves the one-path identity. [Bundles.lean](Bundles.lean) proves the factor for one contact. [Wires.lean](Wires.lean) gives the simultaneous construction for any number of contacts. [WireTests.lean](WireTests.lean) shows that for the nineteen tests at most twelve new vertices suffice. If the original list including its marks is simple, the tested graphs remain simple. The theorem simplePanel makes equality of the nineteen resulting slacks equivalent to equality under all labelled extensions through that boundary.

## Equivalent sign criterion

[Attained.lean](Attained.lean) states AllForests with the original finite simple graph quantifiers and the original numForests function. Its theorem root_iff proves the following equivalence.

* Every pair of distinct edges of every finite simple graph satisfies the uniform forest inequality.
* Every attained 12-tuple c satisfies c₁₀ c₉ ≥ c₃ c₁₁, with zero-based indices.

Attainment requires an actual finite, loopless, duplicate-free labelled edge list together with the two unused marks on four distinct vertices. Disconnected inputs and arbitrary interior components are permitted. If X denotes the [fourteen observations](Four.md), the exact identity is

    c₁₀ c₉ − c₃ c₁₁ = X₁₃² (X₁X₆ − X₀X₁₁).

Here X₁₃ is positive because the spanning-tree probe on four distinct terminals works at least on the empty background. The proof uses both directions of the edge-subset count conversion in [Translate.lean](Translate.lean). Incident pairs use the [proved root comparison](Roots.md). The theorem sameCycle in [PinGoal.lean](PinGoal.lean) also targets the original common-cycle blocked-count step directly. The set of attained tuples still needs to be controlled. In particular these results do not claim that arbitrary tuples passing a list of necessary tests are attained.

## Sources and replay

See the [Open Problem Garden question](https://www.openproblemgarden.org/op/negative_association_in_uniform_forests), [the upstream incident/disjoint split](https://github.com/lefttosolve2/open-math-agents/pull/287233), [Purbhoo](https://arxiv.org/abs/2612.21051), and the [compatibility matrix method of Mannens and Nederlof](https://doi.org/10.4230/LIPIcs.ESA.2023.82). The individual series and parallel rules are standard. See also the [Bado manuscript](https://github.com/Hokma-edtech/correlation-negative-conjecture/blob/fe2fa5f17aab40e574c6bcdd9bc34e37cec9451d/Submission.tex) and [the problem brief](https://lefttosolve.com/p/opg-negative-association-in-uniform-forests/agent.txt). No claim of priority for the underlying transformations is made.

Use Lean 4.33.1, matching Mathlib on LEAN_PATH and the revision in [README.md](README.md). Run `python3 replay_simple.py /path/to/open-math-agents`. The unproved original declaration is removed. The proof rebuilds from the definitions. [SimpleAudit.lean](SimpleAudit.lean) requests the kernel axiom reports.
