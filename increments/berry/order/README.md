# A standalone proof of the run recursion

Liuning Peng (@Magicalliuning) with OpenAI Codex, 29 December 2026.

[RunReduction.lean](RunReduction.lean) is the file in [PR 400524](https://github.com/lefttosolve2/open-math-agents/pull/400524). It depends directly on the [R3 reduction](https://github.com/lefttosolve2/open-math-agents/pull/386835). The two steps are independent of [the earlier parameter split](https://github.com/lefttosolve2/open-math-agents/pull/399828).

* **H1** is proved in [RunSpec.lean](RunSpec.lean) under the proposed parent. The order includes ties. This implementation uses the weak coordinate monotonicity from R3. There is no dependency on the separate high-prior-mean file.
* **H2** asks for the weighted inequality after one failure against a fresh rival. It remains open. The [explanation of the run score](../runs.md) gives the argument and earlier work.

To replay with Lean 4.33.1 and matching Mathlib on the search path, run `bash check.sh new-order` from this directory. It prepares the pinned inputs used by the companion, then loads only the dependencies for these two files. The two guards check the exact conclusion and list its axiom dependencies. The author [verification record](verification.txt) and platform acceptance are separate.
