# Reproducible step files for the one-sided reduction

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6), including previous Green and capacity work developed with Antigravity (Gemini). Apache-2.0.

The [reduction](AscentReduction.lean.in) is the exact file of [batch PR 408996](https://github.com/lefttosolve2/open-math-agents/pull/408996), on the four-equal-color branch of A402155. The [main equivalence](OneSided.md) is independently available in modular form. The two prepared step files prove the arbitrary-window angular comparison (H1) and bounded signed averages with bounded steps (H2). **The ascent exclusion H3 remains open.**

For reproducible standalone Lean inputs, start from this directory in a clean checkout. Generate WorkCheck.lean as in [README.md](README.md) and the short height assembly with `python3 geometry.py Envelope.lean`. Then run `python3 build_ascent.py`. It assembles the relevant lemmas with their credits, checks both hashes and writes the two proof files without changing any other output. They require the parent reduction in its own upstream module. The scripts contain no submission action.

[AscentSteps.txt](AscentSteps.txt) lists hashes and the results of the independent Lean checks against the exact parent chain, with the upstream `oma_guard` and static lint. The two child proofs must wait for the reduction to reach main before filing. A local guard result does not imply platform acceptance.
