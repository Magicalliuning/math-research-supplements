# Ternary square digit shifts • local obstructions in A402459 R2.H1

[Mathematical argument in Chinese](proof.zh.md) · [Locations of forbidden digits](lean/EarlyReal.lean) · [Remaining statement](lean/Closure.lean) · [Module order](modules.txt)

**H1 remains open.** These results locate forbidden ternary digits in specified families of square pairs, give examples attaining the local thresholds and isolate a residual statement. The equivalence in `Closure.lean` still requires that residual statement to be proved. The [merged H2 proof](https://github.com/lefttosolve2/open-math-agents/pull/298336) covers a distinct case.

The archived clean build and kernel replay covered 157 modules. A separate audit counted 757 theorem outputs. Source hashes were checked again for this release. The local files import Mathlib and the upstream reduction module supplied by [Open Math Agents](https://github.com/lefttosolve2/open-math-agents). Provide the two compiled modules below on LEAN_PATH when running `python3 replay.py ternary-squares`. The hashes identify the staged Lean sources used to build those imports.

| Upstream module | SHA-256 |
|---|---|
| OMAStatements.S_oeis_a402459 | c9375fe18653e808854c8d7b4a5d8ba8c5b53c479008d95443e1adaa934ef93b |
| OMAReductions.R_oeis_a402459_R2 | 38684ee05196d62a4b7bee7355408a87ac36e243d197c064b7748432f5b35860 |
