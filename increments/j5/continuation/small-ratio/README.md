# An elementary residual estimate near a product direction

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the derivation and Lean verification. The scalar block inequalities are motivated by [a22886, Section 5](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex) and the preceding [quartic bounds](../quartic-bootstrap). No priority claim.

[SmallResidual.lean](SmallResidual.lean) proves two scalar implications. Under the nonnegativity and block estimates explicitly listed in `small`, the range 0≤g≤1/4 gives g²K ≤ (2/3)T². The proof completes squares without enumerating a grid. In `force_near`, take .999≤P≤1, .92<L≤1, g²(P−L²)≤(2/3)(1−L)² and F≤2 quartic(L). If lower4(z,P)≤F for every z in [1/2,L−1.21g²], then L>.996. The definitions of quartic and lower4 are in [QuarticBootstrap.lean](../quartic-bootstrap/QuarticBootstrap.lean).

These conclusions require their stated inputs. An operator application must prove the block estimates and the fourth moment hypotheses on the same instance. This package does not assert the quantum implication.

Use `bash replay.sh` here in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with dependencies on LEAN_PATH. See [verification.txt](verification.txt).
