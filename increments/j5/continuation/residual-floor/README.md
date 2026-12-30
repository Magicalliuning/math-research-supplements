# A limit on the elementary scalar comparison

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the derivation, Lean implementation and verification. The inequality inputs come from [a22886, Section 5](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). The stronger conditional test in Section 4 uses additional constraints. No priority claim.

[ResidualFloor.lean](ResidualFloor.lean) proves a lower bound for **every** ratio 0<g≤√2 in the [elementary scalar model](../residual-model). Any admissible constant is strictly greater than 3.9195897. At g=.55957 the constant 3.9195898 works. All displayed decimals are exact rationals.

The lower bound uses the same nonnegative trace split (.40187,.59813) for every ratio. Replace the reciprocal, squared reciprocal and cube by tangent lower bounds at .55957. The remaining quadratic exceeds the claimed threshold by an explicit positive sum of squares and a positive constant.

In particular the 3.68 conditional estimate cannot follow from the elementary scalar model alone at any such ratio. This is a limitation of the relaxation. It does not refute the conditional matrix bound or supply a quantum counterexample.

Run `bash replay.sh` here in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with its dependencies on LEAN_PATH. See [verification.txt](verification.txt).
