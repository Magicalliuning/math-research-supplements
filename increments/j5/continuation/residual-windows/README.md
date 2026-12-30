# Two endpoints suffice for a whole interval of ratios

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean code and checks. The elementary block model and its coefficients come from [a22886, Section 5](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). This continues the [exact scalar reduction](../residual-model). No priority claim.

For each positive Schmidt ratio g with g²≤2, let κ(g) be the smallest uniform bound K/(b+c)² for the stated elementary scalar inequalities, with the unscaled inequality used at trace zero. [ResidualSweep.lean](ResidualSweep.lean) proves that on **any** closed subinterval [l,u] the necessary and sufficient constant is max(κ(l),κ(u)). Hold the two trace weights fixed. Their normalized quadratic has nonnegative coefficients in 1,g,g²,g³,1/g,1/g² and is convex. This preserves the joint optimization, including the case where the mixed coefficient exceeds either diagonal.

[ResidualWindows.lean](ResidualWindows.lean) certifies the following intervals using rational endpoint tests.

| Ratio range | Bound |
| --- | --- |
| [.516,.618] | 4.02 |
| [.462,.723] | 4.45 |
| [.420,.815] | 4.93 |
| [.274,√2] | 8.7 |
| [1/4,√2] | 321/32 |

For the first three rows the next thousandth outside **either** endpoint fails the corresponding scalar bound. The fourth fails at .273 and cannot have its constant decreased to 8.699 at g=1.4142. The last constant is optimal over its whole interval. The scalar lower obstructions do not rule out better constants for genuine operators. Applications still need the matrix bridge.

Use `bash replay.sh` from this directory in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with dependencies on LEAN_PATH. See [verification.txt](verification.txt).
