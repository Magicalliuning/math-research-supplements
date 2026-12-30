# Joint constraints on a separating price list and a residual bound

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with mathematical derivation, Lean proof and verification. This joins the [exact scalar model](../residual-model) with [the joint price threshold](../amplified-wedge). Mathematical antecedents include [a22886, Section 5](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex) and [Yi Yu, E4](https://zenodo.org/records/25777180). No priority claim.

Take a real trace-one list w with squared norm P≤1. Let M=w₉. Suppose its negative prefix sums fail the joint APPT price test. If P−M²≤k(1−M)² and k≤11, [AxisGate.lean](AxisGate.lean) proves

    (97/96) M + (1−M)/8 < k(1−M).

For 0<g≤√2 assume the upper bound above with k=κ(g), the scalar model optimum. This gives the following simultaneous implications.

| Ratio interval | Necessary restriction |
| --- | --- |
| [.516,.618] | M < 9348/11773 |
| [.462,.723] | M < 2076/2561 |
| [.420,.815] | M < 11532/13957 |
| [.274,√2] | M < 4116/4601 |
| [.250,√2] | M < 951/1048 |

For M≥4116/4601 the proof also gives g<.274 and (15M−7)p(1−p)<4(1−M), where p=1/(1+g²). The zero-ratio limit is included. A matrix application must connect g to the same witness and prove the residual estimate. These scalar implications do not assert such a connection.

In a full checkout run `bash replay.sh` here with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with dependencies on LEAN_PATH. See [verification.txt](verification.txt).
