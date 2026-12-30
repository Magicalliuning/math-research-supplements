# From a conditional norm bound to a purity bound in every dimension

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean proof and checks. The setting is motivated by the conditional tests in [a22886, Sections 4 and 5](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex), [the Gurvits–Barnum ball](https://arxiv.org/abs/quant-ph/0204159) and the [RoaminS formalization of an extension for absolutely PPT states](https://github.com/RoaminS/oqp15-separability-spectrum-lean4/tree/adb9eb35b73ed97aa45f2158b6495ff09cd5baf9). No priority claim is made.

[ConditionalBall.lean](ConditionalBall.lean) works in arbitrary finite complex dimension n. Let X and C be trace-one Hermitian matrices, z a unit vector, P = zz† and Cz = 0. Write ⟨A,B⟩ for the real part of Tr(AB). Put L = (n−1)κ−1 and Y = C + κP + LX − κI. Then

    ⟨Y,Y⟩ = ⟨C,C⟩ − κ + L (L⟨X,X⟩ − κ) + 2L(κ⟨X,P⟩ + ⟨X,C⟩).

If L > 0, ⟨C,C⟩ ≤ κ and L⟨X,X⟩ ≤ κ, it follows that κ⟨X,P⟩ + ⟨X,C⟩ ≥ 0. No tensor-product structure or positivity of C is required. For κ positive this gives the [weak test](../weak-projection/README.md) at slope 1/κ whenever the bound on C holds throughout the conditional class.

For dimension nine and κ = 12 the tested purity can reach 12/95. The theorem `qutrit` retains the conditional norm hypothesis. This does **not** assert absolute separability of every APPT state below that threshold. Establishing the norm bound at appropriate vectors and handling the other eigenvalue ranges are separate tasks.

Run `bash replay.sh` in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. See [verification.txt](verification.txt) for author checks.
