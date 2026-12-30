# Exact equivalence of the restricted window and R2.H2

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

[Energy.lean](Energy.lean) and [Shear.lean](Shear.lean) prove the two Fourier steps of [the reduction](Reduction.lean). [Bridge.lean](Bridge.lean) then proves

$$\text{R2.H2}\iff\text{R2.H2.R1.H3}$$

using the bodies of the stated propositions. The left side is the parent compensation inequality. The right side only asks for compensation at the minimum-axis tests inside the smaller joint window. Neither side is proved in isolation.

For H2 of the new reduction let $Q$ be symmetric for the dot product over $\mathbb F_5$. Set $g(x)=\psi(x)\omega^{2(Qx)\cdot x}$ and $\phi(k)=\sum_x g(x)\omega^{k\cdot x}/5$. The proof first transfers the complex correlation through the Fourier transform. The quadratic phase changes its second label by $Qv$, since $-4=1$ in the field. Up to a unit scalar, the label $(u,v)$ for $\phi$ becomes $(v,Qv-u)$ for $\psi$. The character sums used here adapt the proofs of [@longvvy](https://github.com/lefttosolve2/open-math-agents/pull/388642).

The reverse direction uses just the scalar window. It implies $113/1625<c<137/1625$, $V<12/105625$, and $D-V>144/105625$, so the parent hypothesis applies. The forward reduction to the smaller problem in the sense of sufficiency uses the finite minimization, spread and both transform identities.

Run `bash replay.sh Energy Shear Bridge BridgeCheck` with Lean 4.33.1 and matching Mathlib. The last file checks all five theorems. The paper hypotheses and the pending submission are separate from this local kernel check.
