# A conditional reduction of two-ququint R2.H2

Liuning Peng (@Magicalliuning), with OpenAI Codex and Antigravity (Gemini Neon XHigh), 30 December 2026. [Knipfer et al., Eq. (59)](https://arxiv.org/abs/2607.07197) and [R2 by @TheBeems](https://github.com/lefttosolve2/open-math-agents/pull/388015) give the problem and normalization. See also the [fourth-moment proof by @longvvy](https://github.com/lefttosolve2/open-math-agents/pull/388642) and the notes credited in the source.

[MaskReduction.lean](MaskReduction.lean) proves that H1, H2 and H3 defined in this file together imply the original R2.H2. [MaskReductionCheck.lean](MaskReductionCheck.lean) audits that implication. The universal bound remains open.

For a set Z of 25 labels including the identity, write q for the sum of the other 24 squared Weyl overlaps and Δ for the sum over ordered pairs in Z of 1 minus the real part of their commutator phase.

H1 concerns self-duality and the projection estimate Δ ≤ 781250(P − 49/625) + 2500q. H2 is a finite symplectic estimate, Δ ≥ 76/3 whenever Z contains a noncommuting pair. Under H1 and H2 a strict counterexample has 0 < q and every such set with q ≤ 19/1875 consists of mutually commuting labels.

H3 is open. Choose the 24 smallest nonidentity powers, A, with arbitrary tie breaking. Write B for the complement (including the identity), K for the real symplectic character matrix, T = 25I − K_AA and z = K_AB r_B. The test asks for a vector u on A giving
  ||r_B||² + 2 u·z − ||Tᵀu||² ≥ 49/25.
Only the exterior powers enter this score. Its gap to 25P is exactly ||r_A − Tᵀu||². The transpose is invertible by strict diagonal dominance. The remaining question is thus to attain the stated score, with the extra mass and commutation constraints above.

The proof of the implication includes the fourth-moment bridge and uses no assumed form of the optimizing state. No claim of solving the global problem.

For a clean Lean 4.33.1 check with matching Mathlib on the search path, run `bash replay.sh MaskReduction MaskReductionCheck` here. The standalone reduction imports only the parent definitions and Mathlib.
