# Exact scalar relaxation for conditional forms

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with derivation, implementation and checks. The block and corner inequalities, and the elementary coefficients A, B and L, come from [a22886, Section 5](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). This package concerns the scalar relaxation alone. No priority or operator sharpness claim is made.

For 0<g and g²≤2 put

    A = 2 + (g² + 1/g²)/2
    B = 1 + 4g + g²
    L = (1+g²)(4+g+1/g)/2.

For all real b,c,s,u,h,j,D,K satisfying `Blocks` in [ResidualEliminate.lean](ResidualEliminate.lean), ask for K ≤ k(b+c)². In particular the trace share c can be negative. Theorem `optimal_iff` of [ResidualOpt.lean](ResidualOpt.lean) gives the exact smallest k for this question.

* If L≤A the value is A.
* If L>A it is A+(L−A)²/(2L−A−B).

The proof eliminates s and u from the elementary bound. [ResidualCaps.lean](ResidualCaps.lean) handles two exceptional cases, a small g with negative c and a large g where replacing s by c can decrease the bound. For necessity each pair b,c≥0 is attained by some **scalar** tuple with K=A c²+2Lbc+B b². Thus [the two-variable copositivity test](ConeQuadratic.lean) is both necessary and sufficient for this model. `upper_iff` is its polynomial version with denominators cleared by 2g².

The relaxed tuples need not be realizable by conditional operators, and no negative instance of this test refutes an operator inequality or the APPT implication. Use the sufficient direction only when the block inequalities have been proved for the operator in question.

In a full checkout run `bash replay.sh` here with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. See [verification.txt](verification.txt).
