# Exact threshold for the 162 scalar row comparison

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the analysis, Lean proofs and checks. The row truncation, two-dimensional comparison and cross estimate originate in Pei Li and Bang-Hai Wang's [analytic material](https://zenodo.org/records/25471971), note `c5aad4aa`, for the [162 spectrum](https://zenodo.org/records/25472047). That argument treats t ≥ 4/5 using a linear allowance. Here a nonlinear allowance gives a sharp interval for a **specified scalar model** with a lower bound on m. We make no claim of priority.

Let 0 < t ≤ 1, A = 1−t², B = t²+2t−1, m ≥ t/(1+t²), and 0 ≤ b ≤ a ≤ 1. Put

    L = B(1−2m)/m
    D = 1−L−Aa
    V = a+b−a²−b².

[RowWindow.lean](RowWindow.lean) proves that the following requirements admit some real R for every such m,a,b **if and only if t ≥ 3/4**.

* R ≥ 0, A ≤ 1−R and D ≥ 0.
* A²V ≤ RD.
* For all real x,y,

      A(1−b)x² + (2t−Aa)xy ≤ (1−R)(x²+y²).

For sufficiency use R = (12/25)A(a+b−(a²+b²)/4). The determinant identity in the source gives nonnegativity by separating the two linear terms, the sum of squares of a,b and a final square. For necessity take m = t/(1+t²), a = t(3−4t)/4 and b = 0. Testing the plane at (1,t) contradicts the cross requirement when t < 3/4.

The theorem `absorb` applies the inequalities to any weak mass w in [0,1] and cross term z satisfying z² ≤ w(1−w)V. Its two explicit t bounds are redundant once `Pays` is known. The lower obstruction is confined to these scalar requirements. It supplies no block-positive operator or quantum counterexample. The use of a violating price to select t and the operator estimates needed to justify all the inputs are separate steps.

Use a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with dependencies on LEAN_PATH. Run `bash replay.sh` here. The [verification output](verification.txt) records author checks.
