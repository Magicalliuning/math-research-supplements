# Two continuous variables for the entire list test

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean proofs and checks. We start with the [Hildebrand pencils](https://arxiv.org/abs/quant-ph/0502170) and [Johnston and Patterson's spectral duality](https://arxiv.org/pdf/1708.05901#page=20). See [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex) for the application to admissible lists. No priority claim is made.

For any chosen subset S of the eight gaps, use the [three-variable criterion](../three-variable/README.md) for a proposed real list b. The theorem `Qutrit.CommonList.two_variable` in [ListSlice.lean](ListSlice.lean) reduces this to two continuously varying reals v,w with 0 ≤ w ≤ v ≤ 1 and w ≤ v². For each such choice a finite test suffices for r. The proof also goes in the converse direction, including all equality and zero-column cases.

Fix the first direction (1,v,w) and its eight margins fᵢ. The other direction is (1,r,2vr−w). Every right margin gᵢ is a polynomial of degree at most two in r. [OrientedPairs.lean](OrientedPairs.lean) puts all sign choices on the fixed side. The remaining conditions on 0 ≤ r ≤ 1 are

* 2vr−w−r² ≥ 0 and r−2vr+w ≥ 0.
* gᵢ ≥ 0 for each i in S with fᵢ < 0.
* gᵢ fⱼ − fᵢ gⱼ ≥ 0 for i,j in S with fᵢ < 0 ≤ fⱼ.

These are closed quadratic inequalities. The [finite test](../quadratic-probe/README.md) considers zero and the two root expressions for each constraint. There are 2 + 8 + 8² slots for constraints, giving 149 candidate **indices** before dropping duplicates and inactive tests. The index count is verified in Lean. Every candidate is checked against the original simultaneous requirements. The same direction and the same weights must serve the whole set S.

The input is a real list b. The two real variables remain to be found. This theorem does not certify that every physical witness passes and is not a finite enumeration of all two-qutrit operators.

Run `bash replay.sh` here in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and its dependencies on LEAN_PATH. See [verification.txt](verification.txt) for the author checks.
