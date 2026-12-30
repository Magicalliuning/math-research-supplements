# Active roots for the two-qutrit gap comparison

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the derivation, Lean proofs and checks. The simultaneous comparison concerns the two Hildebrand pencils. See also [Pei Li and Bang-Hai Wang](https://zenodo.org/records/25472047), [a22886](https://github.com/a22886/low-dim-ASEP-APPT/tree/8bce4aa18923421a66d54f15960fe44b25f22a13) and [Yi Yu](https://zenodo.org/records/25777180) for the underlying two-qutrit problem. No priority claim.

Fix a set S of at most eight spectral gaps and real prices b. [ActiveRoots.lean](ActiveRoots.lean) proves that the two-variable criterion in [ListSlice](../two-variable/ListSlice.lean) is unchanged if, after choosing (v,w), only a smaller set of indices is tested for the other direction (1,r,2vr−w). The prices need not come from a quantum witness. In contrast to enumerating both signs of every root, one can use just the plus sign and inspect the result in the original inequalities.

If a first-direction margin is negative at m positions, the bound on the number of indices is 2+m(|S|−m+1). It is at most 22 for all gaps, 11 for five gaps and 6 for three gaps. These are upper bounds on candidate indices and can include repeated values. The proof also absorbs a possible endpoint r=0 into the first shape test. The continuous variables v,w remain. This is a reduction, with no claim that arbitrary physical witnesses pass.

In a full checkout use `bash replay.sh` here with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and its dependencies on LEAN_PATH. See [verification.txt](verification.txt).
