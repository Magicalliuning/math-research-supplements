# Seven common prefixes, different simultaneous outcomes

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the construction, Lean proofs and checks. This continues the [five-position example](../five-failure/README.md) testing the information lost by separate statistics. See that example for the earlier mathematical references.

[FiveProfiles.lean](FiveProfiles.lean) converts each eight-entry list b into its signed first differences, starting with −b₁ and ending with 1+b₈. This realizes the list as negative prefix sums of an **ordered real vector**. Both vectors are strictly increasing, have sum one, and have squared norm strictly below one. In a common denominator of 101036000, the vector for the list passing all tests is

    (−40800000,−28800000,−20339950,14436000,20339950,26480000,31320000,40800050,57599950).

Subtract one from the sixth numerator and add one to the seventh. The resulting vector has the same seven prefixes outside position six. Its list passes every four-position restriction but fails on {1,2,5,6,7}. The proof does not assert equal squared norms, only the same upper bound.

The additional information needed for a quantum counterexample is a common complex unitary frame giving a block-positive operator with the failing spectrum. No such frame is provided. Neither trace nor the purity cap can replace this condition.

Run `bash replay.sh` in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and its dependencies on LEAN_PATH. See [verification.txt](verification.txt).
