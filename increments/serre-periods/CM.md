# Rational CM values for the period-lattice definition

[ClassInput.lean](wang/SerreUniformity/ClassInput.lean) applies the actual Baker–Heegner–Stark theorem from [Frankie Wang's formalization](https://github.com/WangFrankie/BakerHeegnerStark/blob/a5e0361558db4d74736ca5965c1d8836eb62705e/BakerHeegnerStark/ClassNumberOne/Classification.lean). For an elliptic curve E over the rationals with complex multiplication in the [period-lattice sense](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Definitions/EllipticCurve/GaloisAction.lean), the conclusion is
$$j(E)\in\{0,1728,-3375,8000,-32768,54000,287496,-884736,-12288000,16581375,-884736000,-147197952000,-262537412640768000\}.$$

This is the direction needed for [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/Paper/SerreUniformity.lean#L68). The classification is classical. The purpose here is to connect the two formulations formally. The converse and the sharper bound 37 are outside this argument.

The proof uses the [form count](Count.md), [modular equations](Monic.md), [norm descent](Descent.md), [prime-power sieve](Sieve.md) and [thirteen evaluations](Thirteen.md). The two master dependencies are the class-number and modular-polynomial results by Frankie Wang and the theory of lattices and elliptic invariants from Luke Sernau's rewrite of the work of Alpöge, Anonymous and Claude.

## Reproduction

Use the pinned [BakerHeegnerStark](https://github.com/WangFrankie/BakerHeegnerStark/tree/a5e0361558db4d74736ca5965c1d8836eb62705e) and [QuadraticNumberFields](https://github.com/WangFrankie/QuadraticNumberFields/tree/a458ae67e9a10e91355afaebfdd55ecbceebc4bc) source checkouts, copyright 2026 Frankie Wang and contributors, Apache 2.0. In addition to preparing the two sets of sources in [Count.md](Count.md), run `python3 wang/prepare-classification.py /path/to/BakerHeegnerStark /path/to/QuadraticNumberFields /new/class-output`. Set `CLASS_SUBSET` to this new absolute directory. Run [replay-class.sh](replay-class.sh) in the same pinned Lean 4.36.0 Arithmetic environment. The three preparation scripts partition the 260 external modules into disjoint lists of 28, 66 and 166 files. The last list includes the Hecke and Weber proofs and the genus-theory arguments.

The compatibility edits preserve the inputs and conclusions used in this proof. Examples include comparing coefficients using a zero modular form, deriving analyticity of a shifted Weber quotient from the product formula, using explicit real variables in two positivity arguments and specifying the summand equality in formulas for isogenies. The external checkouts are not modified by the scripts.

## Verification status

The 260 external modules compiled in the isolated Lean 4.36.0 environment, including the actual `BakerHeegnerStark.classNumberOneClassification` proof. SHA-256 comparisons matched all 260 prepared inputs. Lean checked `SerreUniformity.mem_cmJInvariants_of_hasComplexMultiplication` with only `propext`, `Classical.choice` and `Quot.sound`. There is no class-number hypothesis in its type. The checks were incremental, relying on existing Mathlib and period-library dependencies. The assembled shell script was syntax-checked separately. This check covers the rational CM implication, independently of the geometric uniformity proof.
