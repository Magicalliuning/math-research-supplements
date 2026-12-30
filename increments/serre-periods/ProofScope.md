# Serre uniformity over the rationals

The target is [line 68 of the Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/Paper/SerreUniformity.lean#L68). There must be a single bound C working simultaneously for every elliptic curve over the rationals outside the list of thirteen j-invariants. For every prime p strictly above C, every additive automorphism of the geometric p-torsion must be induced by a single Galois automorphism on all those points.

The [main application](solution/SerreUniformity/Target.lean) uses $C=2^{2^{145}}$. It concerns the existential uniformity question. The separate question asking whether $C=37$ works is outside its scope.

## Attribution and ingredients

* Geometric uniformity is due to Alpöge, Anonymous and Claude. [Luke Sernau's rewrite](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/SerreUniformity.lean) provides the rational specialization with this bound. [MIT's upstream verification](https://math.mit.edu/~drew/abc-lean/) concerns those upstream results.
* The [rational CM implication](CM.md) connects the nonintegral multiplier on the period lattice to the explicit list. It uses Frankie Wang's [Baker–Heegner–Stark](https://github.com/WangFrankie/BakerHeegnerStark/tree/a5e0361558db4d74736ca5965c1d8836eb62705e) and [QuadraticNumberFields](https://github.com/WangFrankie/QuadraticNumberFields/tree/a458ae67e9a10e91355afaebfdd55ecbceebc4bc) developments. The numerical and arithmetic reductions are described in [Monic.md](Monic.md).
* The local work connects the definitions used by these sources. It is a formalization of the passage to the explicit rational statement. No priority claim on the mathematical uniformity or class-number-one results is intended.

## Type comparison

[OriginalCheck.lean](solution/SerreUniformity/OriginalCheck.lean) elaborates both problem definitions under a separate namespace, checks definitional equality and applies the proof at the original type. It does not import the open conjecture. The Formal Conjectures file and the Left to Solve upstream version at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 had identical contents, with SHA-256 `57eeb314e98c0943248ba12c69ecc2bdb8184544a4d37219fe2e1783a221def3`.

## Reproduction

Prepare the three external directories as in [CM.md](CM.md). In the pinned Arithmetic environment with `Theorems.SerreUniformity` built, and the sibling numerical directory present, run [replay-target.sh](replay-target.sh). It checks the local classification chain before the target and the separate signature audit.
