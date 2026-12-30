# One signed vector at each multiplicative place suffices

[OneVector.lean](OneVector.lean) assumes the gln proposition `HasseWeilWithTrueFactors`. Given that global input, the only extra hypothesis for a curve is the presence of a nonzero signed Frobenius eigenvector on the inertia invariants of the dual Tate representation. This is required at each multiplicative place outside the auxiliary prime. The two distinct auxiliary primes may depend on the curve.

At additive places the elliptic polynomial is 1. Whatever reciprocal roots occur in the representation there can be included in the excess product. At multiplicative places only one copy of the required signed root is removed. All other roots are retained. [Excess.lean](Excess.lean) proves that they do not prevent gluing.

* `entire_of_lines` treats one curve over a number field in Type 0 with two chosen auxiliary primes.
* `entire_good_or_additive` uses the Mathlib reduction predicate on the minimal model. For number fields in Type 0, this case needs no signed-vector input.
* `lines_all_universes` transports the implication to all number fields. Its local hypothesis ranges over curves in Type 0.

The global proposition and the existence of the signed vectors in general remain to be proved. These are sufficient conditions. No claim of equivalence is made.

After [Replay.md](Replay.md), compile Periods, Lines and Excess in that order. Then run `lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/OneVector.olean" OneVector.lean`.
