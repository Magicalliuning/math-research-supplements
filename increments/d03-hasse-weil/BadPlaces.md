# Local input remaining for entire continuation

[BadPlaces.lean](BadPlaces.lean) uses the weight-one completion supplied by the original gln global proposition as a hypothesis. It narrows the extra input for entire continuation to an arithmetic assertion about the finitely many bad places away from each auxiliary prime.

For each ℓ in {2,3}, choose a Tate representation of the elliptic curve. At each bad place away from ℓ, only one prime above it and one arithmetic Frobenius lift are required. On inertia invariants of the dual Tate representation, assume the dimension n and scalar a of inverse Frobenius agree with the local polynomial in the following sense.

* n = 0 when the local polynomial is 1.
* n = 1 and a = 1 or −1 for the factors 1 − X or 1 + X, respectively.

The literal predicate permits any integer a satisfying the polynomial identity with n ≤ 1. The scalar action on a zero-dimensional space is vacuous. The proof converts this information to a characteristic polynomial on the fixed space, treats good places by the independently constructed Tate data, and invokes the two-prime analytic argument. The inputs are not assumed at places over ℓ.

`analytic_all_universes` is conditional on the global proposition and the bad-place data. For curves with good reduction everywhere in Type 0, `analytic_everywhere_good` requires only the global proposition. Neither result is an unconditional proof of the conjecture.

Use the [Universes](Universes.md) environment with Universes.olean compiled and run `lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false BadPlaces.lean`.
