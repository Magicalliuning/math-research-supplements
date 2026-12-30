# Testing the two graph identities at a formal pole

The following modules use Mathlib alone.

* [PoleGraphs](SerreUniformity/PoleGraphs.lean) proves that a unit divided by a nonzero nonunit is transcendental over the base field when viewed inside a field extension. The inverse comes from a nonzero nonunit in a domain over a field, so it cannot be algebraic. The module also verifies that expanding a power series by a prime factor and reducing its integer coefficients modulo that prime gives a Frobenius power.
* [ExpansionTransfer](SerreUniformity/ExpansionTransfer.lean) proves a specialization principle. A function with an integral series after multiplication by a power of q can be compared with a value in a field where q has nonzero image. This comparison respects addition, multiplication and bivariate polynomial evaluation. The uniqueness of a convergent expansion at the cusp forces equality of the specialized values.
* [TransferGraphs](SerreUniformity/TransferGraphs.lean) applies both facts in the fraction field of formal power series over the prime field. It proves the two graph identities for a polynomial with the indicated degree bound, given the two analytic relations and the normalized numerator series.

Direct Lean 4.36.0 checks reported only the standard three axioms for the main implications, including `graph_identities_of_numerator`.
