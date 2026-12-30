# Avoiding finitely many extra local polynomials

[Periods.lean](Periods.lean) sharpens the two-prime gluing lemma. It treats any two distinct rational primes p and q. The first corrected numerator may have zeros in the left half-plane, provided all but finitely many shifts of each point along the p-period avoid them. This condition holds for a finite product of nonzero polynomials in norms coprime to p raised to the power −z.

The proof first shows that the values of q raised to the power −z on the progression are all distinct. A collision would equate positive powers of two integers with incompatible prime divisibility. Consequently finitely many forbidden roots exclude only finitely many translates. Cross multiplication and the identity theorem then glue the local quotients. This only handles analytic continuation given the corrected identities.

Compile [TwoPrime](TwoPrime.lean) with the Lean 4.34.1 environment from [Replay.md](Replay.md), then check this file with `lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/Periods.olean" Periods.lean`.
