# Sufficient condition on the covariant Tate module

[Covariant.lean](Covariant.lean) needs an integral vector at each multiplicative place away from the chosen auxiliary prime. Inertia must fix the vector and a residue Frobenius lift must act by δq, where q is the residue cardinality and the signed local polynomial is 1 − δX. No condition is needed at additive reduction.

The inverse cyclotomic twist turns this into a vector with eigenvalue δ. Since δ is its own inverse, this is the eigenvalue required in the inverse-Frobenius convention of the gln statement. The two-prime argument applies to any pair of distinct auxiliary primes satisfying the condition. The global gln proposition is still a hypothesis for continuation.

After [Twist](Twist.md), run `lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/Covariant.olean" Covariant.lean`.
