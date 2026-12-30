# One good system suffices for meromorphic continuation

[Incomplete.lean](Incomplete.lean) assumes the original gln proposition `HasseWeilWithTrueFactors`. The only arithmetic comparison is supplied by [GoodData](Good.md) outside a finite set. One auxiliary prime suffices.

Given a system for the local denominators w, the theorem `GoodData.incomplete` produces an entire function matching their reciprocal product off a finite set T. T contains the exceptional set and all places above the auxiliary prime. The proof removes the unknown auxiliary polynomial and the archimedean factors from the weight-one completion. The nonvanishing of the completion in its convergence half-plane then permits the deletion of any remaining exceptional factors. It makes no assumption on the inertia polynomials at the bad places.

For `meromorphic_of_good`, a separate input identifies the convergent full Euler product with the curve's L-series on Re z > 3/2. The local denominators are assumed entire. Restoring finitely many reciprocals gives a meromorphic continuation. Its agreement with the L-series follows from uniqueness of convergent products. This step does not cancel any polynomial at its zeros.

Use the environment prepared in [Good.md](Good.md) and run `lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/Incomplete.olean" Incomplete.lean`.
