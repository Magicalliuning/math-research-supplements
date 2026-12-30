# Extra reciprocal roots away from the auxiliary prime

[Excess.lean](Excess.lean) takes the local divisibility in [Lines](Lines.md) and the global gln statement as inputs. It multiplies the true local denominators at the finitely many exceptional places away from the auxiliary prime by the extra factors. On the right half-plane the completion is nonzero. This prevents any of those added factors from vanishing, justifying division when forming the modified Dirichlet series.

Products of the extra factors are entire. The norms of their places are prime powers coprime to the auxiliary prime. Thus their possible zeros exclude at most finitely many points on each progression of periods. The gluing argument of [Periods](Periods.md) now recovers the full series without requiring that the extra multisets be empty. The real part bound remains 3/2 for agreement with the series.

Compile [Periods](Periods.md) and [Lines](Lines.md) first in the same environment, then run `lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/Excess.olean" Excess.lean`.
