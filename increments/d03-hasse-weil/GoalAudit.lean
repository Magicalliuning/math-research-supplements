/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Global

/-!
# Exact predicates, conditional proof

The two predicate definitions and variable declarations below are from
google-deepmind/formal-conjectures, FormalConjectures/Wikipedia/HasseWeil.lean,
under Apache-2.0. This standalone file imports the D03 proof chain,
omits catalogue metadata and the conjecture placeholders, and introduces
implications under new names. The only additional hypothesis is the
global proposition from constantterm/gln.
-/

namespace HasseWeil

section NumberField

variable {K : Type*} [Field K] [NumberField K] {E : WeierstrassCurve K}

/-- The $L$-series of `E` has the meromorphic continuation `L`: `L` is meromorphic on
$\mathbb{C}$ and agrees with `E.LSeries` on $\operatorname{Re} s > 3/2$, where the series
converges absolutely. -/
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-- The $L$-series of `E` has the analytic continuation `L`: `L` is analytic on
$\mathbb{C}$ and agrees with `E.LSeries` on $\operatorname{Re} s > 3/2$, where the series
converges absolutely. -/
def HasAnalyticContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s


theorem conditional_analytic (hw : FontaineMazurTheory.HasseWeilWithTrueFactors)
    (E : WeierstrassCurve K) [E.IsElliptic] :
    ∃ L, HasAnalyticContinuation E L :=
  TwoPrime.entire_all_universes hw E

theorem conditional_meromorphic (hw : FontaineMazurTheory.HasseWeilWithTrueFactors)
    (E : WeierstrassCurve K) [E.IsElliptic] :
    ∃ L, HasMeromorphicContinuation E L :=
  TwoPrime.meromorphic_all_universes hw E

theorem conditional_common (hw : FontaineMazurTheory.HasseWeilWithTrueFactors)
    (E : WeierstrassCurve K) [E.IsElliptic] :
    ∃ L, HasAnalyticContinuation E L ∧ HasMeromorphicContinuation E L := by
  obtain ⟨L, ha, hm, he⟩ := TwoPrime.both_all_universes hw E
  exact ⟨L, ⟨ha, he⟩, hm, he⟩

end NumberField
end HasseWeil

#check @HasseWeil.conditional_analytic
#check @HasseWeil.conditional_meromorphic
#check @HasseWeil.conditional_common
#print axioms HasseWeil.HasAnalyticContinuation
#print axioms HasseWeil.HasMeromorphicContinuation
#print axioms TwoPrime.frob_singular
#print axioms TwoPrime.frob_on_E₀
#print axioms TwoPrime.covariant_line
#print axioms TwoPrime.euler_product
#print axioms TwoPrime.transport
#print axioms HasseWeil.conditional_analytic
#print axioms HasseWeil.conditional_meromorphic
#print axioms HasseWeil.conditional_common
