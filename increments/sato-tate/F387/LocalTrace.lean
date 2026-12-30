/-
Copyright 2026 Magicalliuning.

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
module

public import F387.Curve
public import SatoTateElliptic.GoodModel

/-! # Reduction to full image and a pointwise good reduction trace formula -/

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.F387

open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
open Filter Topology

/-- In any rational frame the residue cardinality is the residue characteristic. -/
theorem norm_eq_prime (F : Frame ℚ) (v : F.V) : F.q v = (F.p v).val := by
  have hp : (F.q v).Prime := by
    change F.q v ∈ {p : ℕ | p.Prime}
    rw [← (rational_norm F).2]
    exact Set.mem_range_self v
  exact ((Nat.prime_dvd_prime_iff_eq (F.p v).property hp).mp (F.p_dvd v)).symm

theorem good_trace_to_affine (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {F : Frame ℚ} (p : Nat.Primes) (t : F.V → ℤ_[p])
    (hloc : ∀ v, p ≠ F.p v → ∀ V : WeierstrassCurve ℤ_[F.p v],
      V.baseChange ℚ_[F.p v] = E.baseChange ℚ_[F.p v] → IsUnit V.Δ →
        t v = (((F.p v).val : ℤ) + 1 - Nat.card (V.map PadicInt.toZMod).toAffine.Point : ℤ)) :
    ∀ᶠ v in cofinite, t v = (ModularityConjecture.WeierstrassCurve.ap E (F.q v) : ℤ_[p]) := by
  have hi : Function.Injective F.p := by
    intro v w h
    apply (rational_norm F).1
    rw [norm_eq_prime F v, norm_eq_prime F w, h]
  have he (P : Nat.Primes → Prop) (h : ∀ᶠ r in cofinite, P r) :
      ∀ᶠ v in cofinite, P (F.p v) := by
    have hfin : {r | ¬ P r}.Finite := h
    exact hfin.preimage hi.injOn
  have hne : ∀ᶠ v in cofinite, p ≠ F.p v := by
    apply he (fun q => p ≠ q)
    change {q | ¬p ≠ q}.Finite
    simpa [eq_comm] using (Set.finite_singleton p)
  filter_upwards [he _ (GoodModel.eventually_count E), hne] with v hv hne'
  obtain ⟨V, hV, hu, hcount⟩ := hv
  rw [norm_eq_prime F v, hcount]
  exact hloc v hne' V hV hu

theorem of_image_and_local_trace
    (st : Sato.Goal canonical) (dist : Law.Goal canonical)
    (image : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ SatoTateConjecture.HasCM E →
      ∀ (η : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) (m : Mark (Cubic.ec E).toAV.toGS.spec η),
        ∃ p : Nat.Primes, ∀ B : Matrix (Fin m.n) (Fin m.n) ℤ_[p], IsUnit B.det →
          ∃ σ, (m.rhoZ p σ).val = B)
    (trace : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic]
      (η : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) (m : Mark (Cubic.ec E).toAV.toGS.spec η)
      (p : Nat.Primes) (v : (canonical ℚ).V), p ≠ (canonical ℚ).p v →
      ∀ V : WeierstrassCurve ℤ_[(canonical ℚ).p v],
        V.baseChange ℚ_[(canonical ℚ).p v] = E.baseChange ℚ_[(canonical ℚ).p v] → IsUnit V.Δ →
        (m.rhoZ p ((canonical ℚ).frob v)).val.trace =
          ((((canonical ℚ).p v).val : ℤ) + 1 - Nat.card (V.map PadicInt.toZMod).toAffine.Point : ℤ))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (hCM : ¬ SatoTateConjecture.HasCM E)
    (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun N : ℕ => (SatoTateConjecture.primeCountInInterval E a b N : ℝ) /
      ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 (SatoTateConjecture.satoTateMeasure a b)) := by
  refine of_image_and_trace st dist image ?_ E hCM a b ha hab hb
  intro W _ η m p
  exact good_trace_to_affine W (F := canonical ℚ) p
    (fun v => (m.rhoZ p ((canonical ℚ).frob v)).val.trace) (trace W η m p)

end SatoTateElliptic.F387
