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

public import SatoTateElliptic.Defs
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The affine trace on a cofinite set of integral models

We use the equation supplied in the target. The exact coefficientwise
reduction is obtained from a p-adic lift whenever the denominators are units.
Invertibility of the discriminant then gives the point at infinity comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.GoodModel

open Filter
open ModularityConjecture (ratRed setOfPointsModN)

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
local instance (p : Nat.Primes) : NeZero p.val := ⟨p.property.ne_zero⟩

theorem avoids (n : ℕ) (hn : n ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ¬ p.val ∣ n := by
  have h := (Set.finite_Iic n).preimage (Subtype.val_injective (p := Nat.Prime)).injOn
  apply h.subset
  intro p hp
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (not_not.mp hp)

theorem ratRed_lift {p : Nat.Primes} (q : ℚ) (hden : ¬ p.val ∣ q.den)
    {z : ℤ_[p]} (hz : (z : ℚ_[p]) = (q : ℚ_[p])) :
    PadicInt.toZMod z = ratRed q p.val := by
  have hd : (q.den : ZMod p.val) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hden
  have hmul : z * (q.den : ℤ_[p]) = q.num := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul, PadicInt.coe_intCast, PadicInt.coe_natCast, hz,
      Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
  have h := congrArg PadicInt.toZMod hmul
  rw [map_mul, map_natCast, map_intCast] at h
  rw [ratRed, ← div_eq_mul_inv]
  exact (eq_div_iff hd).mpr h

def reduction (E : WeierstrassCurve ℚ) (p : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨ratRed E.a₁ p, ratRed E.a₂ p, ratRed E.a₃ p, ratRed E.a₄ p, ratRed E.a₆ p⟩

/-- All three equalities refer to the same integral equation, with no change
of variables or assumption about a chosen global minimal equation. -/
theorem eventually_integral (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∀ᶠ p : Nat.Primes in cofinite, ∃ V : WeierstrassCurve ℤ_[p],
      V.baseChange ℚ_[p] = E.baseChange ℚ_[p] ∧ IsUnit V.Δ ∧
        V.map PadicInt.toZMod = reduction E p.val := by
  have hnum : E.Δ.num.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr E.isUnit_Δ.ne_zero)
  filter_upwards [avoids _ E.a₁.den_ne_zero, avoids _ E.a₂.den_ne_zero,
    avoids _ E.a₃.den_ne_zero, avoids _ E.a₄.den_ne_zero, avoids _ E.a₆.den_ne_zero,
    avoids _ E.Δ.den_ne_zero, avoids _ hnum] with p h1 h2 h3 h4 h6 hD hN
  let lift (q : ℚ) (h : ¬ p.val ∣ q.den) : ℤ_[p] :=
    ⟨(q : ℚ_[p]), Padic.norm_rat_le_one (p := p.val) h⟩
  let V : WeierstrassCurve ℤ_[p] :=
    ⟨lift E.a₁ h1, lift E.a₂ h2, lift E.a₃ h3, lift E.a₄ h4, lift E.a₆ h6⟩
  have he : V.baseChange ℚ_[p] = E.baseChange ℚ_[p] := by
    ext <;> simp [WeierstrassCurve.baseChange, V, lift] <;> rfl
  refine ⟨V, he, ?_, ?_⟩
  · have hcast : (V.Δ : ℚ_[p]) = (E.Δ : ℚ_[p]) := by
      have hx := congrArg WeierstrassCurve.Δ he
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] at hx
      simpa using hx
    have hu : PadicInt.toZMod V.Δ ≠ 0 := by
      rw [ratRed_lift E.Δ hD hcast, ratRed]
      apply mul_ne_zero
      · intro h
        exact hN (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
      · exact inv_ne_zero (mt (ZMod.natCast_eq_zero_iff _ _).mp hD)
    by_contra hbad
    obtain ⟨w, hw⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hbad)
    exact hu (by rw [hw, map_mul, map_natCast, ZMod.natCast_self, zero_mul])
  · have hl (q : ℚ) (h : ¬ p.val ∣ q.den) :
        PadicInt.toZMod (lift q h) = ratRed q p.val := ratRed_lift q h rfl
    ext <;> simp [V, reduction, hl]

theorem count_eq (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (h : (reduction E p.val).IsElliptic) :
    ModularityConjecture.WeierstrassCurve.ap E p.val =
      (p.val : ℤ) + 1 - Nat.card (reduction E p.val).toAffine.Point := by
  let W := (reduction E p.val).toAffine
  have : W.IsElliptic := h
  have he : {xy : ZMod p.val × ZMod p.val // W.Equation xy.fst xy.snd} ≃
      setOfPointsModN E p.val := by
    apply Equiv.subtypeEquivRight
    rintro ⟨x, y⟩
    exact W.equation_iff x y
  let e : W.Point ≃ Option (setOfPointsModN E p.val) := W.pointEquiv.trans he.optionCongr
  have hc : Nat.card W.Point = Nat.card (setOfPointsModN E p.val) + 1 :=
    (Nat.card_congr e).trans Finite.card_option
  change (p.val : ℤ) - (Nat.card (setOfPointsModN E p.val) : ℤ) =
    (p.val : ℤ) + 1 - Nat.card W.Point
  rw [hc, Nat.cast_add, Nat.cast_one]
  ring

theorem eventually_count (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∀ᶠ p : Nat.Primes in cofinite, ∃ V : WeierstrassCurve ℤ_[p],
      V.baseChange ℚ_[p] = E.baseChange ℚ_[p] ∧ IsUnit V.Δ ∧
      ModularityConjecture.WeierstrassCurve.ap E p.val =
        (p.val : ℤ) + 1 - Nat.card (V.map PadicInt.toZMod).toAffine.Point := by
  filter_upwards [eventually_integral E] with p hp
  obtain ⟨V, he, hu, hr⟩ := hp
  refine ⟨V, he, hu, ?_⟩
  rw [hr]
  apply count_eq
  rw [WeierstrassCurve.isElliptic_iff, ← hr, WeierstrassCurve.map_Δ]
  exact hu.map _

end SatoTateElliptic.GoodModel
