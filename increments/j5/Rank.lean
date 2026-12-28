import Directions

/-! Independent proof of the rank budget of Li–Wang, v0.9.0, Lemma 1.
The zero last-coordinate case never needs an imported separability result here:
its first eight coordinates agree, so it belongs to the seventh face. -/
noncomputable section
open Matrix Module
namespace Qutrit

theorem flat_of_zero {x : Spec} (hx : Feasible x) (hz : x 8 = 0) : x 0 = x 7 := by
  let e : V := Pi.single 0 1
  have hn : star e ⬝ᵥ (H x 5 6 *ᵥ e) = 0 := by
    simp [e, col_apply, H, hz]
  have hk := (hx.2.2.1.dotProduct_mulVec_zero_iff e).mp hn
  have he := congrFun hk 1
  exact (sub_eq_zero.mp (show x 7 - x 0 = 0 by simpa [e, col_apply, H] using he)).symm

theorem bottom_pos {x : Spec} (hx : Feasible x) (hs : x 7 < x 0) : 0 < x 8 :=
  (hx.2.1 8).lt_of_ne (fun he => hs.ne' (flat_of_zero hx he.symm))

/-- A kernel vector is determined by its first coordinate. The minor in
rows 0,2 and columns 1,2 has strictly negative determinant. -/
theorem ker_first {x : Spec} (hx : Feasible x) (hs : x 7 < x 0) {d e : Fin 9}
    (hd : 1 ≤ d) (u : V) (hu : H x d e *ᵥ u = 0) (h0 : u 0 = 0) : u = 0 := by
  have h3 : 0 < x 3 := (bottom_pos hx hs).trans_le (hx.1 (by decide))
  have hb : 0 ≤ x 1 - x d := sub_nonneg.mpr (hx.1 hd)
  have hc : 0 ≤ x 2 - x 4 := sub_nonneg.mpr (hx.1 (by decide))
  have ht : 0 < (x 0 - x 7) * (2*x 3) + (x 1 - x d) * (x 2 - x 4) :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hs) (by positivity)) (mul_nonneg hb hc)
  have a := congrFun hu 0
  have b := congrFun hu 2
  simp [mulVec, dotProduct, Fin.sum_univ_succ, H, h0] at a b
  have h1 : u 1 = 0 := by
    apply (mul_eq_zero.mp (show ((x 0 - x 7) * (2*x 3) + (x 1 - x d) * (x 2 - x 4)) * u 1 = 0
      from by linear_combination -(2*x 3) * a + (x d - x 1) * b)).resolve_left ht.ne'
  have h2 : u 2 = 0 := by
    rw [h1, mul_zero, zero_add] at b
    exact (mul_eq_zero.mp b).resolve_left (by positivity)
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

def Captures (A : Test) (p : V) : Prop :=
  A *ᵥ p = 0 ∧ (p = 0 ∨ p 0 ≠ 0) ∧
  ∀ B : Test, B *ᵥ p = 0 → ∀ u, A *ᵥ u = 0 → B *ᵥ u = 0

theorem capture {x : Spec} (hx : Feasible x) (hs : x 7 < x 0)
    {d e : Fin 9} (hd : 1 ≤ d) : ∃ p, Captures (H x d e) p := by
  by_cases h : ∃ p : V, H x d e *ᵥ p = 0 ∧ p ≠ 0
  · obtain ⟨p, hp, hp0⟩ := h
    have hne : p 0 ≠ 0 := fun h0 => hp0 (ker_first hx hs hd p hp h0)
    refine ⟨p, hp, Or.inr hne, fun B hb u hu => ?_⟩
    have hz : u - (u 0 / p 0) • p = 0 := by
      apply ker_first (e := e) hx hs hd
      · rw [mulVec_sub, mulVec_smul, hu, hp, smul_zero, sub_zero]
      · simp [div_mul_cancel₀ _ hne]
    rw [sub_eq_zero.mp hz, mulVec_smul, hb, smul_zero]
  · refine ⟨0, mulVec_zero _, Or.inl rfl, fun B _ u hu => ?_⟩
    have hz : u = 0 := by_contra fun he => h ⟨u, hu, he⟩
    rw [hz, mulVec_zero]

abbrev Ties (x : Spec) := {i : Fin 8 // gap x i = 0}
def ties (x : Spec) := Fintype.card (Ties x)

def fixedRows (x : Spec) : Spec →ₗ[ℝ] ℝ × (Ties x → ℝ) where
  toFun v := (v 0, fun i => gap v i)
  map_add' a b := by
    apply Prod.ext
    · rfl
    · funext i; change gap (a+b) i = gap a i + gap b i; simp [gap]; ring
  map_smul' r a := by
    apply Prod.ext
    · rfl
    · funext i; change gap (r • a) i = r * gap a i; simp [gap, mul_sub]

def kernelRows (d e : Fin 9) (p : V) : Spec →ₗ[ℝ] V where
  toFun v := H v d e *ᵥ p
  map_add' a b := by rw [H_add, add_mulVec]
  map_smul' r a := by rw [H_scale, smul_mulVec]; rfl

theorem kill {x : Spec} (hx : Feasible x) (hs : x 7 < x 0) (hr : Rigid x)
    {p q : V} (hp : Captures (H x 5 6) p) (hq : Captures (H x 6 5) q)
    (v : Spec) (hf : fixedRows x v = 0)
    (ha : H v 5 6 *ᵥ p = 0) (hb : H v 6 5 *ᵥ q = 0) : v = 0 := by
  apply hr
  exact ⟨congrArg Prod.fst hf, fun he => ((bottom_pos hx hs).ne' he).elim,
    fun i hi => congrFun (congrArg Prod.snd hf) ⟨i, hi⟩, hp.2.2 _ ha, hq.2.2 _ hb⟩

theorem rows_injective {T : Type} [AddCommGroup T] [Module ℝ T] {x : Spec}
    (f : Spec →ₗ[ℝ] T) (h : ∀ v, fixedRows x v = 0 → f v = 0 → v = 0) :
    Function.Injective ((fixedRows x).prod f) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro v hv
  change (fixedRows x v, f v) = (0, 0) at hv
  exact h v (congrArg Prod.fst hv) (congrArg Prod.snd hv)

theorem one_budget {x : Spec} (f : Spec →ₗ[ℝ] V)
    (h : ∀ v, fixedRows x v = 0 → f v = 0 → v = 0) : 5 ≤ ties x := by
  have ht := LinearMap.finrank_le_finrank_of_injective (rows_injective f h)
  simp only [Spec, V, finrank_pi, finrank_prod, finrank_self, Fintype.card_fin] at ht
  unfold ties
  omega

theorem cross (v : Spec) (p q : V) :
    q ⬝ᵥ (H v 5 6 *ᵥ p) - p ⬝ᵥ (H v 6 5 *ᵥ q) =
      (v 5 - v 6) * (q 0*p 2 + q 2*p 0 - 2*q 1*p 1) := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, H]
  ring

theorem both_budget {x : Spec} (hx : Feasible x) (hs : x 7 < x 0) (hr : Rigid x)
    {p q : V} (hp : Captures (H x 5 6) p) (hq : Captures (H x 6 5) q)
    (h6 : x 5 ≠ x 6) (hp0 : p 0 ≠ 0) : 3 ≤ ties x := by
  let f := (kernelRows 5 6 p).prod (kernelRows 6 5 q)
  let L := (fixedRows x).prod f
  have hinj : Function.Injective L := rows_injective f (by
    intro v hv hk
    exact kill hx hs hr hp hq v hv (congrArg Prod.fst hk) (congrArg Prod.snd hk))
  have hc := cross x p q
  rw [hp.1, hq.1, dotProduct_zero, dotProduct_zero, sub_zero] at hc
  have hz := (mul_eq_zero.mp hc.symm).resolve_left (sub_ne_zero.mpr h6)
  have hproper : LinearMap.range L ≠ ⊤ := by
    intro htop
    obtain ⟨v, hv⟩ := LinearMap.range_eq_top.mp htop (0, 0, Pi.single 0 1)
    have ha : H v 5 6 *ᵥ p = 0 := congrArg (fun t => t.2.1) hv
    have hb : H v 6 5 *ᵥ q = Pi.single 0 1 := congrArg (fun t => t.2.2) hv
    have hw := cross v p q
    rw [hz, mul_zero, ha, hb, dotProduct_zero] at hw
    exact hp0 (by simpa using hw)
  have ht := Submodule.finrank_lt hproper
  rw [LinearMap.finrank_range_of_inj hinj] at ht
  simp only [Spec, V, finrank_pi, finrank_prod, finrank_self, Fintype.card_fin] at ht
  unfold ties
  omega

end Qutrit

namespace Qutrit
open Matrix
def Active (A : Test) : Prop := ∃ p : V, A *ᵥ p = 0 ∧ p ≠ 0

theorem rank_budget {x : Spec} (hx : Feasible x) (hs : x 7 < x 0) (hr : Rigid x) :
    5 ≤ ties x ∨
    (3 ≤ ties x ∧ x 5 ≠ x 6 ∧ Active (H x 5 6) ∧ Active (H x 6 5)) := by
  obtain ⟨p, hp⟩ := capture (e := 6) (d := 5) hx hs (by decide)
  obtain ⟨q, hq⟩ := capture (e := 5) (d := 6) hx hs (by decide)
  have hk := kill hx hs hr hp hq
  by_cases h6 : x 5 = x 6
  · left
    apply one_budget (kernelRows 5 6 p)
    intro v hv ha
    have hg : gap v 5 = 0 := congrFun (congrArg Prod.snd hv) ⟨5, sub_eq_zero.mpr h6⟩
    have he : v 5 = v 6 := sub_eq_zero.mp hg
    have hy : H x 5 6 = H x 6 5 := by simp [H, h6]
    have hvy : H v 5 6 = H v 6 5 := by simp [H, he]
    refine hk v hv ha ?_
    rw [← hvy]
    exact hp.2.2 _ ha q (by rw [hy, hq.1])
  rcases hp.2.1 with h0|h0
  · left
    exact one_budget (kernelRows 6 5 q) fun v hv hb => hk v hv (by rw [h0, mulVec_zero]) hb
  rcases hq.2.1 with h1|h1
  · left
    exact one_budget (kernelRows 5 6 p) fun v hv ha => hk v hv ha (by rw [h1, mulVec_zero])
  exact .inr ⟨both_budget hx hs hr hp hq h6 h0, h6,
    ⟨p, hp.1, fun he => h0 (congrFun he 0)⟩, ⟨q, hq.1, fun he => h1 (congrFun he 0)⟩⟩

#print axioms rank_budget
end Qutrit
