import Clipped

/-! Exact limitation of the purity-and-minimum-root relaxation.
The vectors built here satisfy scalar constraints only. No block-positive
realization of a negative vector is asserted. -/
noncomputable section
namespace Qutrit

def Relaxed (w : Spec) : Prop :=
  Monotone w ∧ total w = 1 ∧ squareSum w ≤ 1 ∧ -1/2 ≤ w 0

def WeakPass (x : Spec) : Prop := ∀ w, Relaxed w → 0 ≤ price x w

theorem relaxed_of_block {V : Frame} (hv : Unitary V) {w : Spec} (ho : Monotone w)
    (hw : total w = 1) (hb : Block V w) : Relaxed w := by
  have h := price_lower hv hb 0
  rw [hw] at h
  exact ⟨ho,hw,unit_purity hv hw hb,by linarith⟩

theorem weak_suffices {x : Spec} (hx : Feasible x) (hp : WeakPass x) : ASep x := by
  apply (spectral_iff hx).mpr
  exact fun _ w hv ho hw hb => hp w (relaxed_of_block hv ho hw hb)

theorem weak_of_clipped {x : Spec} (hS : 0 < total x)
    (hmax : 11*x 0 < 3*total x) (hc : 15 * excess x ≤ (max 0 (tilt x))^2) : WeakPass x := by
  rintro w ⟨_,hw,hp,h0⟩
  rcases le_total (tilt x) 0 with h|h
  · rw [max_eq_left h,excess] at hc
    exact ball_price hS (by linarith) hw hp
  rw [max_eq_right h] at hc
  let t := tilt x / 15
  have ht : 0 ≤ t := div_nonneg h (by norm_num)
  have hts : 0 < total (clipped x t) := by
    rw [total_clipped]
    unfold t tilt
    linarith
  have hte : excess (clipped x t) ≤ 0 := by
    rw [excess_clipped]
    unfold t
    linarith
  have hpr := ball_price hts (sub_nonpos.mp hte) hw hp
  rw [price_clipped,hw] at hpr
  exact le_trans (mul_nonneg ht (by linarith : 0 ≤ 1 + 2 * w 0)) (sub_nonneg.mp hpr)

theorem normalized_failure {w x : Spec} {T : ℝ} (ht : 0 < T)
    (ho : Monotone w) (hs : total w = T) (hp : squareSum w = T^2)
    (h0 : -T ≤ 2*w 0) (hn : price x w < 0) : ¬ WeakPass x := by
  let u := T⁻¹ • w
  have hu : Relaxed u := by
    refine ⟨fun i j hij => mul_le_mul_of_nonneg_left (ho hij) (inv_pos.mpr ht).le,
      ?_,?_,?_⟩
    · rw [show total u = _ from total_scale w T⁻¹, hs, inv_mul_cancel₀ ht.ne']
    · have he : squareSum u = (T⁻¹)^2 * squareSum w := by
        simp only [u,squareSum,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
      rw [he,hp,← mul_pow,inv_mul_cancel₀ ht.ne',one_pow]
    · change -1/2 ≤ T⁻¹ * w 0
      rw [← div_eq_inv_mul, le_div_iff₀ ht]
      linarith
  intro h
  have he : price x u = T⁻¹ * price x w := by
    simp only [price,u,Pi.smul_apply,smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  exact (mul_neg_of_pos_of_neg (inv_pos.mpr ht) hn).not_ge (he ▸ h u hu)

def radial (x : Spec) (a : ℝ) : Spec := fun i => a + total x - 9*x i

theorem radial_sum (x : Spec) (a : ℝ) : total (radial x a) = 9*a := by
  simp only [total,radial,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  norm_num
  ring

theorem radial_sq (x : Spec) (a : ℝ) :
    squareSum (radial x a) = 9*a^2 + 9*(9*squareSum x - total x ^ 2) := by
  have he (i : Fin 9) : radial x a i ^ 2 =
      (a + total x)^2 - (18*(a+total x))*x i + 81 * (x i)^2 := by unfold radial; ring
  unfold squareSum
  simp_rw [he]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  unfold total
  norm_num
  ring

theorem radial_price (x : Spec) (a : ℝ) :
    price x (radial x a) = a * total x - (9*squareSum x - total x ^ 2) := by
  have he (i : Fin 9) : x i * radial x a i = (a+total x)*x i - 9*(x i)^2 := by
    unfold radial; ring
  unfold price
  simp_rw [he]
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,total,squareSum]
  ring

theorem radial_failure {x : Spec} (ho : Antitone x) (hS : 0 < total x)
    (hl : tilt x ≤ 0) (hc : 0 < excess x) : ¬ WeakPass x := by
  unfold excess at hc
  unfold tilt at hl
  let a := Real.sqrt ((9*squareSum x - total x ^ 2)/8)
  have ha : a^2 = (9*squareSum x - total x ^ 2)/8 := Real.sq_sqrt (by nlinarith)
  have han : 0 ≤ a := Real.sqrt_nonneg _
  have hs : total x < 8*a := by nlinarith
  have hap : 0 < a := by linarith
  refine normalized_failure (w := radial x a) (T := 9*a) (by positivity) ?_
    (radial_sum x a) ?_ ?_ ?_
  · intro i j hij; unfold radial; linarith [ho hij]
  · rw [radial_sq]; linarith
  · unfold radial; linarith
  · rw [radial_price]; nlinarith

#print axioms radial_failure
end Qutrit

namespace Qutrit
def tailMass (x : Spec) := total x - x 0
def scatter (x : Spec) := 8*(squareSum x - (x 0)^2) - tailMass x ^ 2
def down (x : Spec) (a : ℝ) : Spec :=
  fun i => if i = 0 then -8*a else 3*a + tailMass x - 8*x i

theorem down_sum (x : Spec) (a : ℝ) : total (down x a) = 16*a := by
  norm_num [down,tailMass,total,Fin.sum_univ_succ]
  ring!

theorem down_sq (x : Spec) (a : ℝ) :
    squareSum (down x a) = 136*a^2 + 8*scatter x := by
  norm_num [down,scatter,tailMass,total,squareSum,Fin.sum_univ_succ]
  ring!

theorem down_price (x : Spec) (a : ℝ) :
    price x (down x a) = a*(3*total x-11*x 0) - scatter x := by
  norm_num [down,scatter,tailMass,total,squareSum,price,Fin.sum_univ_succ]
  ring!

theorem scatter_identity (x : Spec) :
    15 * scatter x - (3 * total x - 11*x 0)^2 = 15 * excess x - tilt x ^ 2 := by
  unfold scatter tailMass excess tilt
  ring

theorem down_first (x : Spec) (a : ℝ) (hs : scatter x = 15*a^2) (ha : 0 < a) :
    down x a 0 ≤ down x a 1 := by
  let d (i : Fin 9) := tailMass x - 8*x i
  have he : ∑ i : Fin 8, (d i.succ)^2 = 8*scatter x := by
    norm_num [d,tailMass,total,scatter,squareSum, Fin.sum_univ_succ]
    ring!
  have hl : (d 1)^2 ≤ 8*scatter x := by
    rw [← he]
    exact Finset.single_le_sum (f := fun i : Fin 8 => (d i.succ)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
  change -8*a ≤ 3*a + tailMass x - 8*x 1
  have hu : -(11*a) ≤ d 1 := by nlinarith
  unfold d at hu
  linarith

theorem down_failure {x : Spec} (ho : Antitone x)
    (hc : tilt x ^ 2 < 15 * excess x) : ¬ WeakPass x := by
  have hid := scatter_identity x
  have hpos : 0 < scatter x := by nlinarith [sq_nonneg (3*total x - 11*x 0)]
  let a := Real.sqrt (scatter x / 15)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have he : scatter x = 15*a^2 := by
    have hs : a^2 = scatter x / 15 := Real.sq_sqrt (by positivity)
    linarith
  have hh : 3*total x - 11*x 0 < 15*a := by nlinarith
  have htail (i j : Fin 9) (hi : i ≠ 0) (hij : i ≤ j) : down x a i ≤ down x a j := by
    have hj : j ≠ 0 := by omega
    simp only [down, if_neg hi, if_neg hj]
    linarith [ho hij]
  refine normalized_failure (w := down x a) (T := 16*a) (by positivity) ?_
    (down_sum x a) ?_ ?_ ?_
  · intro i j hij
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j; exact le_rfl
      exact (down_first x a he ha).trans (htail 1 j (by decide) (by omega))
    · exact htail i j hi hij
  · rw [down_sq]; linarith
  · simp [down]; linarith
  · rw [down_price]; nlinarith [mul_lt_mul_of_pos_left hh ha]

theorem weak_exact {x : Spec} (ho : Antitone x) (ht : 0 < total x)
    (hmax : 11*x 0 < 3*total x) :
    WeakPass x ↔ 15 * excess x ≤ (max 0 (tilt x))^2 := by
  refine ⟨fun h => ?_, weak_of_clipped ht hmax⟩
  by_contra! hn
  rcases le_total (tilt x) 0 with hl|hl
  · rw [max_eq_left hl] at hn
    exact radial_failure ho ht hl (by linarith) h
  · rw [max_eq_right hl] at hn
    exact down_failure ho hn h

#print axioms down_failure
#print axioms weak_exact
end Qutrit

namespace Qutrit
theorem weak_spike {x : Spec} (hx : Feasible x) (he : x 1 = x 8) : WeakPass x := by
  have h (i : Fin 9) (hi : 1 ≤ i) : x i = x 8 :=
    le_antisymm ((hx.1 hi).trans_eq he) (hx.1 (Fin.le_last i))
  have hh := (psd_iff hx.2.2.1.1).mp hx.2.2.1 ![1,1,0]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, H,h 6 (by decide),h 7 (by decide)] at hh
  rintro w ⟨_,hw,_,h0⟩
  have heq : price x w = x 8 + (x 0-x 8)*w 0 := by
    have e : price x w = x 8 * total w + (x 0-x 8)*w 0 := by
      have hi (i : Fin 9) : x i * w i = x 8 * w i +
          (if i = 0 then (x 0-x 8)*w 0 else 0) := by
        by_cases hz : i = 0
        · subst i; simp; ring
        · rw [h i (by omega), if_neg hz,add_zero]
      unfold price total
      simp_rw [hi]
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      simp
    rw [e,hw,mul_one]
  rw [heq]
  linarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr
    (hx.1 (by decide : (0 : Fin 9) ≤ 8)))]

theorem weak_exact_feasible {x : Spec} (hx : Feasible x) :
    WeakPass x ↔ 15 * excess x ≤ (max 0 (tilt x))^2 := by
  constructor
  · intro h
    by_contra! hn
    rcases le_total (tilt x) 0 with hl|hl
    · rw [max_eq_left hl] at hn
      have ht : 0 < total x := by
        by_cases hz : x = 0
        · simp [excess,squareSum,total,hz] at hn
        obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
        exact Finset.sum_pos' (fun i _ => hx.2.1 i)
          ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hx.2.1 i) (Ne.symm hi)⟩
      exact radial_failure hx.1 ht hl (by linarith) h
    · rw [max_eq_right hl] at hn
      exact down_failure hx.1 hn h
  · intro hc
    rcases head_limit hx with h|h
    · exact weak_of_clipped (by linarith [hx.2.1 0]) h hc
    · exact weak_spike hx h

theorem optimized_sep {x : Spec} (hx : Feasible x)
    (hc : 15 * excess x ≤ (max 0 (tilt x))^2) : ASep x :=
  weak_suffices hx ((weak_exact_feasible hx).mpr hc)

#print axioms weak_exact_feasible
#print axioms optimized_sep
end Qutrit
