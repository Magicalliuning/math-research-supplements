import ScreenPlane

/-!
The signed sum of gaps in a finite family of slopes is the integral of
a difference of two crossing counts. Endpoints form a finite null set.
-/
open Set MeasureTheory Filter
noncomputable section
namespace V13.Screen

def cuts (p q : ℝ) : ℝ := if p*q<0 then 1 else 0
def sense (p q : ℝ) : ℝ := if p*q<0 then 1 else -1
def layer (p q a b : ℝ) := (Ioo (min a b) (max a b)).indicator (fun _ => sense p q)

theorem inside {a b t : ℝ} :
    t ∈ Ioo (min a b) (max a b) ↔ (a-t)*(b-t)<0 := by
  rw [mem_Ioo,min_lt_iff,lt_max_iff,mul_neg_iff]
  simp only [sub_pos,sub_neg]
  constructor
  · rintro ⟨u|u,v|v⟩
    · exact (u.not_gt v).elim
    · exact .inr ⟨u,v⟩
    · exact .inl ⟨v,u⟩
    exact (u.not_gt v).elim
  rintro (⟨u,v⟩|⟨u,v⟩)
  · exact ⟨.inr v,.inl u⟩
  exact ⟨.inl u,.inr v⟩

theorem change {p q a b t : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (ha : t ≠ a) (hb : t ≠ b) :
    layer p q a b t = cuts p q - cuts (p*(a-t)) (q*(b-t)) := by
  have n := mul_ne_zero hp hq
  have h := mul_ne_zero (sub_ne_zero.mpr ha.symm) (sub_ne_zero.mpr hb.symm)
  rw [layer,cuts,cuts,mul_mul_mul_comm p (a-t) q (b-t)]
  rcases h.lt_or_gt with e|e
  · rw [indicator_of_mem (inside.mpr e),sense]
    rcases n.lt_or_gt with k|k
    · rw [if_pos k,if_pos k,if_neg (mul_pos_of_neg_of_neg k e).not_gt];norm_num
    rw [if_neg k.not_gt,if_neg k.not_gt,if_pos (mul_neg_of_pos_of_neg k e)];norm_num
  rw [indicator_of_notMem (mt inside.mp e.not_gt)]
  rcases n.lt_or_gt with k|k
  · rw [if_pos k,if_pos (mul_neg_of_neg_of_pos k e),sub_self]
  rw [if_neg k.not_gt,if_neg (mul_pos k e).not_gt,sub_self]

theorem layerIntegrable (p q a b : ℝ) : Integrable (layer p q a b) volume :=
  (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const measure_Ioo_lt_top.ne)

theorem layerIntegral (p q a b : ℝ) :
    ∫ t, layer p q a b t = sense p q * |a-b| := by
  rw [layer,integral_indicator measurableSet_Ioo,setIntegral_const,Real.volume_real_Ioo,
    smul_eq_mul,mul_comm]
  congr 1
  rcases le_total a b with h|h
  · rw [max_eq_right h,min_eq_left h,max_eq_left (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  rw [max_eq_left h,min_eq_right h,max_eq_left (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr h)]

theorem sumGaps {τ : Type} [Fintype τ] (p q a b : τ → ℝ)
    (nz : ∀ i, p i ≠ 0 ∧ q i ≠ 0)
    (count : ∀ t, (∀ i, t ≠ a i ∧ t ≠ b i) →
      ∑ i, cuts (p i*(a i-t)) (q i*(b i-t)) ≤ ∑ i, cuts (p i) (q i)) :
    0 ≤ ∑ i, sense (p i) (q i) * |a i-b i| := by
  have reg : ∀ᵐ t : ℝ, ∀ i, t ≠ a i ∧ t ≠ b i := by
    have each (x : ℝ) : ∀ᵐ t : ℝ, t ≠ x := by
      rw [ae_iff]
      simp
    exact eventually_all.mpr fun i => (each _).and (each _)
  have nn : 0 ≤ ∫ t, ∑ i, layer (p i) (q i) (a i) (b i) t := by
    apply integral_nonneg_of_ae
    filter_upwards [reg] with t good
    change 0 ≤ ∑ i, layer (p i) (q i) (a i) (b i) t
    have e (i : τ) := change (nz i).1 (nz i).2 (good i).1 (good i).2
    simp_rw [e,Finset.sum_sub_distrib]
    exact sub_nonneg.mpr (count t good)
  rw [integral_finsetSum _ (fun _ _ => layerIntegrable _ _ _ _)] at nn
  simpa only [layerIntegral] using nn

end V13.Screen
#print axioms V13.Screen.change
#print axioms V13.Screen.layerIntegral
#print axioms V13.Screen.sumGaps
