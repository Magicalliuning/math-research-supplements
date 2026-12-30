import LayerLinear

/-! Perspective bounds for the first moment with arbitrary integral
exponent. The tangent parameter is rescaled at each bit restriction. -/
noncomputable section
open Finset FairCube
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n : ℕ}

def big (h : ℕ) : ℝ := 2^(4*(h+1))
def wide (h : ℕ) : ℝ := big h * (2+2^(h+2))

lemma big_pos (h : ℕ) : 0 < big h := by unfold big; positivity
lemma wide_pos (h : ℕ) : 0 < wide h := by have := big_pos h; unfold wide; positivity

lemma power_step {h : ℕ} {m k L I y u : ℝ} (hm : 1 < m) (hk : 0 ≤ k)
    (hl : 2*((h:ℝ)+1)*k ≤ L) (hy : 0 < y)
    (ha : ∀ x : ℝ, 0 < x →
      x^h*(2*(m-1)*I) ≤ big h*(2*m*k-L+x^(h+1)*(2*m*u))) :
    y^h*I ≤ big h*(k+y^(h+1)*u) := by
  have hm₀ : 0 < m := by linarith
  let r := 1-1/m
  have hr : 0 < r := sub_pos.mpr ((div_lt_iff₀ hm₀).mpr (by linarith))
  have he : m*r=m-1 := by unfold r; field_simp
  have hb : 1-((h:ℝ)+1)/m ≤ r^(h+1) := by
    have h₁ := one_add_mul_le_pow (by linarith only [hr,show r = 1-1/m from rfl] :
      (-2:ℝ) ≤ -(1/m)) (h+1)
    simpa only [Nat.cast_add,Nat.cast_one,mul_neg,mul_one_div,← sub_eq_add_neg,r] using h₁
  have hc : 2*m*k-L ≤ 2*m*r^(h+1)*k := by
    have hs := (le_div_iff₀ hm₀).mp
      (show 1-r^(h+1) ≤ ((h:ℝ)+1)/m by linarith only [hb])
    linarith only [hl,mul_le_mul_of_nonneg_right hs hk]
  have hd := ha (r*y) (by positivity)
  rw [mul_pow,mul_pow,← he] at hd
  apply le_of_mul_le_mul_left _ (show 0 < 2*m*r^(h+1) by positivity)
  have hu := mul_le_mul_of_nonneg_left hc (big_pos h).le
  rw [pow_succ r] at hd hu ⊢
  linarith only [hd,hu]

theorem power_tangent (s : Fin n) (W R : Edges n) (h : ℕ) (y : ℝ) (hy : 0 < y) :
    y^h*total R W components ≤ big h*(components W+y^(h+1)*avg R W components) := by
  have law := region_law s
  have hb : 1 ≤ big h := one_le_pow₀ (by norm_num)
  induction R using Finset.strongInductionOn generalizing W y with
  | _ R ih =>
    have hu := law.mean R W
    have hk := law.unit W
    have hp : 0 < avg R W components := by linarith
    have hq : 0 < components W := by linarith
    have hi : total R W components ≤ components W := by linarith only [law.basic R W,hp]
    rcases le_or_gt y 1 with hs|hs
    · have h₁ := mul_le_mul (pow_le_one₀ hy.le hs (n := h)) hi (law.total_nn R W) zero_le_one
      linarith only [h₁,mul_le_mul_of_nonneg_right hb hq.le,
        show 0 ≤ big h*y^(h+1)*avg R W components from
          mul_nonneg (mul_nonneg (big_pos h).le (by positivity)) hp.le]
    by_cases hl : 2*((h:ℝ)+1)*components W ≤ (∑ e ∈ R, drop components W e)
    · have hm : 1 < (R.card:ℝ) := by
        linarith only [law.total_drop R W,hl,hk,mul_nonneg (Nat.cast_nonneg (α := ℝ) h) hq.le]
      apply power_step hm hq.le hl hy
      intro x hx
      have aux (e) (he : e ∈ R) :
          x^h*(total (R.erase e) W components + total (R.erase e) (insert e W) components) ≤
            big h * (2*components W-drop components W e+x^(h+1)*(2*avg R W components)) := by
        rw [← FairCube.split W components he,drop]
        linarith only [ih _ (erase_ssubset he) W x hx,ih _ (erase_ssubset he) (insert e W) x hx]
      have hh := sum_le_sum aux
      rw [← mul_sum,all_totals,← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,
        sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
      linarith only [hh]
    have hk' : components W ≤ big h * avg R W components := by
      have hb' := sparse_bound R W (4*(h+1))
      rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hb'
      unfold big
      linarith only [hb',hl]
    have hh := mul_le_mul_of_nonneg_left (hi.trans hk') (pow_nonneg hy.le h)
    have ha := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hs.le (show h ≤ h+1 by omega)) (mul_nonneg (big_pos h).le hp.le)
    linarith only [hh,ha,mul_nonneg (big_pos h).le hq.le]

theorem power_pick (s : Fin n) (W R : Edges n) (h : ℕ) {y : ℝ} (hy : 0 < y)
    (hm : avg R W components ≤ R.card)
    (hv : y^(h+1)*avg R W components ≤ 2^(h+2)*R.card) :
    ∃ e ∈ R, 0 ≤ jump R W components e ∧ y^h*jump R W components e ≤ wide h := by
  have h₁ := (region_law s).mean R W
  have hp : 0 < (R.card:ℝ) := by linarith only [hm,h₁]
  obtain ⟨e,he,ha⟩ := exists_min_image R (jump R W components)
    (card_pos.mp (by exact_mod_cast hp))
  refine ⟨e,he,((region_law s).half he W).1,?_⟩
  have ht : (R.card:ℝ)*jump R W components e ≤ total R W components := by
    have hh := sum_le_sum ha
    rwa [sum_const,nsmul_eq_mul] at hh
  have hb : components W+y^(h+1)*avg R W components ≤ (2+2^(h+2))*(R.card:ℝ) := by
    linarith only [hm,hv,(region_law s).start_le R W]
  apply le_of_mul_le_mul_left _ hp
  unfold wide
  linarith only [mul_le_mul_of_nonneg_left ht (pow_nonneg hy.le h),
    power_tangent s W R h y hy,mul_le_mul_of_nonneg_left hb (big_pos h).le]

#print axioms power_tangent
#print axioms power_pick
end OMA.S_half_connected_spanning_subgraphs.CutFlower
