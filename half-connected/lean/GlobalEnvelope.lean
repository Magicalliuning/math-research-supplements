import GlobalRound
import GlobalLabels

noncomputable section
open Finset Real
open scoped Classical
namespace BitEntropy

variable {E ι : Type*} [DecidableEq E] [Fintype ι] {A : Finset E → Prop}
  {D : ι → Finset E} {B : ι → Finset E → Prop} {F : Finset E} {r : ℕ}

lemma extra_price (h : Rules A D B) (hw : Wide F D B r) (hr : 1 ≤ r) :
    theta r * (∑ i, cnt F ∅ (B i))+ (1/(7*((2:ℝ)^r-1)))*Other F D B r ≤
      potential F.card (cnt F ∅ A) := by
  apply le_trans _ (entropy h F ∅ (by simp))
  unfold Other
  rw [mul_sum,mul_sum,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rcases (cnt_nonneg F ∅ (B i)).eq_or_lt with hz|hp
  · simp [← hz]
  by_cases hi : i ∉ live F D B r
  · rw [if_pos hi]
    have he : r+1 ≤ (F ∩ D i).card := by
      have hn : (F ∩ D i).card ≠ r :=
        fun he => hi (mem_filter.mpr ⟨mem_univ i,hp,he⟩)
      have := hw i hp
      omega
    have hc := increasing he
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hc,theta_price r hr]) hp.le
  · rw [if_neg hi,add_zero]
    exact mul_le_mul_of_nonneg_right (increasing (hw i hp)) hp.le

lemma shared_price (h : Rules A D B) (hw : Wide F D B r) (hr : 1 ≤ r)
    (hd : Distinguish F A D B) (ha : ¬Apart F D B r) :
    theta r * (∑ i, cnt F ∅ (B i))+cnt F ∅ A/(7*((2:ℝ)^r-1)^2) ≤
      potential F.card (cnt F ∅ A) := by
  unfold Apart at ha
  push Not at ha
  obtain ⟨i,hi,j,hj,hne,hh⟩ := ha
  obtain ⟨e,hei,hej⟩ := Finset.not_disjoint_iff.mp hh
  obtain ⟨he,hi'⟩ := mem_inter.mp hei
  have hj' := (mem_inter.mp hej).2
  obtain ⟨hi₁,hi₂⟩ := (mem_filter.mp hi).2
  obtain ⟨hj₁,hj₂⟩ := (mem_filter.mp hj).2
  have hc := shared_controller h hi' hj' hi₂ hj₂ (by
    intro z hz
    obtain ⟨hz,hh⟩ := mem_filter.mp hz
    rw [empty_union] at hh
    have hz' := (mem_powerset.mp hz).trans (erase_subset e F)
    have wrap {k : ι} (hv : (z ∩ D k).Nonempty) : ((F ∩ D k) ∩ z).Nonempty := by
      obtain ⟨a,ha⟩ := hv
      obtain ⟨hz₁,hz₂⟩ := mem_inter.mp ha
      exact ⟨a,mem_inter.mpr ⟨mem_inter.mpr ⟨hz' hz₁,hz₂⟩,hz₁⟩⟩
    exact (hd i j hi₁ hj₁ hne z hz' e hh.2).imp wrap wrap)
  cases r with
  | zero => omega
  | succ j => exact first_surplus h he hw hc

lemma large_price (h : Rules A D B) (hw : Wide F D B r) (hr : 1 ≤ r)
    (hc : cnt F ∅ A ≤ ((2:ℝ)^r-1)*Other F D B r) :
    theta r * (∑ i, cnt F ∅ (B i))+cnt F ∅ A/(7*((2:ℝ)^r-1)^2) ≤
      potential F.card (cnt F ∅ A) := by
  have hd : 0 < (2:ℝ)^r-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  apply le_trans _ (extra_price h hw hr)
  apply add_le_add_right
  field_simp
  exact hc

/-- The exact polygonal upper envelope, for the mass of all labels. -/
theorem global_envelope (h : Rules A D B) (hw : Wide F D B r) (hr : 1 ≤ r)
    (hd : Distinguish F A D B) (hc : 0 < cnt F ∅ A) (u : ℝ) :
    ∃ j : ℕ, (∑ i, cnt F ∅ (B i))+u*cnt F ∅ A ≤
      (2:ℝ)^F.card * line (2^r-1) u j := by
  let d : ℝ := 2^r-1
  let m := (live F D B r).card
  have hd' : 0 < d := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have hN : 0 < (2:ℝ)^F.card := by positivity
  have he : d+1 = (2:ℝ)^r := by unfold d; ring
  have far (hp : theta r*(∑ i, cnt F ∅ (B i))+cnt F ∅ A/(7*d^2) ≤
      potential F.card (cnt F ∅ A)) :
      ∃ j : ℕ, (∑ i, cnt F ∅ (B i))+u*cnt F ∅ A ≤ (2:ℝ)^F.card * line d u j := by
    have hh : theta r = d*(log (d+1)-log d) := by rw [he]; rfl
    rw [hh] at hp
    have hp' := precise_round (u := u) hd' (sum_nonneg fun i _ => cnt_nonneg F ∅ (B i))
      hc hN (by rw [log_pow]; exact hp)
    obtain ⟨j,hj⟩ := hp'
    exact ⟨j,hj.le⟩
  by_cases ha : Apart F D B r
  · by_cases hh : cnt F ∅ A ≤ d*Other F D B r
    · exact far (large_price h hw hr hh)
    have h₁ : cnt F ∅ A + Other F D B r ≤ 2^F.card*(d/(d+1))^m := by
      rw [he]
      exact live_bound h hw hr hd ha
    have h₂ : d*((∑ i, cnt F ∅ (B i))-Other F D B r) ≤ (m:ℝ)*cnt F ∅ A :=
      live_cap h F r
    have h₃ : 0 ≤ Other F D B r := sum_nonneg fun i _ => cnt_nonneg _ _ _
    refine near_integer (m := m) hd' hN hc.le (by linarith only [h₁,h₃]) ?_ ?_
    · have ht : (∑ i, cnt F ∅ (B i))-Other F D B r ≤ (m:ℝ)/d*cnt F ∅ A := by
        field_simp
        linarith only [h₂]
      linarith only [ht,h₁]
    · linarith only [hh,h₂]
  exact far (shared_price h hw hr hd ha)

#print axioms extra_price
#print axioms shared_price
#print axioms global_envelope
end BitEntropy
