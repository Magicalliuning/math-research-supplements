import BitStrength
import CubeEntropy

/-! Start with the prescribed common edge, then reveal all other bits.
When a cut has more than the global minimum, the ordinary charge of the
first bit only decreases. -/
noncomputable section
open Finset
open scoped Classical
namespace BitEntropy
variable {E ι : Type*} [DecidableEq E] [Fintype ι] {A : Finset E → Prop}
  {D : ι → Finset E} {B : ι → Finset E → Prop} {R F : Finset E} {e : E} {j : ℕ}

lemma step_anti {j k : ℕ} (hle : j ≤ k) :
    theta (k+1)-theta k ≤ theta (j+1)-theta j := by
  have h₁ : 0 ≤ (2:ℝ)^j-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have h₂ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hle
  have ha := allocate k h₁ (by positivity : 0 ≤ (2:ℝ)^j)
    (by rw [pow_succ,show (2:ℝ)^j-(2^j-1)=1 by ring]; linarith)
  rw [show (2:ℝ)^j-(2^j-1)=1 by ring,mul_one,← theta_step] at ha
  exact ha

def Wide (F : Finset E) (D : ι → Finset E) (B : ι → Finset E → Prop) (r : ℕ) :=
  ∀ i, 0 < cnt F ∅ (B i) → r ≤ (F ∩ D i).card

theorem min_price {r : ℕ} (hw : Wide F D B r) :
    theta r * (∑ i, cnt F ∅ (B i)) ≤ ∑ i, theta (F ∩ D i).card*cnt F ∅ (B i) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rcases (cnt_nonneg F ∅ (B i)).eq_or_lt with he|hp
  · simp [← he]
  exact mul_le_mul_of_nonneg_right (increasing (hw i hp)) hp.le

private lemma reveal (h : Rules A D B) (he : e ∉ R)
    (hw : Wide (insert e R) D B (j+1)) :
    ∑ i, theta (insert e R ∩ D i).card*cnt (insert e R) ∅ (B i) ≤
      (potential R.card (cnt R ∅ A) + potential R.card (cnt R (insert e ∅) A)) +
      (theta (j+1)-theta j) * cnt R ∅ (pivot A e) := by
  have hmono : 0 ≤ theta (j+1)-theta j := sub_nonneg.mpr (increasing (Nat.le_succ _))
  have hh := add_le_add
    (add_le_add (entropy h R ∅ (by simp)) (entropy h R (insert e ∅) (by simp [he])))
    (mul_le_mul_of_nonneg_left (pivotal_total h R ∅ e) hmono)
  apply le_trans _ hh
  rw [mul_sum,sum_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : e ∈ D i
  · have hw' := hw i
    rw [if_pos hi,cnt_split ∅ he,no_open h hi,add_zero,
      insert_inter_of_mem hi,card_insert_of_notMem (by simp [he])]
    rw [cnt_split ∅ he,no_open h hi,add_zero,insert_inter_of_mem hi,
      card_insert_of_notMem (by simp [he])] at hw'
    rcases (cnt_nonneg R ∅ (B i)).eq_or_lt with hz|hp
    · simp [← hz]
    have hz := step_anti (Nat.succ_le_succ_iff.mp (hw' hp))
    linarith only [mul_le_mul_of_nonneg_right hz hp.le]
  · rw [if_neg hi,insert_inter_of_notMem hi,cnt_split ∅ he]
    exact le_of_eq (by ring)

theorem first_surplus (h : Rules A D B) (he : e ∈ F)
    (hw : Wide F D B (j+1))
    (hs : 4*cnt F ∅ A ≤ 3*((2:ℝ)^(j+1)-1)*cnt (F.erase e) ∅ (pivot A e)) :
    theta (j+1)*(∑ i, cnt F ∅ (B i))+cnt F ∅ A/(7*((2:ℝ)^(j+1)-1)^2) ≤
      potential F.card (cnt F ∅ A) := by
  have hn := notMem_erase e F
  let R := F.erase e
  have hf : insert e R = F := insert_erase he
  rw [← delta h.mono] at hs
  have heq : cnt F ∅ A = cnt R ∅ A + cnt R (insert e ∅) A := by
    rw [← cnt_split ∅ hn,hf]
  rw [heq] at hs
  have hb := bonus (j := j) (cnt_nonneg R ∅ A) (cnt_nonneg R (insert e ∅) A) hs
  have hp := min_price hw
  have hp' := reveal (j := j) h hn (by rwa [hf])
  rw [hf,← delta h.mono] at hp'
  have hk : F.card = R.card+1 := by
    rw [← card_insert_of_notMem hn,hf]
  rw [heq,hk,split]
  linarith only [hp,hp',hb]

#print axioms step_anti
#print axioms first_surplus
end BitEntropy
