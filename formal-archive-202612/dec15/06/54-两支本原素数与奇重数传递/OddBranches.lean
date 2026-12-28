import Mathlib

namespace A402459.OddBranches

theorem factor (W : ℤ) :
    (3*W^2+3*W+1)*(3*W^2-3*W+1) = (3*W^2)^2-3*W^2+1 := by ring

theorem no_square (W Y e : ℤ) (k : ℕ) (hw : 3≤W) (hk : 3*W=3^k)
    (he : e=1 ∨ e= -1) : 3*W^2+e*3*W+1 ≠ Y^2 := by
  intro h
  have hy : 1 < |Y| ∧ |Y| < 3*W-1 := by
    have h₁ : 1 < |Y|^2 ∧ |Y|^2 < (3*W-1)^2 := by
      rw [sq_abs]
      rcases he with he|he <;> rw [he] at h <;> constructor <;> nlinarith
    have := abs_nonneg Y
    constructor <;> nlinarith
  have hd : (3:ℤ)^k ∣ (|Y|-1)*(|Y|+1) := by
    rw [← hk]
    refine ⟨W+e,?_⟩
    rw [show (|Y|-1)*(|Y|+1) = Y^2-1 by nlinarith [sq_abs Y]]
    rw [←h]
    ring
  have hp : Prime (3:ℤ) := by rw [Int.prime_iff_natAbs_prime]; decide
  by_cases hd₁ : (3:ℤ) ∣ |Y|-1
  · have hn : ¬ (3:ℤ) ∣ |Y|+1 := by omega
    have hl := Int.le_of_dvd (by omega : 0 < |Y|-1)
      (hp.pow_dvd_of_dvd_mul_right k hn hd)
    omega
  · have hl := Int.le_of_dvd (by omega : 0 < |Y|+1)
      (hp.pow_dvd_of_dvd_mul_left k hd₁ hd)
    omega

theorem pell_step (A Y : ℤ) (ha : 0≤A) (hy : 2≤Y)
    (h : A^2-84*Y^2= -3) :
    0<55*Y-6*A ∧ 55*Y-6*A<Y ∧
    (55*A-504*Y)^2-84*(55*Y-6*A)^2= -3 ∧
    (9 ∣ 55*A-504*Y ↔ 9 ∣ A) := by
  have h₁ : (55*Y)^2 > (6*A)^2 := by nlinarith [sq_nonneg Y]
  have h₂ : (6*A)^2 > (54*Y)^2 := by nlinarith
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · linear_combination h
  · omega

theorem pell (A Y : ℤ) (h : A^2-84*Y^2= -3) : 9 ∣ A := by
  suffices aux : ∀ n : ℕ, ∀ a b : ℤ, 0≤a → 0≤b → b.toNat=n →
      a^2-84*b^2= -3 → 9 ∣ a by
    simpa using aux |Y|.toNat |A| |Y| (abs_nonneg _) (abs_nonneg _) rfl
      (by rw [sq_abs,sq_abs]; exact h)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b ha hb hn he
    rcases lt_or_ge b 2 with hs|hs
    · interval_cases b
      · nlinarith
      · have : a=9 := by nlinarith
        omega
    obtain ⟨hp,hl,hh,hm⟩ := pell_step a b ha hs he
    have step := ih (55*b-6*a).toNat (by omega) |55*a-504*b| (55*b-6*a)
      (abs_nonneg _) hp.le rfl (by rw [sq_abs]; exact hh)
    apply hm.mp
    simpa using step

theorem no_seven (W Y e : ℤ) (hw : 3 ∣ W) (he : e=1 ∨ e= -1) :
    3*W^2+e*3*W+1 ≠ 7*Y^2 := by
  intro h
  have ha : 9 ∣ 3*(2*W+e) := by
    apply pell _ Y
    rcases he with h₁|h₁ <;> rw [h₁] at h ⊢ <;> nlinarith
  omega

theorem boundary : (3:ℤ)*1^2-3*1+1=1^2 ∧ (3:ℤ)*1^2+3*1+1=7*1^2 := by decide

theorem distinct (W p : ℤ) (hp : 1<p)
    (h₁ : p ∣ 3*W^2+3*W+1) (h₂ : p ∣ 3*W^2-3*W+1) : False := by
  have h₃ : p ∣ 2 := by
    have ha := dvd_mul_of_dvd_left h₁ (1-W)
    have hb := dvd_mul_of_dvd_left h₂ (1+W)
    have hz : (3*W^2+3*W+1)*(1-W)+(3*W^2-3*W+1)*(1+W)=2 := by ring
    exact hz ▸ dvd_add ha hb
  have ht := Int.le_of_dvd (by decide : (0:ℤ)<2) h₃
  have hz : p=2 := by omega
  rw [hz] at h₁
  have he : 2 ∣ W*(W+1) := by
    rcases Int.even_or_odd W with he|he
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _
    · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp he.add_one) _
  have hh : 2 ∣ 3*W^2+3*W := by
    rw [show 3*W^2+3*W=3*(W*(W+1)) by ring]
    exact dvd_mul_of_dvd_right he 3
  omega

theorem replace_step {S R : Finset ℕ} (p r z : ℕ) (hp : p ∈ S) (hr : r ∉ S)
    (h₁ : S.erase p ⊆ R) (h₂ : r ∈ R) (h₃ : z ∈ R) (hz : z ∉ S) (hne : r ≠ z) :
    S.card+1 ≤ R.card := by
  have hs : insert z (insert r (S.erase p)) ⊆ R :=
    Finset.insert_subset h₃ (Finset.insert_subset h₂ h₁)
  have hcard := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem (by simp [Ne.symm hne,hz]),
      Finset.card_insert_of_notMem (by simp [hr]),Finset.card_erase_of_mem hp] at hcard
  have := Finset.card_pos.mpr (show S.Nonempty from ⟨p,hp⟩)
  omega

theorem exact_loss : (3^3-1 : ℕ)%13=0 ∧ (3^3-1 : ℕ)%13^2≠0 ∧
    (3^39-1 : ℕ)%13^2=0 ∧ (3^39-1 : ℕ)%13^3≠0 := by decide

theorem five_step : (3^5+1 : ℕ)=4*61 ∧ Nat.Prime 61 := by norm_num

#print axioms factor
#print axioms no_square
#print axioms pell_step
#print axioms pell
#print axioms no_seven
#print axioms boundary
#print axioms distinct
#print axioms replace_step
#print axioms exact_loss
#print axioms five_step
end A402459.OddBranches
