import Mathlib

/-! Exact error comparison and the full elementary Pell obstruction. -/
namespace A402459.TwoEnds

theorem two_ends (T U V : ℤ)
    (h₁ : T-1 ∣ U-V) (h₂ : T+1 ∣ U+V) (h : |U|+|V|<T-1) :
    U=0 ∧ V=0 := by
  have hU := le_abs_self U
  have hV := le_abs_self V
  have hU' := neg_le_abs U
  have hV' := neg_le_abs V
  have a := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h₁ (by omega)
  have b := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h₂ (by omega)
  omega

theorem error_bound (T D Z P U V : ℤ) (ht : 1<T)
    (h₀ : D*Z=P+U) (hd : 2 ∣ D) (hp : ¬ 2 ∣ P)
    (h₁ : T-1 ∣ U-V) (h₂ : T+1 ∣ U+V)
    (h : T*(|U|+|V|) ≤ 44*D) : T*(T-1) ≤ 44*D := by
  by_contra! he
  have hh : |U|+|V|<T-1 := by
    by_contra! hh
    nlinarith
  have hx := (two_ends T U V h₁ h₂ hh).1
  rw [hx,add_zero] at h₀
  exact hp (h₀ ▸ dvd_mul_of_dvd_left hd Z)

theorem sign_change (T Z : ℤ) (hz : T ∣ Z+1) : T ∣ (T^2-1)*Z-1 := by
  obtain ⟨n,hn⟩ := hz
  refine ⟨T*Z-n,?_⟩
  linear_combination -hn

theorem sign_counterexample : 15 ∣ (4:ℤ)^2-1 ∧ ¬15 ∣ (4:ℤ)+1 ∧ ¬15 ∣ (4:ℤ)-1 := by
  decide

theorem gap_large (q : ℕ) (hq : 7 ≤ q) :
    44*2^(2*q+1) < 3^q*(3^q-1 : ℕ) := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show 2*(n+1)+1=2*n+1+2 by omega, pow_add, pow_succ (3:ℕ)]
    have hp : 1 ≤ 3^n := Nat.one_le_pow _ _ (by decide)
    have ht : 3^n*3-1=(3^n-1)*3+2 := by omega
    rw [ht]
    nlinarith

theorem gap_five : 44*2^10 < 3^5*(3^5-1 : ℕ) := by decide

theorem pell_step (A B : ℤ) (ha : 0≤A) (hb : 5≤B)
    (h : A^2-52*B^2= -3) :
    0 < 649*B-90*A ∧ 649*B-90*A < B ∧
    (649*A-4680*B)^2-52*(649*B-90*A)^2= -3 ∧
    (649*A-4680*B)^2 % 9 = A^2 % 9 := by
  have h₁ : (649*B)^2 > (90*A)^2 := by nlinarith [sq_nonneg B]
  have h₂ : (90*A)^2 > (648*B)^2 := by nlinarith
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · linear_combination h
  · have hs : 649*A-4680*B ≡ A [ZMOD 9] := by unfold Int.ModEq; omega
    exact hs.pow 2

theorem pell_small (A B : ℤ) (ha : 0≤A) (hb : 0≤B) (hs : B<5)
    (h : A^2-52*B^2= -3) : A^2%9=4 := by
  have hgap (n : ℤ) : (A-n)*(A-(n+1))≥0 := by
    rcases le_or_gt A n with hle|hgt
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  interval_cases B
  · nlinarith
  · have h₁ : A^2=49 := by linarith
    rw [h₁]
    decide
  · nlinarith [hgap 14]
  · nlinarith [hgap 21]
  · nlinarith [hgap 28]

theorem pell (A B : ℤ) (h : A^2-52*B^2= -3) : A^2%9=4 := by
  suffices aux : ∀ n : ℕ, ∀ a b : ℤ, 0≤a → 0≤b → b.toNat=n →
      a^2-52*b^2= -3 → a^2%9=4 by
    simpa only [sq_abs] using aux |B|.toNat |A| |B| (abs_nonneg _) (abs_nonneg _) rfl
      (by rw [sq_abs,sq_abs]; exact h)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b ha hb hn he
    rcases lt_or_ge b 5 with hs|hs
    · exact pell_small a b ha hb hs he
    obtain ⟨hp,hl,hh,hm⟩ := pell_step a b ha hs he
    have step := ih (649*b-90*a).toNat (by omega) |649*a-4680*b| (649*b-90*a)
      (abs_nonneg _) hp.le rfl (by rw [sq_abs]; exact hh)
    rw [sq_abs,hm] at step
    exact step

theorem no_thirteen (X Y : ℤ) (hx : 9 ∣ X) : X^2+X+1 ≠ 13*Y^2 := by
  intro h
  have hh := pell (2*X+1) Y (by nlinarith)
  have hm : 2*X+1 ≡ 1 [ZMOD 9] := by unfold Int.ModEq; omega
  have hm₂ : (2*X+1)^2%9=1^2%9 := hm.pow 2
  rw [hm₂] at hh
  norm_num at hh

theorem excluded_power (q : ℕ) (hq : 2 ≤ q) (Y : ℤ) :
    (3^q : ℤ)^2+3^q+1 ≠ 13*Y^2 := by
  apply no_thirteen
  exact (show (9:ℤ)=3^2 by decide) ▸ pow_dvd_pow (3:ℤ) hq

theorem three_example : (3:ℤ)^2+3+1=13*1^2 := by decide

#print axioms two_ends
#print axioms error_bound
#print axioms sign_change
#print axioms sign_counterexample
#print axioms gap_large
#print axioms gap_five
#print axioms pell_step
#print axioms pell_small
#print axioms pell
#print axioms no_thirteen
#print axioms excluded_power
#print axioms three_example
end A402459.TwoEnds
