import Separation

namespace TernaryGap

/-- The lower endpoint is a multiple of 3^(k+1). -/
def Diff (t A C : ℕ) : Prop :=
  ∃ k<t, (C=A+3^k ∧ 3^(k+1)∣A) ∨ (A=C+3^k ∧ 3^(k+1)∣C)

theorem defect {t A B C : ℕ} (ha : Block t A) (hb : Block t B) (hc : Block t C)
    (h : A+C=2*B+1) : Diff t A C := by
  induction t generalizing A B C with
  | zero =>
    have := ha.half
    have := hc.half
    omega
  | succ t ih =>
    have hd := ha.1.digit
    have hd' := hb.1.digit
    have hd'' := hc.1.digit
    by_cases h0 : B%3=0
    · obtain ⟨hu,hv⟩ := ha.drop.equal hb.drop hc.drop (by omega)
      refine ⟨0,by omega,?_⟩
      simp only [pow_zero]
      omega
    · have hu : A=3*(A/3) := by omega
      have hv : C=3*(C/3) := by omega
      obtain ⟨k,hk,he⟩ := ih ha.drop hb.drop hc.drop (by omega)
      refine ⟨k+1,by omega,?_⟩
      rcases he with ⟨h1,h2⟩|⟨h1,h2⟩
      · left
        rw [hu,hv,h1,pow_succ' 3 (k+1),pow_succ' 3 k]
        rw [pow_succ' 3 k] at h2
        exact ⟨by ring,mul_dvd_mul (dvd_refl _) h2⟩
      · right
        rw [hu,hv,h1,pow_succ' 3 (k+1),pow_succ' 3 k]
        rw [pow_succ' 3 k] at h2
        exact ⟨by ring,mul_dvd_mul (dvd_refl _) h2⟩

theorem defect_size {t A C : ℕ} (ha : Block t A) (h : Diff t A C) :
    3*A≤3^t+C ∧ (0<A → C≤2*A) := by
  have h1 := ha.half
  obtain ⟨k,hk,he⟩ := h
  rcases he with ⟨rfl,hd⟩|⟨rfl,hd⟩
  · refine ⟨by omega,?_⟩
    intro hh
    have := Nat.le_of_dvd hh hd
    rw [pow_succ] at this
    omega
  · have hp : 3^(k+1) ∣ 3^t-2*C :=
      Nat.dvd_sub (pow_dvd_pow _ hk) (dvd_mul_of_dvd_right hd _)
    have hh := Nat.le_of_dvd (by omega : 0<3^t-2*C) hp
    rw [pow_succ] at hh
    omega

theorem carry_two {t A B C : ℕ} (ha : Block t A) (hb : Block t B) (hc : Block t C)
    (h3 : 3∣A) (h : A+C=2*B+2) :
    4*A≤3^t+2*B+1 ∧ (0<A → B≤2*A) ∧
    (A=0 → ∃ k<t, 0<k ∧ C=3^k+1) := by
  cases t with
  | zero => have := ha.half;have := hc.half;omega
  | succ t =>
    have hd := ha.1.digit
    have hd' := hb.1.digit
    have hd'' := hc.1.digit
    have hf := defect ha.drop hb.drop hc.drop (by omega)
    have hs := defect_size ha.drop hf
    have hq : A/3+C/3=2*(B/3)+1 := by omega
    have hD : B%3=1 ∧ C%3=1 := by omega
    rw [pow_succ]
    refine ⟨by omega,fun hh => ?_,?_⟩
    · have := hs.2 (by omega)
      omega
    · intro h0
      obtain ⟨k,hk,he⟩ := hf
      have hp : 0<(3:ℕ)^k := by positivity
      exact ⟨k+1,by omega,by omega,by rw [pow_succ];omega⟩

theorem complement_block {t B : ℕ} (hb : Block t B) :
    ∃ V : ℕ, Block t V ∧ 2*(B+V)+1=3^t := by
  induction t generalizing B with
  | zero =>
    have := hb.half
    exact ⟨0,⟨by intro i hi;omega,by decide⟩,by omega⟩
  | succ t ih =>
    obtain ⟨V,hv,he⟩ := ih hb.drop
    have := hb.1.digit
    refine ⟨3*V+(1-B%3),⟨?_,?_⟩,?_⟩
    · intro i hi
      cases i with
      | zero => rw [pow_zero,Nat.div_one];omega
      | succ i =>
        rw [pow_succ',←Nat.div_div_eq_div_mul,show (3*V+(1-B%3))/3=V by omega]
        exact hv.1 i (by omega)
    · have := hv.2;rw [pow_succ];omega
    · rw [pow_succ];omega

end TernaryGap
