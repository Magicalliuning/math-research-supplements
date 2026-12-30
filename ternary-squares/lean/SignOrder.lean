import Repunit105

namespace HalfRuns
namespace Grow

/-- The numerator F is kept unreduced, with denominator 3^(2n)-1.
This is the same return test as order modulo the reduced denominator. -/
def SignedReturn (n F m : ℕ) : Prop := 3^(2*n)-1 ∣ F*(3^m-1)

structure SignedStrong (h F : ℕ) : Prop where
  large : ∀ u : ℕ, 0<u → 3^(210*h)-1 ∣ F*u → 3^(102*h)<u
  full : ∀ m : ℕ, SignedReturn (105*h) F m ↔ 210*h ∣ m

structure Witness (H F r s : ℕ) : Prop where
  lo : H^51<r
  hi : H^51<s
  pos : r ∣ H^105-1
  neg : s ∣ H^105+1
  cop : r.Coprime s
  free : (r*s).Coprime F

theorem Witness.product {h F r s : ℕ} (w : Witness (3^h) F r s) :
    3^(102*h)<r*s ∧ r*s ∣ 3^(210*h)-1 := by
  let K := (3^h)^105
  have hk : 0<K := by unfold K;positivity
  constructor
  · have hp : 0<s := lt_of_le_of_lt (Nat.zero_le _) w.hi
    have ht := Nat.mul_lt_mul_of_pos_right w.lo hp
    have hu := Nat.mul_lt_mul_of_pos_left w.hi (show 0<(3^h)^51 by positivity)
    have he : 3^(102*h)=(3^h)^51*(3^h)^51 := by
      rw [← pow_add,← pow_mul,show 102*h=h*(51+51) by ring]
    rw [he]
    exact hu.trans ht
  · have he : 3^(210*h)-1=(K-1)*(K+1) := by
      rw [show 210*h=h*105*2 by ring,pow_mul,pow_mul]
      change K^2-1=(K-1)*(K+1)
      obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [hz,Nat.succ_sub_one,Nat.succ_eq_add_one]
      have hv : (z+1)^2=z*(z+1+1)+1 := by ring
      omega
    rw [he]
    exact mul_dvd_mul w.pos w.neg

theorem Witness.order {h F r s : ℕ} (hh : 0<h) (w : Witness (3^h) F r s) :
    ExactOrder (210*h) (r*s) := by
  have ht := w.product
  have hm : 3^(210*h) ≡ 1 [MOD r*s] :=
    ((Nat.modEq_iff_dvd' (show 1≤3^(210*h) from Nat.succ_le_of_lt (by positivity))).mpr ht.2).symm
  refine ⟨by omega,hm,?_⟩
  intro i hi hi' he
  let g := i.gcd (210*h)
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hi
  have ha : g≤i := Nat.le_of_dvd hi (Nat.gcd_dvd_left _ _)
  have hb : 3^g ≡ 1 [MOD r*s] := return_gcd i (210*h) he hm
  obtain ⟨d,hd⟩ : g ∣ 210*h := Nat.gcd_dvd_right _ _
  have hl := Nat.one_lt_pow hg.ne' (by decide : 1<3)
  have hv : r*s ∣ 3^g-1 := (Nat.modEq_iff_dvd' hl.le).mp hb.symm
  have hc : 3≤d := by
    by_contra! hn
    interval_cases d <;> norm_num at hd
    · omega
    · omega
    · have hu : s ∣ 3^g-1 := (dvd_mul_left s r).trans hv
      have h1 : s ∣ 3^g+1 := by
        rw [show g=h*105 by omega,pow_mul]
        exact w.neg
      have h2 : 3^g+1=3^g-1+2 := by omega
      rw [h2] at h1
      have hs := Nat.le_of_dvd (by decide : 0<2) ((Nat.dvd_add_right hu).mp h1)
      have hx := w.hi
      have hy : 3≤(3^h)^51 := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide : 0<3) (show 1≤h*51 by omega)
      omega
  have h1 := Nat.mul_le_mul_left g hc
  have h2 := Nat.pow_le_pow_right (by decide : 0<3) (show g≤102*h by omega)
  have h3 := Nat.le_of_dvd (by omega : 0<3^g-1) hv
  omega

theorem Witness.strong {h F r s : ℕ} (hh : 0<h) (w : Witness (3^h) F r s) :
    SignedStrong h F := by
  have ht := w.product
  constructor
  · intro u hu hv
    exact ht.1.trans_le (Nat.le_of_dvd hu (w.free.dvd_of_dvd_mul_left (ht.2.trans hv)))
  · intro m
    unfold SignedReturn
    rw [show 2*(105*h)=210*h by ring]
    have h1 : 1≤3^m := Nat.succ_le_of_lt (by positivity)
    constructor
    · intro hd
      exact (w.order hh).return_dvd ((Nat.modEq_iff_dvd' h1).mpr
        (w.free.dvd_of_dvd_mul_left (ht.2.trans hd))).symm
    · rintro ⟨k,rfl⟩
      apply dvd_mul_of_dvd_right
      have h0 : 3^(210*h) ≡ 1 [MOD 3^(210*h)-1] :=
        ((Nat.modEq_iff_dvd' (show 1≤3^(210*h) from Nat.succ_le_of_lt (by positivity))).mpr
          (dvd_refl _)).symm
      apply (Nat.modEq_iff_dvd' h1).mp
      rw [pow_mul 3 (210*h) k]
      simpa using (h0.pow k).symm

end Grow
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Grow.Witness.product
#print axioms HalfRuns.Grow.Witness.order
#print axioms HalfRuns.Grow.Witness.strong
