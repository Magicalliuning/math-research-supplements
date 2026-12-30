import SmoothWindow

namespace HalfRuns
namespace Tune
open Grow

theorem order_large {h m : ℕ} (hh : 10≤h) (hm : 3^h<9*m)
    (hr : 3^(2*h) ≡ 1 [MOD m]) (hs : ¬3^h ≡ 1 [MOD m]) :
    ExactOrder (2*h) m := by
  refine ⟨by omega,hr,?_⟩
  intro i hi hi' he
  let g := i.gcd (2*h)
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hi
  have ha : g≤i := Nat.le_of_dvd hi (Nat.gcd_dvd_left _ _)
  have hb : 3^g ≡ 1 [MOD m] := return_gcd i (2*h) he hr
  obtain ⟨d,hd⟩ : g ∣ 2*h := Nat.gcd_dvd_right _ _
  have hc : 3≤d := by
    by_contra! hm'
    interval_cases d <;> norm_num at hd
    · omega
    · omega
    · exact hs (by rwa [show h=g by omega])
  have hg' := Nat.mul_le_mul_left g hc
  have hh' : g+2≤h := by omega
  have hl := Nat.one_lt_pow hg.ne' (by decide : 1<3)
  have hv : m ∣ 3^g-1 := (Nat.modEq_iff_dvd' hl.le).mp hb.symm
  have he' := Nat.le_of_dvd (by omega : 0<3^g-1) hv
  have ht := Nat.pow_le_pow_right (by decide : 0<3) hh'
  rw [pow_add] at ht
  omega

theorem Base.orders {h A J d e : ℕ} (hh : 10≤h)
    (b : Base (3^h) A J d e) (c : Band A J) (hA : 5 ∣ A) :
    ExactOrder (2*h) (A*d) ∧ ExactOrder (2*h) (4*J*e) := by
  have cn := b.cone c
  have hs : 3^(2*h)=2*(A*d)*(4*J*e)+1 := by rw [mul_comm 2 h,pow_mul,cn.eq]
  have hd : 3^(2*h) ≡ 1 [MOD A*d] := by
    rw [hs]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr
      (show A*d ∣ 2*(A*d)*(4*J*e) from dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).add_right 1
  have he : 3^(2*h) ≡ 1 [MOD 4*J*e] := by
    rw [hs]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr
      (show 4*J*e ∣ 2*(A*d)*(4*J*e) from dvd_mul_left _ _)).add_right 1
  have hlarge := cn.big
  have hu := cn.upp
  have hlow := cn.lo
  constructor
  · apply order_large hh (by omega) hd
    intro ha
    have h5 := ha.of_dvd b.five
    have h6 : 5 ∣ 3^h+1 := by
      rw [← b.pos]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hA _) _
    change 3^h%5=1%5 at h5
    omega
  · apply order_large hh (by omega) he
    intro ha
    have hh1 : 1<3^h := by have := b.large;omega
    have hh2 := Nat.le_of_dvd (by omega : 0<3^h-1) ((Nat.modEq_iff_dvd' hh1.le).mp ha.symm)
    omega

end Tune
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tune.order_large
#print axioms HalfRuns.Tune.Base.orders
