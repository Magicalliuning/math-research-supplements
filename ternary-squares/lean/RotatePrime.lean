import RotateEnd

namespace HalfRuns
namespace Cyclic
open Cross Terminal

theorem r_divisor {u d m : ℕ} (hd : d ∣ u) (he : 2*m ∣ 3^d-1) : m ∣ R u := by
  have hp : 1≤3^d := Nat.succ_le_of_lt (by positivity)
  have h2 : 3^d ≡ 1 [MOD 2*m] := by
    have h := Nat.modEq_zero_iff_dvd.mpr he
    simpa only [Nat.sub_add_cancel hp,zero_add] using h.add_right 1
  obtain ⟨k,rfl⟩ := hd
  have h3 := h2.pow k
  rw [← pow_mul,one_pow,← geom_R (d*k)] at h3
  have h4 := Nat.ModEq.add_right_cancel' 1 (show 2*R (d*k)+1 ≡ 0+1 [MOD 2*m] from h3)
  exact (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp (Nat.modEq_zero_iff_dvd.mp h4)

theorem clear {t u x y m z : ℕ} (hp : Pair t u x y) (hd : m ∣ R u)
    (hz : 3^t ≡ z [MOD m]) :
    (z+1)*x^2+9*z^2 ≡ 3*(z+1) [MOD m] ∧
    (z+1)*y^2+9*z^2 ≡ 4*(z+1) [MOD m] := by
  have h1 := hz.add_right 1
  have h2 := (hz.pow 2).mul_left 9
  exact ⟨(((h1.mul_right (x^2)).add h2).symm.trans (hp.first.of_dvd hd)).trans (h1.mul_left 3),
    (((h1.mul_right (y^2)).add h2).symm.trans (hp.second.of_dvd hd)).trans (h1.mul_left 4)⟩

theorem at13 {t u x y : ℕ} (hp : Pair t u x y) (hd : 3 ∣ u) (hc : Nat.Coprime t u) :
    x^2%13=12 ∧ 13 ∣ y := by
  have h1 := r_divisor (m:=13) hd (by decide)
  have hn : ¬3 ∣ t := by
    intro hh
    have h := Nat.dvd_gcd hh hd
    rw [hc.gcd_eq_one] at h
    omega
  have h2 : x^2%13=12 ∧ 13 ∣ y^2 := by
    rcases mod_thirteen t with ⟨_,_⟩|⟨_,h⟩|⟨_,h⟩
    · omega
    · obtain ⟨ha,hb⟩ := clear hp h1 (by exact h : 3^t ≡ 3 [MOD 13])
      unfold Nat.ModEq at ha hb
      omega
    · obtain ⟨ha,hb⟩ := clear hp h1 (by exact h : 3^t ≡ 9 [MOD 13])
      unfold Nat.ModEq at ha hb
      omega
  exact ⟨h2.1,(by decide : Nat.Prime 13).dvd_of_dvd_pow h2.2⟩

theorem end13 {t u x y s r : ℕ} (hw : SFAWindow (3*u+1) x y) (ht : 3≤t)
    (hu : t<u) (hr : u<2*t) (hx : x^2%27=9) (hm : MirrorDigits (3*u+1) (x^2))
    (hs : Small t (x^2) s) (hg : Small u (x^2) r) :
    3*t+3≤2*u ∧ x^2%13=12 ∧ 13 ∣ y ∧ 169 ∣ y^2 := by
  obtain ⟨he,_,_,hc,hv⟩ := Terminal.double hw ht hu hr hx hm hs hg
  obtain ⟨ha,hb⟩ := at13 (pair hw ht hu hr hx hm hs hg) (by omega) hc
  exact ⟨by omega,ha,hb,pow_dvd_pow_of_dvd hb 2⟩

theorem end13_first {t u x y s r : ℕ} (hw : SFAWindow (3*u+1) x y) (ht : 3≤t)
    (hu : t<u) (hr : u<2*t) (hx : 3 ∣ x) (hn : ¬9 ∣ x)
    (hs : Small t (x^2) s) (hg : Small u (x^2) r)
    (hf : 2*u<3*t+3 ∨ ¬13 ∣ y ∨ ¬169 ∣ y^2) :
    SFAFirst (3*u+1) (x^2) := by
  apply window_first hw
  intro hm
  have h := end13 hw ht hu hr (Grow.short_tail_square hx hn) hm hs hg
  omega

end Cyclic
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cyclic.r_divisor
#print axioms HalfRuns.Cyclic.clear
#print axioms HalfRuns.Cyclic.at13
#print axioms HalfRuns.Cyclic.end13
#print axioms HalfRuns.Cyclic.end13_first
