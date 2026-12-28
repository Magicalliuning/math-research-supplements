import SmoothOrder
import TuneBoth

namespace HalfRuns
namespace Tune
open Grow

theorem Base.target_mod {T A J d e x z k : ℕ} (b : Base T A J d e)
    (hx : A*d+2*x=4*J*e) (hc : Nat.Coprime 3 (8*A*J)) (hk : 3^k ∣ T)
    (ht : Target A J z (3^k)) : x ≡ z [MOD 3^k] := by
  have h0 := Nat.modEq_zero_iff_dvd.mpr hk
  have h1 : 8*A*J*x+A^2*T ≡ 8*A*J*x [MOD 3^k] := by
    simpa using (h0.mul_left (A^2)).add_left (8*A*J*x)
  have h2 : 8*J^2*T+(A^2+8*J^2) ≡ A^2+8*J^2 [MOD 3^k] := by
    simpa using (h0.mul_left (8*J^2)).add_right (A^2+8*J^2)
  rw [b.identity hx] at h1
  have hh := (h1.symm.trans h2).trans ht
  rw [Nat.modEq_iff_dvd] at hh ⊢
  rw [Nat.cast_mul (8*A*J),Nat.cast_mul (8*A*J),← mul_sub] at hh
  exact cast_coprime_cancel (hc.pow_left _) hh

/-- The four integer parameters give a true seed, including full orders
and the two coprimality constraints needed for repeated 105-lifts. -/
theorem Base.seed {h A J d e z k : ℕ} (b : Base (3^h) A J d e)
    (hh : 10≤h) (c : Band A J) (h5 : 5 ∣ A) (hc : Nat.Coprime 3 (8*A*J))
    (hk : k≤h) (hk' : 2≤k) (hz : 3 ∣ z) (hn : ¬9 ∣ z)
    (ht : Target A J z (3^k)) :
    Seed (2*h) (A*d) (4*J*e) := by
  have cn := b.cone c
  have h1 := cn.big
  have h2 := cn.lo
  have hp := b.parity
  have he : 4*J*e%4=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_mul_right 4 _) _)
  let x := (4*J*e-A*d)/2
  have hx : A*d+2*x=4*J*e := by dsimp [x];omega
  have hmod := (b.target_mod hx hc (pow_dvd_pow 3 hk) ht).of_dvd
    (pow_dvd_pow 3 hk')
  change x%9=z%9 at hmod
  have hor := b.orders hh c h5
  refine ⟨by omega,?_,cn.big,cn.lo,cn.hi,Or.inr ⟨hp,he⟩,by omega,b.common,
    ⟨b.seven,b.five_free⟩,hor.1,hor.2⟩
  rw [mul_comm 2 h,pow_mul,cn.eq]

structure Realized (h A J x y : ℕ) : Prop where
  seed : Seed (2*h) (y-x) (y+x)
  wins : SFAWindow (2*h) x y
  cop : x.Coprime y
  three : 3 ∣ x
  nine : ¬ 9 ∣ x
  sums : UniqueSums (2*h) (x^2)
  band : Band A J
  formula : 8*A*J*x+A^2*3^h=8*J^2*3^h+(A^2+8*J^2)

theorem realize {r s z k : ℕ} (hk : k≤height r s) (hk' : 2≤k)
    (hz : 3 ∣ z) (hn : ¬9 ∣ z)
    (ht : Target (5^(r+2)) (11^(s+2)) z (3^k))
    (c : Band (5^(r+2)) (11^(s+2))) :
    ∃ x y : ℕ, Realized (height r s) (5^(r+2)) (11^(s+2)) x y ∧
      x ≡ z [MOD 3^k] := by
  obtain ⟨d,e,b⟩ := base_exists r s
  have hc : Nat.Coprime 3 (8*5^(r+2)*11^(s+2)) :=
    ((show Nat.Coprime 3 8 by decide).mul_right ((show Nat.Coprime 3 5 by decide).pow_right _)).mul_right
      ((show Nat.Coprime 3 11 by decide).pow_right _)
  have hs := b.seed (height_ten r s) c (dvd_pow_self _ (by omega)) hc hk hk' hz hn ht
  obtain ⟨x,y,hd,he,hw,hc',h3,h9⟩ := hs.roots
  have hx : 5^(r+2)*d+2*x=4*11^(s+2)*e := by omega
  refine ⟨x,y,⟨?_,hw,hc',h3,h9,no_collision hs.n2 hw hc',c,b.identity hx⟩,
    b.target_mod hx hc (pow_dvd_pow 3 hk) ht⟩
  rw [show y-x=5^(r+2)*d by omega,he]
  exact hs

end Tune
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tune.Base.target_mod
#print axioms HalfRuns.Tune.Base.seed
#print axioms HalfRuns.Tune.realize
