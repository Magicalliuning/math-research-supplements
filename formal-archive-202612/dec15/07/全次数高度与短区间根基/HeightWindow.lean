import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Choose.Lucas

namespace HeightWindow

theorem shift {p n u : ℕ} (hu : u < p) (hun : u ≤ n) (hd : p ∣ n-u) :
    n%p = u := by
  calc
    _ = (n-u+u)%p := by rw [Nat.sub_add_cancel hun]
    _ = u := by
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hu]

theorem unique {p n x u v : ℕ} (hu : u < x) (hv : v < x)
    (hp : x < p) (hn : x ≤ n) (ha : p ∣ n-u) (hb : p ∣ n-v) : u = v :=
  (shift (hu.trans hp) (by omega) ha).symm.trans (shift (hv.trans hp) (by omega) hb)

theorem divisor {p n x u : ℕ} [Fact p.Prime] (hu : u < x)
    (hp : x < p) (hn : x ≤ n) (hd : p ∣ n-u) : p ∣ n.choose x := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=n) (k:=x) (p:=p)
  rw [shift (hu.trans hp) (by omega) hd,Nat.mod_eq_of_lt hp,
    Nat.choose_eq_zero_of_lt hu,zero_mul] at h
  exact Nat.modEq_zero_iff_dvd.mp h

theorem chosen {n L j i Q : ℕ} (h : L < j) (hi : j ≤ i)
    (hQ : 2*L < Q) (hg : Q ≤ n-i) :
    L < min j (n-j) ∧ (min j (n-j) ≤ 2*L → j = min j (n-j)) ∧
    (min j (n-j) ≤ 2*L → j ≤ 4*(L/2+1)) := by omega

theorem modularRadius {i l : ℕ} (hi : l < i) (m r : ℚ)
    (h : 0 ≤ r) (hg : (i:ℚ)*r ≤ m) : ((l:ℚ)+1)*r ≤ m := by
  have ha : (l:ℚ)+1 ≤ i := by exact_mod_cast hi
  exact le_trans (mul_le_mul_of_nonneg_right ha h) hg

theorem weighted {m r i l : ℚ} (hr : 0 ≤ r) (hm : l*r ≤ m)
    (hi : i ≤ 4*l) : i*r ≤ 4*m := by nlinarith

theorem unionCost (h R S N : ℚ) (h0 : 0 ≤ R)
    (hs : N / 10 ≤ S) (ht : S*(R/5) ≤ 4*h) : N*R/200 ≤ h := by
  nlinarith

theorem sortedRadical (a b d E : ℚ)
    (hr : E ≤ a + b + d) : E-d ≤ a+b := by linarith

end HeightWindow
#print axioms HeightWindow.shift
#print axioms HeightWindow.unique
#print axioms HeightWindow.divisor
#print axioms HeightWindow.chosen
#print axioms HeightWindow.modularRadius
#print axioms HeightWindow.weighted
#print axioms HeightWindow.unionCost
#print axioms HeightWindow.sortedRadical
