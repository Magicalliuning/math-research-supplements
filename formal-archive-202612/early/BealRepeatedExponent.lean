import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Nat.Prime.Basic

namespace BealRepeatedExponent

/-- Signed bases permit each ordering of the three terms when `p` is odd. -/
def Excluded (p d : ℕ) : Prop := ∀ u v w : ℤ, u≠0 → v≠0 → w≠0 →
  u.natAbs.Coprime v.natAbs → u^p+v^p ≠ w^d

private theorem of_dvd {p d n : ℕ} (hd : d ∣ n) (ban : Excluded p d) : Excluded p n := by
  obtain ⟨j,rfl⟩ := hd
  intro u v w hu hv hw cop eqn
  apply ban u v (w^j) hu hv (pow_ne_zero _ hw) cop
  simpa only [← pow_mul,Nat.mul_comm j d] using eqn

/-- The three external inputs are respectively Darmon–Merel on squares,
Darmon–Merel with modularity on cubes, and Theorem 1.1 in
Bennett–Bruni–Freitas on two signed cubes. -/
theorem exclusion_of_two_or_three
    (square : ∀ p, 4 ≤ p → Excluded p 2) (cube : ∀ p, 3 ≤ p → Excluded p 3)
    (twoCubes : ∀ d, 3 ≤ d → (d=4 ∨ d%3=2) → Excluded 3 d)
    {p n : ℕ} (hp : p.Prime) (ho : Odd p) (hn : 2 < n) (hd : 2 ∣ n ∨ 3 ∣ n) :
    Excluded p n := by
  have p3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp ho; omega
  by_cases three : 3 ∣ n
  · exact of_dvd three (cube p p3)
  obtain ⟨k,hk⟩ := hd.resolve_right three
  by_cases four : 4 ≤ p
  · exact of_dvd ⟨k,hk⟩ (square p four)
  have e : p=3 := by omega
  subst p
  by_cases n4 : n=4
  · exact twoCubes n hn (Or.inl n4)
  by_cases r : n%3=2
  · exact twoCubes n hn (Or.inr r)
  have kd : k ∣ n := ⟨2,by omega⟩
  exact of_dvd kd (twoCubes k (by omega) (Or.inr (by omega)))

#print axioms exclusion_of_two_or_three

theorem unequal_inputs {u v w : ℤ} {x y p n : ℕ} (ban : Excluded p n)
    (hu : u≠0) (hv : v≠0) (hw : w≠0) (cop : u.natAbs.Coprime v.natAbs)
    (px : p ∣ x) (py : p ∣ y) : u^x+v^y ≠ w^n := by
  obtain ⟨i,rfl⟩ := px
  obtain ⟨j,rfl⟩ := py
  intro eqn
  apply ban (u^i) (v^j) w (pow_ne_zero _ hu) (pow_ne_zero _ hv) hw
    (by simpa only [Int.natAbs_pow] using (cop.pow_left i).pow_right j)
  simpa only [← pow_mul, Nat.mul_comm i p, Nat.mul_comm j p] using eqn

end BealRepeatedExponent
