import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BealTwoCubesPrimePower

private theorem factors_impossible {l t f q n : ℕ} (hp : q.Prime) (hl : 1 < l) (hf : 3 < f)
    (hc : l.Coprime t) (shape : l^2 = f+3*t ∨ f = l^2+3*t) : l*f ≠ q^n := by
  intro prod
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp (prod ▸ dvd_mul_right l f)
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (prod ▸ dvd_mul_left f l)
  have ql : q ∣ l := hi ▸ dvd_pow_self _ (show i ≠ 0 by rintro rfl; simp_all)
  have qf : q ∣ f := hj ▸ dvd_pow_self _ (show j ≠ 0 by rintro rfl; simp_all)
  have step {m : ℕ} (hs : m ∣ l^2) (h : m ∣ f) : m ∣ 3*t := by
    rcases shape with e | e
    · exact (Nat.dvd_add_iff_right h).mpr (e ▸ hs)
    · exact (Nat.dvd_add_iff_right hs).mpr (e ▸ h)
  have qt : ¬ q ∣ t := fun d => (Nat.not_coprime_of_dvd_of_dvd hp.one_lt ql d) hc
  have three : q ∣ 3 := (hp.dvd_mul.mp (step (ql.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) qf)).resolve_right qt
  obtain rfl : q = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp three
  have jj : 2 ≤ j := by
    by_contra! h
    have hh : j = 0 ∨ j = 1 := by omega
    rcases hh with rfl | rfl <;> simp_all
  have nine := step (pow_dvd_pow_of_dvd ql 2) (hj ▸ pow_dvd_pow 3 jj)
  norm_num at nine
  exact qt (by omega)

private theorem sum_ordered {u v q n : ℕ} (hv : 0 < v) (hu : v ≤ u) (cop : u.Coprime v)
    (hp : q.Prime) (large : 1 < v ∨ 2 < u) : u^3 + v^3 ≠ q^n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hu
  let u := v+d
  let f := v^2+v*d+d^2
  have big : 3 < f := by
    dsimp [f]
    by_cases h : 1 < v
    · nlinarith [Nat.zero_le (v*d),Nat.zero_le (d^2)]
    · obtain rfl : v = 1 := by omega
      have : 1 < d := by omega
      nlinarith
  have cl : (u+v).Coprime (u*v) :=
    (Nat.coprime_self_add_left.mpr cop.symm).mul_right (Nat.coprime_add_self_left.mpr cop)
  have bad := factors_impossible (n := n) (l := u+v) (t := u*v) hp (by dsimp [u]; omega) big cl
    (Or.inl (by dsimp [u,f]; ring))
  have e : u^3 + v^3 = (u+v)*f := by dsimp [u,f]; ring
  change u^3 + v^3 ≠ _
  rw [e]
  exact bad

/-- A sum of two coprime positive cubes with roots above one is never a prime power. -/
theorem sum {u v q n : ℕ} (hu : 1 < u) (hv : 1 < v) (cop : u.Coprime v)
    (hp : q.Prime) : u^3 + v^3 ≠ q^n := by
  rcases le_total v u with h | h
  · exact sum_ordered (by omega) h cop hp (Or.inl hv)
  · rw [add_comm]; exact sum_ordered (by omega) h cop.symm hp (Or.inl hu)

/-- For a third or higher power the small sums with a unit are excluded as well. -/
theorem sum_high {u v q n : ℕ} (hu : 0 < u) (hv : 0 < v) (cop : u.Coprime v)
    (hp : q.Prime) (hn : 2 < n) : u^3 + v^3 ≠ q^n := by
  have ordered {a b : ℕ} (h : a ≤ b) (ha : 0 < a) (hc : b.Coprime a) : b^3+a^3 ≠ q^n := by
    by_cases large : 1 < a ∨ 2 < b
    · exact sum_ordered ha h hc hp large
    have a1 : a = 1 := by omega
    have b12 : b = 1 ∨ b = 2 := by omega
    have low : 2^3 ≤ q^n := (Nat.pow_le_pow_left hp.two_le 3).trans (pow_le_pow_right' hp.pos hn)
    intro e
    rcases b12 with rfl | rfl
    · norm_num [a1] at e
      omega
    · norm_num [a1] at e
      have dvd : q ∣ 3^2 := by simpa only [show (3:ℕ)^2=9 by decide, e] using (dvd_pow_self q (by omega : n ≠ 0))
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow dvd)
      have : 3^3 ≤ (3:ℕ)^n := pow_le_pow_right' (by decide : 0 < (3:ℕ)) hn
      omega
  rcases le_total v u with h | h
  · exact ordered h hv cop
  · rw [add_comm]; exact ordered h hu cop.symm

/-- For differences, the elementary argument forces the cube roots to be consecutive. -/
theorem consecutive {u v q n : ℕ} (cop : u.Coprime v) (hp : q.Prime)
    (eqn : v^3 + q^n = u^3) : u = v+1 := by
  have hpos : 0 < q^n := Nat.pow_pos hp.pos
  have lt : v < u := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  by_contra wrong
  have hd : 1 < d := by omega
  let t := v*(v+d)
  let f := d^2+3*t
  have hdv : d.Coprime v := Nat.coprime_add_self_left.mp (add_comm v d ▸ cop)
  have ht : d.Coprime t := hdv.mul_right (Nat.coprime_add_self_right.mpr hdv)
  have big : 3 < f := by dsimp [f]; nlinarith [Nat.zero_le (3*t)]
  have bad := factors_impossible (n := n) hp hd big ht (Or.inr (by rfl))
  apply bad
  dsimp [f,t]
  nlinarith only [eqn]

/-- The published positive-integer classification of 1+3t²=4yⁿ for n>2. -/
def Ljunggren : Prop := ∀ t y n : ℕ, 0 < t → 0 < y → 2 < n →
  1+3*t^2 = 4*y^n → y = 1

theorem difference (known : Ljunggren) {u v q n : ℕ} (hv : 0 < v) (cop : u.Coprime v)
    (hp : q.Prime) (hn : 2 < n) : v^3 + q^n ≠ u^3 := by
  intro eqn
  obtain rfl := consecutive cop hp eqn
  have e : 1+3*(2*v+1)^2 = 4*q^n := by nlinarith only [eqn]
  exact hp.ne_one (known _ _ _ (by omega) hp.pos hn e)

#print axioms sum
#print axioms sum_high
#print axioms consecutive
#print axioms difference
end BealTwoCubesPrimePower
