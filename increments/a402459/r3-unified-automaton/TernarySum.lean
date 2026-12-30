import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! A prefix bound for a ternary square with no zero digits.
Liuning Peng (@Magicalliuning), with OpenAI Codex.
The parity argument builds on mn4wdrvvbk-concorde's zero-carry digit counts.
See README for the precise scope and reference.
-/
namespace PrefixSquare

/-- Ordinary sum of the lowest n ternary digits, with each 2 counted twice. -/
def ds : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,x => x%3 + ds n (x/3)

@[simp] theorem zero (n : ℕ) : ds n 0 = 0 := by
  induction n <;> simp_all [ds]

theorem split (k n x : ℕ) : ds (k+n) x = ds k x + ds n (x/3^k) := by
  induction k generalizing x with
  | zero => simp [ds]
  | succ k ih =>
    rw [Nat.succ_add, ds, ds, ih, Nat.div_div_eq_div_mul, ← pow_succ', add_assoc]

theorem mono {k n : ℕ} (h : k ≤ n) (x : ℕ) : ds k x ≤ ds n x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [split]
  omega

theorem trim {x k : ℕ} (hx : x < 3^k) (n : ℕ) : ds n x ≤ ds k x := by
  have ht := mono (Nat.le_add_left n k) x
  rw [split, Nat.div_eq_of_lt hx, zero] at ht
  omega

theorem shift (k n x : ℕ) : ds (k+n) (3^k*x) = ds n x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, pow_succ', mul_assoc, ds, Nat.mul_div_cancel_left _ (by decide : 0<3)]
    simp [ih]

theorem move (k n x : ℕ) : ds n (3^k*x) ≤ ds n x :=
  (mono (Nat.le_add_left n k) _).trans_eq (shift k n x)

theorem reduce (k x : ℕ) : ds k (x%3^k) = ds k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',ds,ds,Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,ih]

theorem add (k x y : ℕ) : ds k (x+y) ≤ ds k x + ds k y := by
  suffices aux : ∀ a b c : ℕ, c≤1 → ds k (a+b+c) ≤ ds k a + ds k b + c by
    simpa using aux x y 0 (by decide)
  induction k with
  | zero => simp [ds]
  | succ k ih =>
    intro a b c hc
    have := ih (a/3) (b/3) ((a%3+b%3+c)/3) (by omega)
    rw [ds,ds,ds,show (a+b+c)/3=a/3+b/3+(a%3+b%3+c)/3 by omega]
    omega

theorem scale (d k x : ℕ) : ds k (d*x) ≤ d*ds k x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (add _ _ _).trans (Nat.add_le_add_right ih _)

theorem small (n z : ℕ) : ds n z ≤ z := by
  induction n generalizing z with
  | zero => simp [ds]
  | succ n ih =>
    rw [ds]
    have := ih (z/3)
    omega

/-- Peel the highest digit so the doubling carry from the lower part costs
at most one, even when a long chain of carries runs through that part. -/
theorem square (n m u : ℕ) (h : u < 3^m) :
    ds n (u^2) ≤ (ds m (2*u)+2) * ds m u := by
  induction m generalizing u with
  | zero =>
    have hu : u=0 := by omega
    simp [hu]
  | succ m ih =>
    let T := 3^m
    let d := u/T
    let b := u%T
    have hp : 0<T := by unfold T; positivity
    have hb : b<T := Nat.mod_lt _ hp
    have he : b+T*d=u := Nat.mod_add_div _ _
    have hd : d<3 := by
      rw [pow_succ] at h
      change u/T<3
      rw [Nat.div_lt_iff_lt_mul hp,mul_comm]
      exact h
    have h1 : ds (m+1) u = ds m b + d := by
      unfold b d T
      rw [split,reduce,ds,ds,Nat.mod_eq_of_lt (show u / 3^m < 3 from hd)]
      omega
    have h2 : ds m (2*b) ≤ ds (m+1) (2*u) := by
      have ht : (2*u)%T=(2*b)%T := by
        rw [← he,show 2*(b+T*d)=2*b+T*(2*d) by ring,Nat.add_mul_mod_self_left]
      have hh := mono (show m≤m+1 by omega) (2*u)
      rwa [← reduce m (2*u),ht,reduce] at hh
    have h3 : ds n (2*b) ≤ ds m (2*b)+1 := by
      have hsub : 2*b < 3^(m+1) := by rw [pow_succ]; change 2*b<T*3; omega
      have hh := trim hsub n
      have hdiv : 2*b / 3^m < 2 :=
        (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
      rw [split,ds,ds,Nat.mod_eq_of_lt (show 2*b / 3^m<3 by omega)] at hh
      omega
    have h4a (d : ℕ) (hd : d<3) : ds n (d^2) ≤ d := by
      rcases (by omega : d=0 ∨ d=1 ∨ d=2) with h0|h0|h0
      · simp [h0]
      · simpa [h0] using small n 1
      · rw [h0]
        have h5 := trim (show 2^2<3^2 by decide) n
        exact h5.trans (by decide)
    have h4 := h4a d hd
    have h5 := (move m n _).trans (scale d n (2*b))
    have h6 := (move (2*m) n _).trans h4
    have h7 : u^2=b^2+3^m*(d*(2*b))+3^(2*m)*d^2 := by
      rw [← he, mul_comm 2 m,pow_mul]
      unfold T
      ring
    rw [h7,h1]
    have hl := add n (b^2+3^m*(d*(2*b))) (3^(2*m)*d^2)
    have hr := add n (b^2) (3^m*(d*(2*b)))
    linarith only [hl,hr,h5,h6,ih b hb,Nat.mul_le_mul_right (ds m b) h2,
      Nat.mul_le_mul_left d h2, Nat.mul_le_mul_left d h3]

theorem square_low (m u : ℕ) : ds m (u^2) ≤ (ds m (2*u)+2) * ds m u := by
  have ha := square m m (u%3^m) (Nat.mod_lt _ (by positivity))
  rw [← reduce m ((u%3^m)^2),← Nat.pow_mod,reduce,
    ← reduce m (2*(u%3^m)),Nat.mul_mod_mod,reduce,reduce] at ha
  exact ha

end PrefixSquare
