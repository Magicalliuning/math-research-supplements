import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# A four-block support bound for ternary squares

Liuning Peng (@Magicalliuning), with OpenAI Codex.
Motivated by OEIS A402459. The weight recurrence and the proof of
subadditivity are adapted from the author's earlier RootSupport notes.
-/
namespace DenseSquare

/-- Number of nonzero ternary digits below position n. -/
def wt : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,x => (if x%3=0 then 0 else 1) + wt n (x/3)

theorem wt_add (n a b : ℕ) :
    wt n (a+b) ≤ wt n a + wt n b := by
  have aux (m z : ℕ) : wt m (z+1)≤ wt m z+1 := by
    induction m generalizing z with
    | zero => simp [wt]
    | succ m ih =>
      rw [wt,wt]
      by_cases h : z%3=2
      · rw [show (z+1)/3=z/3+1 by omega,if_neg (show z%3≠0 by omega)]
        have := ih (z/3)
        split <;> omega
      rw [show (z+1)/3=z/3 by omega]
      split <;> split <;> omega
  induction n generalizing a b with
  | zero => simp [wt]
  | succ n ih =>
    rw [wt,wt,wt]
    have hh := ih (a/3) (b/3)
    rcases lt_or_ge (a%3+b%3) 3 with h|h
    · rw [show (a+b)/3=a/3+b/3 by omega]
      split <;> split <;> split <;> omega
    rw [show (a+b)/3=a/3+b/3+1 by omega,if_neg (show a%3≠0 by omega),
      if_neg (show b%3≠0 by omega)]
    have := aux n (a/3+b/3)
    split <;> omega

@[simp] theorem wt_zero (n : ℕ) : wt n 0 = 0 := by
  induction n <;> simp_all [wt]

theorem wt_le (n x : ℕ) : wt n x ≤ n := by
  induction n generalizing x with
  | zero => simp [wt]
  | succ n ih =>
    rw [wt]
    specialize ih (x/3)
    split <;> omega

theorem wt_split (k n x : ℕ) : wt (k+n) x = wt k x + wt n (x/3^k) := by
  induction k generalizing x with
  | zero => simp [wt]
  | succ k ih =>
    rw [Nat.succ_add, wt, wt, ih, Nat.div_div_eq_div_mul, ← pow_succ', add_assoc]

theorem wt_mono {k n : ℕ} (h : k ≤ n) (x : ℕ) : wt k x ≤ wt n x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [wt_split]
  omega

theorem wt_cap {x k : ℕ} (hx : x < 3^k) (n : ℕ) : wt n x ≤ k := by
  have ht := wt_mono (Nat.le_add_left n k) x
  rw [wt_split, Nat.div_eq_of_lt hx, wt_zero] at ht
  have := wt_le k x
  omega

theorem wt_trim {x k : ℕ} (hx : x < 3^k) (n : ℕ) : wt n x ≤ wt k x := by
  have ht := wt_mono (Nat.le_add_left n k) x
  rw [wt_split, Nat.div_eq_of_lt hx, wt_zero] at ht
  omega

theorem wt_shift (k n x : ℕ) : wt (k+n) (3^k*x) = wt n x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, pow_succ', mul_assoc, wt, Nat.mul_div_cancel_left _ (by decide : 0<3)]
    simp [ih]

theorem wt_move (k n x : ℕ) : wt n (3^k*x) ≤ wt n x :=
  (wt_mono (Nat.le_add_left n k) _).trans_eq (wt_shift k n x)

theorem wt_smallmul {u : ℕ} (hu : u ≤ 4) (n k z : ℕ) (hz : z < 3^k) :
    wt n (u*z) ≤ 2 * wt k z := by
  induction k generalizing z with
  | zero =>
    have : z = 0 := by simpa using hz
    simp [this]
  | succ k ih =>
    rw [pow_succ] at hz
    have hm := ih (z/3) (by omega)
    have he : u*z = u*(z%3) + 3^1 * (u*(z/3)) := by
      symm
      linear_combination u * (Nat.mod_add_div z 3)
    rw [he, wt]
    have ht := wt_add n (u*(z%3)) (3^1 * (u*(z/3)))
    have hs := wt_move 1 n (u*(z/3))
    split
    · rename_i h
      have : wt n (u*(z%3)) = 0 := by simp [h]
      omega
    · have := wt_cap (k:=2) (x:=u*(z%3)) (by
        have := Nat.mul_le_mul hu (show z%3≤2 by omega)
        omega) n
      omega

theorem wt_cross (n k l x y : ℕ) (hx : x < 3^k) (hy : y < 3^l) :
    wt n (2*x*y) ≤ 2 * wt k x * wt l y := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this]
  | succ k ih =>
    rw [pow_succ] at hx
    have hm := ih (x/3) (by omega)
    have he : 2*x*y = 2*(x%3)*y + 3^1 * (2*(x/3)*y) := by
      symm
      linear_combination 2*y * (Nat.mod_add_div x 3)
    rw [he, wt]
    have ht := wt_add n (2*(x%3)*y) (3^1 * (2*(x/3)*y))
    have hs := wt_move 1 n (2*(x/3)*y)
    split
    · rename_i h
      have : wt n (2*(x%3)*y) = 0 := by simp [h]
      rw [zero_add]
      omega
    · have hu := wt_smallmul (u:=2*(x%3)) (by omega) n l y hy
      nlinarith only [hu,ht,hs,hm]

theorem wt_sq (n k x : ℕ) (hx : x < 3^k) :
    wt n (x^2) ≤ wt k x * (wt k x + 1) := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this]
  | succ k ih =>
    rw [pow_succ] at hx
    have hz : x/3 < 3^k := by omega
    have hm := ih (x/3) hz
    let d := x%3
    let z := x/3
    have he : x^2 = d^2 + (3^1*(2*d*z) + 3^2*z^2) := by
      calc
        _ = (d+3*z)^2 := by rw [show d+3*z=x from Nat.mod_add_div x 3]
        _ = _ := by ring
    have h1 := wt_add n (d^2) (3^1*(2*d*z) + 3^2*z^2)
    have h2 := wt_add n (3^1*(2*d*z)) (3^2*z^2)
    have h3 := wt_move 1 n (2*d*z)
    have h4 := wt_move 2 n (z^2)
    rw [he,wt]
    change wt n _ ≤ ((if d = 0 then 0 else 1) + wt k z) * ((if d = 0 then 0 else 1) + wt k z + 1)
    split
    · rename_i h
      have hv : wt n (d^2) = 0 := by simp [h]
      have hu : wt n (2*d*z) = 0 := by simp [h]
      change wt n (z^2) ≤ wt k z * (wt k z + 1) at hm
      simp only [zero_add]
      omega
    · have hd : d ≤ 2 := by unfold d; omega
      have hu := wt_smallmul (u:=2*d) (by omega) n k z hz
      have hv := wt_cap (k:=2) (x:=d^2) (by nlinarith) n
      change wt n (z^2) ≤ wt k z * (wt k z + 1) at hm
      nlinarith only [h1,h2,h3,h4,hu,hv,hm]

end DenseSquare
