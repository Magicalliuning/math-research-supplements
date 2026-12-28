import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Rounding in a family of switches. The estimate on each switch need
not be independent of any of the earlier choices. -/
namespace OMA.S_half_connected_spanning_subgraphs.Twist

abbrev Setting := ℕ → ℕ
def move (x : Setting) (i k : ℕ) : Setting := fun j => if j = i then x j + k else x j

@[simp] lemma move_zero (x : Setting) (i : ℕ) : move x i 0 = x := by
  funext j
  simp [move]

@[simp] lemma move_here (x : Setting) (i k : ℕ) : move x i k i = x i + k := by
  simp [move]

lemma move_other {i j : ℕ} (x : Setting) (k : ℕ) (h : j ≠ i) :
    move x i k j = x j := by simp [move,h]

lemma move_twice (x : Setting) (i k l : ℕ) : move (move x i k) i l = move x i (k+l) := by
  funext j
  by_cases h : j = i <;> simp [move,h, Nat.add_assoc]

lemma move_comm (x : Setting) (i j k l : ℕ) :
    move (move x i k) j l = move (move x j l) i k := by
  funext u
  unfold move
  split_ifs <;> omega

def Valid (x : Setting) (i : ℕ) : Prop :=
  (∀ j, x j ≤ 4) ∧ (∀ j, i ≤ j → x j = 0)

theorem Valid.extend {x : Setting} {i k : ℕ} (hx : Valid x i) (hk : k ≤ 4) :
    Valid (move x i k) (i+1) := by
  constructor
  · intro j
    by_cases h : j = i
    · simpa [h,hx.2 i le_rfl] using hk
    · simpa [move_other x k h] using hx.1 j
  · intro j hj
    rw [move_other x k (by omega)]
    exact hx.2 j (by omega)

structure Ladder (F : Setting → ℝ) (w : ℕ → ℝ) (m : ℕ) : Prop where
  pos : ∀ i ≤ m, 0 < w i
  half : ∀ i < m, w (i+1) = w i / 2
  step : ∀ (i : ℕ), i ≤ m → ∀ (x : Setting), (∀ j, x j ≤ 4) → x i < 4 →
    7*w i/8 ≤ F x - F (move x i 1) ∧ F x - F (move x i 1) ≤ 9*w i/8

variable {F : Setting → ℝ} {w : ℕ → ℝ} {m i : ℕ} {x : Setting} {p : ℝ}

theorem Ladder.first (L : Ladder F w m) (hi : i ≤ m) (hx : Valid x i)
    (lo : p < F x) (hi' : F x - p ≤ 3*w i) :
    ∃ k, k < 4 ∧ p < F (move x i k) ∧ F (move x i (k+1)) ≤ p := by
  have gain (k : ℕ) (hk : k < 4) :
      7*w i/8 ≤ F (move x i k) - F (move x i (k+1)) := by
    have q := (L.step i hi (move x i k) (hx.extend hk.le).1
      (by simpa [hx.2 i le_rfl] using hk)).1
    rw [move_twice] at q
    exact q
  by_cases h₁ : F (move x i 1) ≤ p
  · exact ⟨0, by decide, by simpa using lo, h₁⟩
  by_cases h₂ : F (move x i 2) ≤ p
  · exact ⟨1, by decide, lt_of_not_ge h₁,h₂⟩
  by_cases h₃ : F (move x i 3) ≤ p
  · exact ⟨2, by decide, lt_of_not_ge h₂,h₃⟩
  refine ⟨3,by decide,lt_of_not_ge h₃,?_⟩
  have h₀ := gain 0 (by decide)
  rw [move_zero] at h₀
  norm_num at h₀ ⊢
  linarith [L.pos i hi,gain 1 (by decide),gain 2 (by decide),gain 3 (by decide)]

theorem Ladder.advance (L : Ladder F w m) (hi : i < m) (hx : Valid x i)
    (lo : w i / 2 ≤ F x - p) (hi' : F x - p ≤ 3*w i) :
    ∃ y, Valid y (i+1) ∧ w (i+1) / 2 ≤ F y - p ∧ F y - p ≤ 3*w (i+1) := by
  rw [L.half i hi]
  have hp := L.pos i hi.le
  by_cases he : F x ≤ p + 3 * w i / 2
  · exact ⟨x,⟨hx.1,fun j hj => hx.2 j (by omega)⟩,by linarith,by linarith⟩
  obtain ⟨k,hk,h₁,h₂⟩ := L.first hi.le hx (lt_of_not_ge he) (by linarith)
  have ha := (L.step i hi.le (move x i k) (hx.extend hk.le).1
    (by simpa [hx.2 i le_rfl] using hk)).2
  rw [move_twice] at ha
  exact ⟨move x i (k+1),hx.extend hk,by linarith,by linarith⟩

theorem Ladder.iterate (L : Ladder F w m) (hi : i ≤ m)
    (lo : w 0 / 2 ≤ F 0 - p) (hi' : F 0 - p ≤ 3*w 0) :
    ∃ y, Valid y i ∧ w i / 2 ≤ F y - p ∧ F y - p ≤ 3*w i := by
  induction i with
  | zero => exact ⟨0,⟨fun _ => Nat.zero_le _,fun _ _ => rfl⟩,lo,hi'⟩
  | succ i ih =>
    obtain ⟨x,hx,h₁,h₂⟩ := ih (by omega)
    exact L.advance hi hx h₁ h₂

#print axioms Ladder.advance
#print axioms Ladder.iterate
end OMA.S_half_connected_spanning_subgraphs.Twist
