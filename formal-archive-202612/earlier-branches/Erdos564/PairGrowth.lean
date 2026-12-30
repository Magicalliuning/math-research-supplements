import Mathlib.Tactic

namespace PairGrowth

/-- Input and output colours index rows and columns. An entry p i c
means that a matching on a monochromatic i-set lifts to colour c. -/
def Rich (p : Bool → Bool → Prop) : Prop :=
  (∀ i, ∃ c, p i c) ∨ (∃ i, ∀ c, p i c)

def lo (a : Bool → ℕ) := min (a false) (a true)
def hi (a : Bool → ℕ) := max (a false) (a true)
def potential (a : Bool → ℕ) := (lo a - 3) * (hi a - 3)

theorem step (a b : Bool → ℕ) (p : Bool → Bool → Prop)
    (keep : ∀ i, a i ≤ b i)
    (lift : ∀ i c, p i c → 3 * (a i / 2) ≤ b c)
    (rich : Rich p) : 3 * potential a ≤ 2 * potential b := by
  have grow : 3 * (hi a - 3) ≤ 2 * (hi b - 3) ∨
      3 * (lo a - 3) ≤ 2 * (lo b - 3) := by
    rcases rich with both | ⟨i, out⟩
    · obtain ⟨u, hu⟩ := both false
      obtain ⟨v, hv⟩ := both true
      have f := lift false u hu
      have t := lift true v hv
      left
      unfold hi
      cases u <;> cases v <;> omega
    · have f := lift i false (out false)
      have t := lift i true (out true)
      right
      unfold lo
      cases i <;> omega
  have l : lo a - 3 ≤ lo b - 3 := Nat.sub_le_sub_right (min_le_min (keep false) (keep true)) _
  have h : hi a - 3 ≤ hi b - 3 := Nat.sub_le_sub_right (max_le_max (keep false) (keep true)) _
  unfold potential
  rcases grow with g | g
  · nlinarith only [Nat.mul_le_mul l g]
  · nlinarith only [Nat.mul_le_mul g h]

#print axioms step
theorem iterate (a : ℕ → Bool → ℕ) (p : ℕ → Bool → Bool → Prop)
    (keep : ∀ j i, a j i ≤ a (j+1) i)
    (lift : ∀ j i c, p j i c → 3 * (a j i / 2) ≤ a (j+1) c)
    (rich : ∀ j, Rich (p j)) (n : ℕ) :
    3^n * potential (a 0) ≤ 2^n * potential (a n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have one := step (a n) (a (n+1)) (p n) (keep n) (lift n) (rich n)
    calc
      _ = 3 * (3^n * potential (a 0)) := by ring
      _ ≤ 3 * (2^n * potential (a n)) := Nat.mul_le_mul_left _ ih
      _ = 2^n * (3 * potential (a n)) := by ring
      _ ≤ 2^n * (2 * potential (a (n+1))) := Nat.mul_le_mul_left _ one
      _ = _ := by ring

#print axioms iterate
end PairGrowth
