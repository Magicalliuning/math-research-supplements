import Mathlib

namespace E86Square

def Bit (a : ℝ) := a = 1 ∨ a = -1

theorem even_face (a b c d : ℕ) (h : a+b+c+d < 4) (he : (a+b+c+d)%2 = 0) :
    2*(a+b+c+d) ≤ 4 := by omega

theorem separate (a b c d e : ℝ) (hc : Bit c) (hd : Bit d) (h : a*b*c*d=e) :
    a*b=e*(c*d) := by
  rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> rw [← h] <;> ring

theorem reindex (r s i j : ℕ) (h : i+r < j+s) (hs : 1 ≤ s) :
    (j+s)-1 = j+(s-1) ∧ i+r < j+s := by omega

theorem energies (a b c d : ℝ) :
    (a+b-2*c)+(c+d-2*a)=(b-c)-(a-d) := by ring

theorem telescope (A C : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, ((A (i+1)+A i-2*C (i+1)) +
      (C (i+1)+C (i+2)-2*A (i+1))) =
    A 0 - A k + C (k+1) - C 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem doubled_split (a b c : ℝ) (h : a=b) (k : b=c) :
    a+c-2*b=0 := by linarith

theorem opposite {c d : ℝ} (hc : Bit c) (hd : Bit d) (h : c ≠ d) :
    c = -d := by
  rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> norm_num at *

theorem common {ι : Type*} (a b p q : ι → ℝ)
    (hp : ∀ i, Bit (p i)) (hq : ∀ i, Bit (q i))
    (h : ∀ i j, p i = q j → a i + b j ≤ 0)
    (ha : ∃ i, 0 < a i) (hb : ∃ j, 0 < b j) :
    ∃ c, Bit c ∧ (∀ i, 0 < a i → p i = c) ∧ (∀ j, 0 < b j → q j = -c) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have h₁ : ∀ l, 0 < b l → q l = -p i := by
    intro l hl
    apply opposite (hq l) (hp i)
    intro he
    linarith [h i l he.symm]
  refine ⟨p i, hp i, ?_, h₁⟩
  intro l hl
  have h₂ : p l = -q j := by
    apply opposite (hp l) (hq j)
    intro he
    linarith [h l j he]
  rw [h₂, h₁ j hj, neg_neg]

theorem step (x y s t u c : ℝ)
    (ht : Bit t) (hu : Bit u) (hc : Bit c) (hs : Bit s)
    (ha : 0 < s*y+t*x → s*t = c) (hb : 0 < s*y+u*x → s*u = -c) :
    s*y+t*x ≤ (x+c*y)*(t-u)/2 := by
  rcases ht with rfl|rfl <;> rcases hu with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hs with rfl|rfl <;>
    norm_num at * <;> linarith

theorem charge (a f : ℕ → ℝ) (k : ℕ) (h : ∀ i < k, a i ≤ f (i+1)-f i) :
    ∑ i ∈ Finset.range k, a i ≤ f k - f 0 := by
  calc
    _ ≤ ∑ i ∈ Finset.range k, (f (i+1)-f i) := by
      exact Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.mp hi))
    _ = _ := Finset.sum_range_sub f k

theorem gap (x y t u c : ℝ) (ht : Bit t) (hu : Bit u) (hc : Bit c)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : (x+c*y)*(t-u)/2 ≤ 2 := by
  rw [abs_le] at hx hy
  rcases ht with rfl|rfl <;> rcases hu with rfl|rfl <;>
    rcases hc with rfl|rfl <;> linarith

theorem final_bound (score δ L : ℝ) (h : 8 < L*δ) (h₁ : L*δ/4 ≤ score)
    (h₂ : score ≤ 2) : False := by linarith

theorem mul_bit {a b : ℝ} (ha : Bit a) (hb : Bit b) : Bit (a*b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num [Bit]

theorem terminal_segment (k : ℕ) (x y : ℝ) (s t : ℕ → ℝ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hs : ∀ i, Bit (s i)) (ht : ∀ i, Bit (t i))
    (hr : ∀ i < k, ∀ j < k, s i*t (i+1) = s j*t j →
      (s i*y+t (i+1)*x)+(s j*y+t j*x) ≤ 0) :
    ∑ i ∈ Finset.range k, (s i*y+t (i+1)*x) ≤ 2 := by
  let a := fun i => s i*y+t (i+1)*x
  let b := fun i => s i*y+t i*x
  change ∑ i ∈ Finset.range k, a i ≤ 2
  by_cases ha : ∃ i : Fin k, 0 < a i.val
  · by_cases hb : ∃ i : Fin k, 0 < b i.val
    · obtain ⟨c, hc, h₁, h₂⟩ := common (ι := Fin k) (fun i => a i.val)
        (fun i => b i.val) (fun i => s i.val * t (i.val+1)) (fun i => s i.val * t i.val)
        (fun i => mul_bit (hs _) (ht _)) (fun i => mul_bit (hs _) (ht _))
        (fun i j => hr i.val i.isLt j.val j.isLt) ha hb
      refine le_trans (charge a (fun i => (x+c*y)*t i/2) k ?_) ?_
      · intro i hi
        have h := step x y (s i) (t (i+1)) (t i) c (ht _) (ht _) hc (hs _)
          (h₁ ⟨i,hi⟩) (h₂ ⟨i,hi⟩)
        dsimp [a]
        linarith
      · linarith [gap x y (t k) (t 0) c (ht _) (ht _) hc hx hy]
    · push Not at hb
      refine le_trans (charge a (fun i => x*t i) k ?_) ?_
      · intro i hi
        have h := hb ⟨i,hi⟩
        dsimp [a, b] at *
        linarith
      · have hk := ht k
        have h₀ := ht 0
        rw [abs_le] at hx
        rcases hk with hk|hk <;> rcases h₀ with h₀|h₀ <;> rw [hk,h₀] <;> linarith
  · push Not at ha
    have h : ∑ i ∈ Finset.range k, a i ≤ 0 := by
      exact Finset.sum_nonpos (fun i hi => ha ⟨i,Finset.mem_range.mp hi⟩)
    linarith

end E86Square

#print axioms E86Square.even_face
#print axioms E86Square.separate
#print axioms E86Square.reindex
#print axioms E86Square.energies
#print axioms E86Square.telescope
#print axioms E86Square.doubled_split
#print axioms E86Square.opposite
#print axioms E86Square.common
#print axioms E86Square.step
#print axioms E86Square.charge
#print axioms E86Square.gap
#print axioms E86Square.final_bound
#print axioms E86Square.mul_bit
#print axioms E86Square.terminal_segment
