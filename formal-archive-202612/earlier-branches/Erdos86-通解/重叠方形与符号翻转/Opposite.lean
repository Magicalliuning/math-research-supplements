import Mathlib.Tactic

/- Auxiliary lemmas for two coupled feasible signings. No conjecture is imported. -/
namespace E86Opposite
noncomputable section

def inner (u v : ℤ) : ℤ := if u = v then u else 0
def outer (u v : ℤ) : ℤ := if 0 < u + v then 1 else if u + v < 0 then -1 else 0
def mass (u : ℤ) : ℤ := if u = 0 then 0 else 1
def diff (u v : ℤ) : ℤ := if u = v then 0 else 1
def flip (u v : ℤ) : ℤ := if u = -v ∧ u ≠ 0 then 1 else 0

theorem common (u v x y : ℤ) (h : u + x ≤ 0) (g : v + y ≤ 0)
    (hu : -1 ≤ u) (hv : -1 ≤ v) (hx : -1 ≤ x) (hy : -1 ≤ y) :
    inner u v + inner x y ≤ 0 := by
  unfold inner
  split_ifs <;> omega

theorem common_outer (u v x y : ℤ) (h : u + x ≤ 0) (g : v + y ≤ 0) :
    outer u v + outer x y ≤ 0 := by
  unfold outer
  split_ifs <;> omega

theorem signs (u v : ℤ) (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1) :
    inner u v + outer u v = u + v := by
  unfold inner outer
  split_ifs <;> omega

theorem activity (u v : ℤ) (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1) :
    2 * mass (inner u v) = mass u + mass v - diff u v - flip u v ∧
    mass (inner u v) + mass (outer u v) = mass u + mass v - 2 * flip u v := by
  have cu : u = -1 ∨ u = 0 ∨ u = 1 := by omega
  have cv : v = -1 ∨ v = 0 ∨ v = 1 := by omega
  rcases cu with rfl|rfl|rfl <;> rcases cv with rfl|rfl|rfl <;> decide

/-- The failing arm in the other signing forces the perpendicular arm there. -/
theorem exit_pressure (v s t : ℤ) (hv : -1 ≤ v) (nf : v ≠ -1)
    (noCommon : ¬ (s ≤ 0 ∧ t ≤ 0))
    (other : 1 + v ≤ 0 ∨ t ≤ 0) :
    0 < 1 + v ∧ 0 < s ∧ t ≤ 0 := by omega

theorem lost_protection (u v : ℤ) (h : u + v ≤ 0)
    (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1)
    (pos : u = 1 ∨ v = 1) : (u = -1 ∧ v = 1) ∨ (v = -1 ∧ u = 1) := by omega

/-- If the two arms were available jointly, a flipped minus could only
    have been paired with a flipped plus. -/
theorem inside (v : ℤ) (low : -1 ≤ v) (prot : 1 + v ≤ 0) : v = -1 := by omega

theorem overlap (x y z w a b : ℤ) (hx : 0 < x + a) (hy : 0 < y + b)
    (legal : x + z ≤ 0 ∨ y + w ≤ 0) : a ≠ z ∨ b ≠ w := by omega

theorem deficit (lam p q u w : ℝ) (best : p-w-lam*(q-u) ≤ p-lam*q) :
    lam*u ≤ w := by linarith

theorem two_steps (a b x y z : ℝ) (ha : 0 ≤ a) (hxy : b*x ≤ y) (hyz : a*y ≤ z) :
    (a*b)*x ≤ z := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hxy ha).trans hyz

theorem tail (l : ℝ) (hl : 0 ≤ l) (x : ℕ → ℝ)
    (h : ∀ j, l * x (j+1) ≤ x j) (m : ℕ) : l^m * x m ≤ x 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h m) (pow_nonneg hl m)).trans ih

/-- V is the set of flips. Outside targets are recorded on their source. -/
def far {V : Type*} (arc : V → V → Prop) (last : V → Prop) : ℕ → Set V
  | 0 => Set.univ
  | n+1 => {x | ¬ last x ∧ ∀ y, arc x y → y ∈ far arc last n}

theorem escape {V : Type*} (arc : V → V → Prop) (last : V → Prop)
    (w : Set V → ℝ) (l : ℝ) (hl : 0 ≤ l)
    (expand : ∀ U W : Set V, (∀ x ∈ U, ¬ last x) →
      (∀ x ∈ U, ∀ y, arc x y → y ∈ W) → l*w U ≤ w W)
    (m : ℕ) : l^m * w (far arc last m) ≤ w Set.univ := by
  have step : ∀ j, l * w (far arc last (j+1)) ≤ w (far arc last j) := by
    intro j
    apply expand
    · intro x hx
      rw [far] at hx
      exact hx.1
    · intro x hx
      rw [far] at hx
      exact hx.2
  simpa only [far] using tail l hl (fun j => w (far arc last j)) step m

theorem no_closed {V : Type*} (arc : V → V → Prop) (last : V → Prop)
    (w : Set V → ℝ)
    (strict : ∀ U : Set V, 0 < w U → (∀ x ∈ U, ¬ last x) →
      (∀ x ∈ U, ∀ y, arc x y → y ∈ U) → False) :
    w (⋂ n, far arc last n) ≤ 0 := by
  by_contra! pos
  apply strict _ pos
  · intro x hx
    have a := Set.mem_iInter.mp hx 1
    rw [far] at a
    exact a.1
  · intro x hx y hxy
    refine Set.mem_iInter.mpr (fun n => ?_)
    have a := Set.mem_iInter.mp hx (n+1)
    rw [far] at a
    exact a.2 y hxy

theorem merge_score (l z a ai ao f : ℝ) (eq : ai + ao = 2*a - 2*f) :
    ((1+l)*z-(l-1)*(ai+ao))/2 =
    ((1+l)*z-(l-1)*(2*a))/2 + (l-1)*f := by rw [eq]; ring

theorem cost (l t a f d s si so ai b m r : ℝ)
    (merged : si + so = 2*s + (l-1)*f) (commonMass : 2*ai = 2*a-d-f)
    (repair : si - t*ai + so ≤ b + m + r) :
    (l-1)*f + t*(d+f)/2 ≤ b + m - 2*s + t*a + r := by
  linear_combination repair - merged + t/2 * commonMass

theorem separated (x t d f l err bill : ℝ) (ht : 0 ≤ t) (hl : 1 ≤ l) (hf : 0 ≤ f)
    (h : (l-1)*f + t*(d+f)/2 ≤ err + bill) (hd : x^2 ≤ 2*d) :
    t*x^2/4 ≤ err + bill := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hl) hf
  have h₂ := mul_nonneg ht hf
  have h₃ := mul_le_mul_of_nonneg_left hd ht
  linarith

theorem forced_score (b t a a' s : ℝ) (ht : 0 < t)
    (bound : s ≤ b) (comp : b-t*a ≤ s-t*a') : a' ≤ a := by
  by_contra! h
  have := mul_lt_mul_of_pos_left h ht
  linarith

end
end E86Opposite

#print axioms E86Opposite.common
#print axioms E86Opposite.common_outer
#print axioms E86Opposite.signs
#print axioms E86Opposite.activity
#print axioms E86Opposite.exit_pressure
#print axioms E86Opposite.lost_protection
#print axioms E86Opposite.inside
#print axioms E86Opposite.overlap
#print axioms E86Opposite.deficit
#print axioms E86Opposite.two_steps
#print axioms E86Opposite.tail
#print axioms E86Opposite.escape
#print axioms E86Opposite.no_closed
#print axioms E86Opposite.merge_score
#print axioms E86Opposite.cost
#print axioms E86Opposite.separated
#print axioms E86Opposite.forced_score
