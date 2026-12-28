import Mathlib

namespace E86Exit

theorem corner_cap (f u g v x y : Bool)
    (hf : f = true → g = true) (hu : u = true → v = true)
    (hc : ¬ (g = true ∧ v = true ∧ x = true ∧ y = true)) :
    f.toNat*(x.toNat+y.toNat) ≤ f.toNat + (f && !u).toNat := by
  revert f u g v x y
  decide

theorem price (m a p e s z : ℝ)
    (hl : 2*p-2*e*(1-a) ≤ z) (hu : z ≤ a+(m+1)*s) :
    (2*e-1)*a-2*(e-p) ≤ (m+1)*s := by linarith

theorem bound_pos (a p e : ℝ) (ha : 0 < a) (he : p ≤ e)
    (hc : 2*(e-p) < (2*p-1)*a) : 0 < (2*e-1)*a-2*(e-p) := by
  nlinarith

theorem intersection_exit (x y u v : Bool) :
    ((x && y) && !(u && v)).toNat ≤ (x && !u).toNat + (y && !v).toNat := by
  revert x y u v
  decide

theorem overlap_lr (a d b u : ℝ) (h : |d-b| ≤ u) : a-b-u ≤ a-d := by
  linarith [(abs_le.mp h).2]

theorem nonzero_period (a v w : ℝ) (ψ : ℝ → ℝ) (hn : v ≤ a)
    (hp : ∀ x, 0 < x → 0 < ψ x) (h : ψ (a-v-w) ≤ 2*w)
    (hz : w=0) : v=a := by
  by_contra hne
  have hp' := hp (a-v-w) (by linarith [lt_of_le_of_ne hn hne])
  linarith

theorem overlap_period (a c d e : ℝ) (h₁ : 2*a-1 ≤ a-c)
    (h₂ : e ≤ d) (ψ : ℝ → ℝ) (hm : Monotone ψ)
    (h : ψ (a-c) ≤ 2*e) : ψ (2*a-1)/2 ≤ d := by
  linarith [hm h₁]

theorem signed_split (x y : ℤ) (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) :
    |x-y| = |max x 0 - max y 0| + |max (-x) 0 - max (-y) 0| := by
  rcases (show x = -1 ∨ x = 0 ∨ x = 1 by omega) with rfl|rfl|rfl <;>
    rcases (show y = -1 ∨ y = 0 ∨ y = 1 by omega) with rfl|rfl|rfl <;> decide

theorem read_direction {D : Type*} (h : Bool → Bool → D)
    (hd : h false true ≠ h true false) (x y u v : Bool)
    (he : h x y = h u v) (he' : h y x = h v u) :
    (x.toNat:ℤ)-y.toNat = (u.toNat:ℤ)-v.toNat := by
  cases x <;> cases y <;> cases u <;> cases v <;> first | rfl | grind

theorem parity_residue (x y : ℤ) (hx : -1 ≤ x ∧ x ≤ 1)
    (hy : -1 ≤ y ∧ y ≤ 1) (hp : ¬(x=1 ∧ y=1)) (hn : ¬(x= -1 ∧ y= -1))
    (hne : x+y ≠ 0) : (x=0 ∧ y≠0) ∨ (x≠0 ∧ y=0) := by omega

theorem sample_exit (x y : Bool) :
    (if x then (1:ℤ) else 0) - (if y then 1 else 0) = 1 ↔
      x=true ∧ y=false := by
  cases x <;> cases y <;> decide

theorem two_flip_example (a b : Bool) :
    let r := fun x y : Bool => if x != y then (0:ℤ) else 1
    r a b = r (!a) (!b) ∧ r a b ≠ r (!a) b ∧ r a b ≠ -(r (!a) b) := by
  revert a b
  decide

end E86Exit

#print axioms E86Exit.corner_cap
#print axioms E86Exit.price
#print axioms E86Exit.bound_pos
#print axioms E86Exit.intersection_exit
#print axioms E86Exit.overlap_lr
#print axioms E86Exit.nonzero_period
#print axioms E86Exit.overlap_period
#print axioms E86Exit.signed_split
#print axioms E86Exit.read_direction
#print axioms E86Exit.parity_residue
#print axioms E86Exit.sample_exit
#print axioms E86Exit.two_flip_example
