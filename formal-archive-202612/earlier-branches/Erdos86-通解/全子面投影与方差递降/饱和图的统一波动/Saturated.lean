import Mathlib.Tactic

/- Finite algebra for the saturation and isolated vertex construction. -/
namespace E86Saturated
noncomputable section

theorem unique_repair {G : Type*} [AddCommGroup G] (s e : G) (hs : s+s = 0) :
    s+e = 0 ↔ e = s := by
  rw [← hs]
  exact add_left_cancel_iff

theorem same_block {G I : Type*} [AddCommGroup G] (h : I → G)
    (hi : Function.Injective h) (s : G) (i j : I)
    (a : s+h i = 0) (b : s+h j = 0) : i = j := by
  exact hi (add_left_cancel (a.trans b.symm))

/-- On the opposite corner the first repaired block remains zero. -/
theorem different_blocks {G I : Type*} [AddCommGroup G]
    (s u v : I → G) (i j : I) (ij : i ≠ j) (a : s i+u i = 0)
    (b : ∀ k, k ≠ j → v k = 0) : ¬ ∀ k, (s+u+v) k ≠ 0 := by
  intro h
  exact h i (by simp only [Pi.add_apply, a, b i ij, add_zero])

/-- The parity class plus an independent choice of isolated vertices
cannot hold both endpoints of a retained ordinary edge. -/
theorem external_safe (x y : Bool) (h : x ≠ y) (p : Bool)
    (A B : Prop) (edge : ¬ A ∧ ¬ B) :
    ¬ ((A ∨ x = p) ∧ (B ∨ y = p)) := by
  rintro ⟨hx,hy⟩
  exact h ((hx.resolve_left edge.1).trans (hy.resolve_left edge.2).symm)

theorem missing_blocked (x y : Bool) (A B : Prop) (absent : A ∨ B) :
    ∃ p : Bool, (A ∨ x = p) ∧ (B ∨ y = p) := by
  rcases absent with a|b
  · exact ⟨y, Or.inl a, Or.inr rfl⟩
  · exact ⟨x, Or.inr rfl, Or.inl b⟩

theorem score (d e P u v : ℝ) :
    u*(d+e-2*P)+v*((2*d-1+(2*e-1))/2) = (u+v)*(d+e)-2*u*P-v := by ring

theorem active_pair (p r s u v : ℝ) (hr : 0 ≤ r+s) (hs : r+s ≤ 2) (hp : 0 ≤ p) :
    2 * |u| * p - 2 * |u+v| ≤ |(u+v)*(r+s)-2*u*p| := by
  have t := abs_sub_abs_le_abs_sub (2*u*p) ((u+v)*(r+s))
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hp,
      abs_of_pos (by norm_num : (0:ℝ)<2), abs_sub_comm] at t
  linarith [mul_le_mul_of_nonneg_left hs (abs_nonneg (u+v))]

/-- Two types of comparisons eliminate any cancellation in the pencil. -/
theorem uniform_gap (A C L u v : ℝ) (ha : 0 < A) (hc : 0 < C)
    (h1 : A*|u+v| ≤ L) (h2 : 2*C*|u|-2*|u+v| ≤ L) :
    |u|+|v| ≤ ((1+2/A)/C+1/A)*L := by
  have hh : |u+v| ≤ L/A := (le_div_iff₀ ha).mpr (by linarith)
  have k : 2*|u| ≤ (1+2/A)/C*L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    rw [add_mul, div_mul_eq_mul_div, one_mul, mul_div_assoc]
    linarith
  have r : |v| ≤ |u+v| + |u| := by
    simpa using abs_sub (u+v) u
  rw [add_mul, one_div, inv_mul_eq_div]
  linarith

theorem gap_to_energy (L c V : ℝ) (hc : 0 ≤ c) (hl : c ≤ L)
    (h : L^2 ≤ 4*V) : c^2/4 ≤ V := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ L+c by linarith)]

end
end E86Saturated

#print axioms E86Saturated.unique_repair
#print axioms E86Saturated.same_block
#print axioms E86Saturated.different_blocks
#print axioms E86Saturated.external_safe
#print axioms E86Saturated.missing_blocked
#print axioms E86Saturated.score
#print axioms E86Saturated.active_pair
#print axioms E86Saturated.uniform_gap
#print axioms E86Saturated.gap_to_energy
