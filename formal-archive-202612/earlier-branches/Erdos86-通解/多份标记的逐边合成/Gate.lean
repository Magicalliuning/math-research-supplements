import Mathlib.Tactic

/-! Parts of a dimension-independent obstruction to edgewise amplification. -/
namespace E86Gate
noncomputable section
open Finset

variable {I : Type*}

def legal (x y z w : ℤ) : Prop := x+y ≤ 0 ∨ z+w ≤ 0

def preserves (F : (I → ℤ) → ℤ) : Prop :=
  ∀ x y z w : I → ℤ, (∀ i, legal (x i) (y i) (z i) (w i)) →
    legal (F x) (F y) (F z) (F w)

def fiber (M : Set I) (x : I → ℤ) : Prop :=
  (∀ i ∈ M, x i = -1 ∨ x i = 1) ∧ (∀ i ∉ M, x i ≤ 0)

def clip (x : ℤ) : ℤ := max (-1) (min x 1)

def signs (x : I → ℤ) : Prop := ∀ i, -1 ≤ x i ∧ x i ≤ 1

theorem clip_preserves (F : (I → ℤ) → ℤ)
    (h : ∀ x y z w, signs x → signs y → signs z → signs w →
      (∀ i, legal (x i) (y i) (z i) (w i)) → legal (F x) (F y) (F z) (F w)) :
    preserves (fun x => F (clip ∘ x)) := by
  have s (x : I → ℤ) : signs (clip ∘ x) := by
    intro i
    simp only [Function.comp_apply, clip]
    omega
  intro x y z w t
  apply h _ _ _ _ (s x) (s y) (s z) (s w)
  intro i
  have e := t i
  simp only [Function.comp_apply, clip, legal] at *
  omega

theorem witness (F : (I → ℤ) → ℤ) (h : preserves F) (x y z w : I → ℤ)
    (a : 0 < F x + F y) (b : 0 < F z + F w) :
    ∃ i, 0 < x i + y i ∧ 0 < z i + w i := by
  by_contra! no
  apply (show ¬ legal (F x) (F y) (F z) (F w) by unfold legal; omega)
  apply h
  intro i
  exact or_iff_not_imp_left.mpr (fun ht => no i (lt_of_not_ge ht))

/-- With one positive and two nonnegative outputs the three input sets intersect. -/
theorem triple (F : (I → ℤ) → ℤ) (h : preserves F) (M : Set I) (x y z : I → ℤ)
    (u : fiber M x) (v : fiber M y) (w : fiber M z)
    (a : F x = 1) (b : 0 ≤ F y) (c : 0 ≤ F z) :
    ∃ i ∈ M, x i = 1 ∧ y i = 1 ∧ z i = 1 := by
  obtain ⟨i, p, q⟩ := witness F h x y x z (by omega) (by omega)
  have hi : i ∈ M := by
    by_contra n
    have := u.2 i n
    have := v.2 i n
    omega
  exact ⟨i,hi,by have := u.1 i hi; have := v.1 i hi; have := w.1 i hi; omega⟩

/-- A witness against a proposed blocking coordinate forces triple intersection
    even after the coordinate is deleted. The fourth word need not be on the fiber. -/
theorem deleted (F : (I → ℤ) → ℤ) (h : preserves F) (M : Set I) (j : I)
    (x y z w : I → ℤ) (u : fiber M x) (v : fiber M y) (t : fiber M z)
    (hw : ∀ i, w i ≤ 1) (hj : w j = -1)
    (a : F x = 1) (b : F y = 1) (c : F z = 1) (d : 0 ≤ F w) :
    ∃ i ∈ M, i ≠ j ∧ x i = 1 ∧ y i = 1 ∧ z i = 1 := by
  obtain ⟨i, p, q⟩ := witness F h x y z w (by omega) (by omega)
  have hi : i ∈ M := by
    by_contra n
    have := u.2 i n
    have := v.2 i n
    omega
  have nu := u.1 i hi
  have nv := v.1 i hi
  have nt := t.1 i hi
  have nw := hw i
  have nij : i ≠ j := by intro e; rw [e] at q nt; omega
  exact ⟨i,hi,nij,by omega⟩

theorem cross_mask (F : (I → ℤ) → ℤ) (h : preserves F) (M N : Set I)
    (x y z w : I → ℤ) (u : fiber M x) (v : fiber M y) (t : fiber N z) (l : fiber N w)
    (a : F x = 1) (b : F y = 1) (c : F z = 1) (d : F w = 1) :
    ∃ i ∈ M ∩ N, x i = 1 ∧ y i = 1 ∧ z i = 1 ∧ w i = 1 := by
  obtain ⟨i, p, q⟩ := witness F h x y z w (by omega) (by omega)
  have hm : i ∈ M := by
    by_contra n
    have := u.2 i n
    have := v.2 i n
    omega
  have hn : i ∈ N := by
    by_contra n
    have := t.2 i n
    have := l.2 i n
    omega
  have := u.1 i hm
  have := v.1 i hm
  have := t.1 i hn
  have := l.1 i hn
  exact ⟨i,⟨hm,hn⟩,by omega⟩

/-- If the upper shadow contains the union of the missing sets of the two words,
    at least one of their outputs must be negative. -/
theorem holes (F : (I → ℤ) → ℤ) (h : preserves F) (M : Set I) (x y z : I → ℤ)
    (u : fiber M x) (v : fiber M y) (w : fiber M z) (a : F x = 1)
    (miss : ∀ i ∈ M, x i = 1 → y i ≠ 1 ∨ z i ≠ 1) :
    F y < 0 ∨ F z < 0 := by
  by_contra! no
  obtain ⟨i, hi, hx, hy, hz⟩ := triple F h M x y z u v w a no.1 no.2
  exact (miss i hi hx).elim (fun e => e hy) (fun e => e hz)

theorem level_gap (v d first : ℝ) (h₁ : 2*v ≤ d+first)
    (h₂ : first ≤ (2/3)*d) : (6/5)*v ≤ d := by linarith

theorem pivotal [Fintype I] (u : I → ℝ) (lo : ∀ i, 0 ≤ u i) (hi : ∀ i, u i ≤ 2/3) :
    ∑ i, u i ^ 2 ≤ (2/3)*∑ i, u i := by
  rw [mul_sum]
  exact sum_le_sum (fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hi i) (lo i))

theorem odds (a b A k p : ℝ) (ak : a ≤ p) (hk : 1 ≤ k) (hb : 0 ≤ b)
    (hu : A ≤ 2*b) (ha : 0 ≤ a) (step : k*a ≤ A*(1-a+k*a)) :
    a ≤ (2*p+2*(1-p)/k)*b := by
  have kp : 0 < k := by linarith
  have lo : 0 ≤ 1-a+k*a := by nlinarith
  have hi : 1-a+k*a ≤ 1-p+k*p := by nlinarith
  have h := le_trans step (mul_le_mul hu hi lo (by positivity))
  field_simp
  nlinarith only [h]

theorem log_gain (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    1+(2*q-p)/(10*q) ≤ Real.exp (Real.log (2*q/p) / 5) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < p/(2*q) by positivity)
  rw [← inv_div, Real.log_inv, inv_div] at h
  have e : (2*q-p)/(10*q) = (1-p/(2*q))/5 := by field_simp; ring
  rw [e]
  linarith [Real.add_one_le_exp (Real.log (2*q/p)/5)]

def gap (r : ℝ) := r*(r-1)*(2-r)/((r+1)*(12-r))

theorem gap_bounds (r : ℝ) (lr : 1 < r) (hr : r < 2) :
    0 < gap r ∧ gap r < r/5 := by
  unfold gap
  have rp : 0 < r := by linarith
  have hp : 0 < 12-r := by linarith
  constructor
  · exact div_pos (mul_pos (mul_pos rp (by linarith)) (by linarith)) (by positivity)
  · field_simp
    nlinarith [sq_nonneg (r-1)]

theorem coefficient (r : ℝ) (lr : 1 < r) (hr : r < 2) :
    let p := r/(1+r)
    let k := (2/(r*(r-1))) * ((12-r)/10)
    2*p+2*(1-p)/k = r-gap r := by
  have rp : 0 < r := by linarith
  have hp : 0 < 12-r := by linarith
  have hq : 0 < r-1 := by linarith
  dsimp [gap]
  field_simp
  ring

theorem good_load (r a b p q g : ℝ) (hr : 0 < r) (hq : 0 ≤ q) (hp : r*q = p)
    (neg : q ≤ b) (hg : g < r/5) (hi : (r-g)*b < a) :
    4*p/5 < a ∧ p-a ≤ r*b-a := by
  constructor <;> nlinarith

theorem four_failures (p a b c d : ℝ) (hp : 0 < p) (ha : 4*p/5 < a)
    (hb : 4*p/5 < b) (hc : 4*p/5 < c) (hd : 4*p/5 < d) :
    (p-a)+(p-b)+(p-c)+(p-d) < p := by linarith

theorem bad_cost (r g a b : ℝ) (hr : 1 < r) (hg : 0 < g)
    (hb : 0 ≤ b) (h : a ≤ (r-g)*b) :
    g*(a+b) ≤ (r+1)*(r*b-a) := by
  have hl : g*b ≤ r*b-a := by linarith
  have hu : a+b ≤ (r+1)*b := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left hu hg.le,
    mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ r+1)]

end
end E86Gate

#print axioms E86Gate.clip_preserves
#print axioms E86Gate.witness
#print axioms E86Gate.triple
#print axioms E86Gate.deleted
#print axioms E86Gate.cross_mask
#print axioms E86Gate.holes
#print axioms E86Gate.level_gap
#print axioms E86Gate.pivotal
#print axioms E86Gate.odds
#print axioms E86Gate.log_gain
#print axioms E86Gate.gap_bounds
#print axioms E86Gate.coefficient
#print axioms E86Gate.good_load
#print axioms E86Gate.four_failures
#print axioms E86Gate.bad_cost
