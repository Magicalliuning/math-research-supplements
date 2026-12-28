import Mathlib

namespace E86Delete

-- The complement probe and the two shared-square restrictions.
theorem blocked (s y x z : Bool)
    (h : (y && s && x) = false) (k : (y && (!s) && z) = false) :
    y.toNat + (s && x).toNat + ((!s) && z).toNat ≤ 1 := by
  revert s y x z
  decide

theorem partition (a b u v : ℝ) (h : a+b ≤ 1)
    (ha : 1/2 ≤ a) (hb : 1/2 ≤ b)
    (hu : u+b ≤ 1) (hv : a+v ≤ 1)
    (hu' : 1/2 ≤ u) (hv' : 1/2 ≤ v) :
    a = 1/2 ∧ b = 1/2 ∧ u=a ∧ v=b := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

-- Also check the earlier three-star XOR step by atom masses, in units of 1/4.
-- Bit order is X,W,Y.  111 has mass zero.
theorem chain_step (p000 p001 p010 p011 p100 p101 p110 : ℝ)
    (tot : p000+p001+p010+p011+p100+p101+p110=4)
    (x : p100+p101+p110=2) (w : p010+p011+p110=2)
    (y : p001+p011+p101=2) (xw : p110=1) (wy : p011=1)
    (xy : p101=0 ∨ p101=1) :
    (p000=0 ∧ p010=0 ∧ p101=0) ∨
      (p001=0 ∧ p010=0 ∧ p100=0) := by
  rcases xy with h|h
  · left; constructor; · linarith
    constructor <;> linarith
  · right; constructor; · linarith
    constructor <;> linarith

theorem erasure (a b c : Bool)
    (hab : b = (!a)) (hbc : (b && c) = false) (ha : a = false) :
    c = false := by
  revert a b c
  decide

section
variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
open scoped RealInnerProductSpace

theorem swap_law (di dj : E → F) (diStar : F → E)
    (lowI lowJ : E → G) (upJ : G → E)
    (adj : ∀ x y, ⟪di x,y⟫ = ⟪x,diStar y⟫)
    (adjJ : ∀ x z, ⟪x,upJ z⟫ = ⟪lowJ x,z⟫)
    (cross : ∀ z, diStar (dj z) = upJ (lowI z)) (x : E) :
    ⟪di x,dj x⟫ = ⟪lowI x,lowJ x⟫ := by
  rw [adj, cross, adjJ, real_inner_comm]

theorem block_inner {ι κ : Type*} (A : Finset ι) (B : Finset κ)
    (u : ι → E) (v : κ → E) (p : ι → F) (q : κ → F)
    (h : ∀ i ∈ A, ∀ j ∈ B, ⟪u i,v j⟫ = ⟪p i,q j⟫) :
    ⟪∑ i ∈ A, u i, ∑ j ∈ B, v j⟫ = ⟪∑ i ∈ A, p i, ∑ j ∈ B, q j⟫ := by
  rw [sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, inner_sum]
  exact Finset.sum_congr rfl (h i hi)

theorem variance_three (a b c : E) :
    3 * (‖a‖^2 + ‖b‖^2 + ‖c‖^2) - ‖a+b+c‖^2 =
      ‖a-b‖^2 + ‖a-c‖^2 + ‖b-c‖^2 := by
  simp only [norm_add_sq_real, norm_sub_sq_real, inner_add_left]
  ring

theorem aligned (u v : E) (K δ : ℝ)
    (hu : ‖u‖^2 ≤ K+δ) (hv : ‖v‖^2 ≤ K+δ)
    (h : K-δ ≤ ⟪u,v⟫) : ‖u-v‖^2 ≤ 4*δ := by
  rw [norm_sub_sq_real]
  linarith

omit [InnerProductSpace ℝ E] in
theorem down_bridge (a b c d : E) (t : ℝ)
    (hab : ‖a-b‖ ≤ t) (hbc : ‖b-c‖ ≤ t) (hcd : ‖c-d‖ ≤ t) :
    ‖a-d‖ ≤ 3*t := by
  have ac := dist_triangle a b c
  have ad := dist_triangle a c d
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at ac ad
  linarith

theorem dyadic (u v : E) :
    2*(‖u‖^2+‖v‖^2) = ‖u+v‖^2+‖u-v‖^2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

omit [InnerProductSpace ℝ E] in
theorem telescoping (f : ℕ → E) (hf : ∀ i, ‖f i‖ ≤ 1) (t k : ℕ) :
    ‖∑ i ∈ Finset.range t, (f i - f (i+k))‖ ≤ 2*(k:ℝ) := by
  have h := Finset.sum_range_add f t k
  have g := Finset.sum_range_add f k t
  rw [Nat.add_comm k t] at g
  simp only [Nat.add_comm k] at g
  have id : (∑ i ∈ Finset.range t, (f i - f (i+k))) =
      (∑ i ∈ Finset.range k, f i) - ∑ i ∈ Finset.range k, f (t+i) := by
    rw [Finset.sum_sub_distrib]
    have e := h.symm.trans g
    exact sub_eq_sub_iff_add_eq_add.mpr e
  have bd (p : ℕ → E) (hp : ∀ i, ‖p i‖ ≤ 1) :
      ‖∑ i ∈ Finset.range k, p i‖ ≤ (k:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    exact (Finset.sum_le_sum (fun i _ => hp i)).trans (by simp)
  rw [id]
  exact (norm_sub_le _ _).trans (by
    linarith [bd f hf, bd (fun i => f (t+i)) (fun i => hf (t+i))])
end

theorem cross_margin (a b c : ℝ) (x : ℝ) (h : 4 < a)
    (h' : a ≤ b-c+x) (hx : x ≤ 1) : 3 < b-c := by linarith

theorem reverse_prefix (s q u v r : ℤ) :
    (s+q-1-u+v)+(u-v-r)=s+(q-1-r) := by ring

theorem upper_gap (a b p : ℝ) (hp : 2*p=1+a-b) (h : a ≤ b) :
    p ≤ 1/2 := by linarith

end E86Delete
#print axioms E86Delete.blocked
#print axioms E86Delete.partition
#print axioms E86Delete.chain_step
#print axioms E86Delete.erasure
#print axioms E86Delete.swap_law
#print axioms E86Delete.block_inner
#print axioms E86Delete.variance_three
#print axioms E86Delete.aligned
#print axioms E86Delete.down_bridge
#print axioms E86Delete.dyadic
#print axioms E86Delete.telescoping
#print axioms E86Delete.cross_margin
#print axioms E86Delete.reverse_prefix
#print axioms E86Delete.upper_gap
