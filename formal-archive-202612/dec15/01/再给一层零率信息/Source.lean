import Mathlib
namespace E86Source
open Finset
open scoped RealInnerProductSpace

def lower (x : ℝ) := max (2*x-1) 0

theorem truncate_pair (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a+b ≤ 3/2) : lower a+lower b ≤ 1 := by
  unfold lower
  grind

theorem truncate_face (a b c d : ℝ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1) (h : a+b+c+d ≤ 3) :
    lower a+lower b ≤ 1 ∨ lower c+lower d ≤ 1 := by
  by_cases k : a+b ≤ 3/2
  · exact Or.inl (truncate_pair a b ha hb k)
  · exact Or.inr (truncate_pair c d hc hd (by linarith))

theorem truncation_loss (x : ℝ) : x-lower x=min x (1-x) := by
  unfold lower
  rcases le_total (2*x-1) 0 with h|h
  · rw [max_eq_right h,min_eq_left (by linarith)]
    ring
  · rw [max_eq_left h,min_eq_right (by linarith)]
    ring

theorem variance_loss (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : min x (1-x) ≤ 2*x*(1-x) := by
  rcases le_total x (1-x) with h|h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]
  · rw [min_eq_right h]
    nlinarith [mul_nonneg (show 0 ≤ 1-x by linarith) (sub_nonneg.mpr h)]

theorem chain_endpoint (v u : ℕ → ℝ) (m : ℕ)
    (h : ∀ i < m, ∀ j < m, v i+u (i+1) ≤ 1 ∨ v j+u j ≤ 1)
    (hu : 0 ≤ u 0) (hv : u m ≤ 1) :
    (∑ i ∈ range m, (v i+u (i+1))) ≤ (m:ℝ)+1 := by
  have aux (w : ℕ → ℝ) (hw : ∀ i < m, w i ≤ 1) :
      ∑ i ∈ range m, w i ≤ (m:ℝ) := by
    simpa using (sum_le_sum (s := range m) (g := fun _ => (1:ℝ))
      (fun i hi => hw i (mem_range.mp hi)))
  by_cases ha : ∀ i < m, v i+u (i+1) ≤ 1
  · linarith [aux (fun i => v i+u (i+1)) ha]
  push Not at ha
  obtain ⟨i,hi,hb⟩ := ha
  have b := aux (fun j => v j+u j)
    (fun j hj => (h i hi j hj).resolve_left (not_le.mpr hb))
  have eq := sum_range_sub u m
  simp only [sum_add_distrib, sum_sub_distrib] at b eq ⊢
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem star_gap (x y : E) (d p q : ℝ)
    (hd : d=1-⟪x,y⟫) (hp : p=1-‖x‖^2) (hq : q=1-‖y‖^2) :
    2*d-p-q=‖x-y‖^2 := by
  rw [norm_sub_sq_real]
  linarith

def slope (d : ℕ → ℝ) (i : ℕ) := d (i+1)-d i

theorem slope_order (d : ℕ → ℝ) (N : ℕ)
    (h : ∀ i, i+1 < N → 0 ≤ 2*d (i+1)-d i-d (i+2))
    (i j : ℕ) (hij : i ≤ j) (hj : j < N) : slope d j ≤ slope d i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    apply le_trans _ (ih (by omega))
    unfold slope
    linarith [h j hj]

theorem sum_slopes (d : ℕ → ℝ) (a k : ℕ) :
    ∑ i ∈ range k, slope d (a+i) = d (a+k)-d a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih]
    unfold slope
    rw [← Nat.add_assoc]
    ring

theorem cap_left (d : ℕ → ℝ) (a : ℕ)
    (hb : d a ≤ 1) (hz : 0 ≤ d 0)
    (h : ∀ i < a, slope d a ≤ slope d i) :
    a * slope d a ≤ 1 := by
  have k := sum_le_sum (s := range a) (f := fun _ => slope d a)
    (g := fun i => slope d (0+i)) (fun i hi => by simpa using h i (mem_range.mp hi))
  rw [sum_slopes] at k
  simp only [sum_const,card_range,nsmul_eq_mul,zero_add] at k
  linarith

theorem cap_right (d : ℕ → ℝ) (b k : ℕ)
    (hb : d b ≤ 1) (hz : 0 ≤ d (b+k))
    (h : ∀ i < k, slope d (b+i) ≤ slope d b) :
    -1 ≤ k * slope d b := by
  have c := sum_le_sum (s := range k) (f := fun i => slope d (b+i))
    (g := fun _ => slope d b) (fun i hi => h i (mem_range.mp hi))
  rw [sum_slopes] at c
  simp only [sum_const,card_range,nsmul_eq_mul] at c
  linarith

theorem curvature_sum (d : ℕ → ℝ) (a k : ℕ) :
    ∑ i ∈ range k, (2*d (a+i+1)-d (a+i)-d (a+i+2)) =
      slope d a-slope d (a+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,← Nat.add_assoc]
    unfold slope
    ring

theorem curvature_bound (x y D : ℝ) (hd : 0 < D)
    (h : D*x ≤ 1) (k : -1 ≤ D*y) : x-y ≤ 2/D := by
  rw [le_div_iff₀ hd]
  linarith

theorem block_cauchy (z : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ range k, z i)^2 ≤ k * ∑ i ∈ range k, (z i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (range k) (fun _ => (1:ℝ)) z

theorem adjoint_gain (x y : E) (δ : ℝ) (hy : ‖y‖ ≤ 1) (hx : ‖x‖ ≤ δ) :
    |⟪x,y⟫| ≤ δ :=
  (abs_real_inner_le_norm x y).trans
    ((mul_le_of_le_one_right (norm_nonneg x) hy).trans hx)

theorem positive_fee (a b r : ℝ) :
    max (b-r) 0 ≤ max (a-r) 0 + max (b-a) 0 := by
  apply max_le
  · linarith [le_max_left (a-r) 0,le_max_left (b-a) 0]
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem predictor_charge (b p D t em et r : ℝ)
    (h : D ≤ t+et) (k : b=p+2*t-em) :
    p-em-2*et-2*r ≤ b-2*(D+r) := by linarith

theorem markov_joint (s t c d a b : ℝ)
    (hs : 1 < s-2*c) (ht : 1 < t-2*d)
    (h : 1 ≤ a+b)
    (x : (s-1)*a ≤ c) (y : (t-1)*b ≤ d)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : False := by
  have sa : a < 1/2 := by
    by_contra! hh
    nlinarith only [x,hs,mul_nonneg (show 0 ≤ s-1 by linarith) (sub_nonneg.mpr hh)]
  have tb : b < 1/2 := by
    by_contra! hh
    nlinarith only [y,ht,mul_nonneg (show 0 ≤ t-1 by linarith) (sub_nonneg.mpr hh)]
  linarith

theorem nonpositive_chain (v u w r L : ℝ)
    (h : v ≤ L ∨ v ≤ L+u-w) (hu : u ≤ 1) (hw : -4-2*r ≤ w) (hr : 0 ≤ r) :
    v ≤ L+5+2*r := by rcases h with h | h <;> linarith

theorem clip_four (a b c d r : ℝ) (hr : 0 ≤ r)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (h : a+b+c+d ≤ 3+r) :
    max (a-r) 0 + max (b-r) 0 + max (c-r) 0 + max (d-r) 0 ≤ 3 := by
  grind

theorem binary_loss (v d r : ℝ) (hr : 0 ≤ r) :
    v-lower (max (min v d-r) 0) ≤ min v (1-v) + 2*max (v-d) 0 + 2*r := by
  unfold lower
  grind

theorem binary_symmetric (v a : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    min v (1-v) + 2*a*(1-a) ≤ 2*v*(1-v)+2*a*(1-a) := by
  linarith [variance_loss v hv hv']

theorem variance_delta (p e f : ℝ) (h : p - f = e) (k : f ≤ 1/2) :
    p-1/2 ≤ e := by linarith

end E86Source

#print axioms E86Source.truncate_pair
#print axioms E86Source.truncate_face
#print axioms E86Source.truncation_loss
#print axioms E86Source.variance_loss
#print axioms E86Source.chain_endpoint
#print axioms E86Source.star_gap
#print axioms E86Source.slope_order
#print axioms E86Source.sum_slopes
#print axioms E86Source.cap_left
#print axioms E86Source.cap_right
#print axioms E86Source.curvature_sum
#print axioms E86Source.curvature_bound
#print axioms E86Source.block_cauchy
#print axioms E86Source.adjoint_gain
#print axioms E86Source.positive_fee
#print axioms E86Source.predictor_charge
#print axioms E86Source.markov_joint
#print axioms E86Source.nonpositive_chain
#print axioms E86Source.clip_four
#print axioms E86Source.binary_loss
#print axioms E86Source.binary_symmetric
#print axioms E86Source.variance_delta
