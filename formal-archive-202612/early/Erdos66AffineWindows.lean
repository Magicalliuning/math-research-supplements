import Mathlib

/-! Carry branches and finite sampling estimates for affine block masks. -/

namespace Erdos66AffineWindows
open Finset

/-- For each left copy digit there is exactly one right copy digit.
The indicated partition gives the multiplicities of the two outgoing carries. -/
theorem copy_branches {s e k : ℕ} (he : e < s) (hk : k ≤ 1) :
    ((range s).filter (fun c => c+k ≤ e)).card = e+1-k ∧
    ((range s).filter (fun c => e < c+k)).card = s-(e+1-k) ∧
    ∀ c < s, ∃! d : ℕ, d < s ∧ c+d+k = e + (if c+k ≤ e then 0 else s) := by
  have low : (range s).filter (fun c => c+k ≤ e) = range (e+1-k) := by
    ext c; simp only [mem_filter,mem_range]; omega
  have high : (range s).filter (fun c => e < c+k) = range s \ range (e+1-k) := by
    ext c; simp only [mem_filter,mem_range,mem_sdiff]; omega
  rw [low,high,card_range,card_sdiff_of_subset (range_mono (show e+1-k ≤ s by omega)),
    card_range,card_range]
  refine ⟨rfl,rfl,?_⟩
  intro c hc
  by_cases h : c+k ≤ e
  · simp only [if_pos h,add_zero]
    exact ⟨e-(c+k),by omega,by intro d hd; omega⟩
  · simp only [if_neg h]
    exact ⟨e+s-(c+k),by omega,by intro d hd; omega⟩

/-- Summing the independent branch bounds over all carry strings is exactly
the product of the one-coordinate sums. -/
theorem branch_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → Bool → ℕ) :
    (∑ b : ι → Bool, ∏ i, w i (b i)) = ∏ i, (w i false + w i true) := by
  classical
  rw [← Fintype.prod_sum]
  simp only [Fintype.sum_bool,add_comm]

/-- The two-point probability for nested masks under a doubly transitive
random permutation is no larger than the product of the marginals. -/
theorem nested_covariance {v a b : ℝ} (hv : 1 < v)
    (ha : 0 ≤ a) (hb : b ≤ v) :
    a*(b-1)/(v*(v-1)) ≤ (a/v)*(b/v) := by
  have vp : 0 < v := by linarith
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos vp (sub_pos.mpr hv)) (mul_pos vp vp)).mpr
  nlinarith [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hb)) vp.le]

/-- Repeated assessments of one projected address have total squared
weight bounded by the maximal multiplicity times the total weight. -/
theorem fibre_variance {ι : Type*} [Fintype ι] (weight : ι → ℝ) (B : ℝ)
    (lo : ∀ i, 0 ≤ weight i) (hi : ∀ i, weight i ≤ B) :
    (∑ i, (weight i)^2) ≤ B * ∑ i, weight i := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hi i) (lo i)

/-- The same old address occurs in at most `D.card` of the physical sum tests.
This count is taken before revealing any of the random old bits. -/
theorem private_incidence (V D J : Finset ℤ) (n : ℤ) :
    (∑ m ∈ J, ((V.filter (fun x => n-x ∈ D)).filter (fun x => m-x ∈ D)).card)
    ≤ (V.filter (fun x => n-x ∈ D)).card * D.card := by
  classical
  let T := V.filter (fun x => n-x ∈ D)
  have bound (x : ℤ) : (J.filter fun m => m-x ∈ D).card ≤ D.card := by
    apply card_le_card_of_injOn (fun m => m-x)
    · exact fun m hm => (mem_filter.mp hm).2
    · intro a _ b _ eq
      change a-x=b-x at eq
      omega
  calc
    _ = ∑ x ∈ T, (J.filter fun m => m-x ∈ D).card := by
      simp only [T,card_filter]
      exact sum_comm
    _ ≤ ∑ _x ∈ T, D.card := sum_le_sum fun x _ => bound x
    _ = _ := by simp [T]

/-- A finite family of tuple tests has one common successful orientation
if its total orbit-incidence bound is smaller than the cost of one bad test
for every orientation. Tuples, transformations and targets are distinct types. -/
theorem select_orientation {Ω X Y I : Type*} [DecidableEq Y]
    (G : Finset Ω) (U : Finset X) (J : Finset I) (R : I → Finset Y)
    (move : Ω → X → Y) (mult budget : ℕ)
    (trans : ∀ x ∈ U, ∀ y, (G.filter fun g => move g x = y).card ≤ mult)
    (small : U.card * (∑ i ∈ J, (R i).card * mult) < G.card * budget) :
    ∃ g ∈ G, ∀ i ∈ J, (U.filter fun x => move g x ∈ R i).card < budget := by
  classical
  let hits (g : Ω) (i : I) := (U.filter fun x => move g x ∈ R i).card
  have each (x : X) (hx : x ∈ U) (i : I) :
      (G.filter fun g => move g x ∈ R i).card ≤ (R i).card * mult := by
    have cover : (G.filter fun g => move g x ∈ R i) ⊆
        (R i).biUnion (fun y => G.filter fun g => move g x = y) := by
      intro g hg
      obtain ⟨hgG,hy⟩ := mem_filter.mp hg
      exact mem_biUnion.mpr ⟨move g x,hy,mem_filter.mpr ⟨hgG,rfl⟩⟩
    calc _ ≤ _ := card_le_card cover
         _ ≤ ∑ y ∈ R i, (G.filter fun g => move g x = y).card := card_biUnion_le
         _ ≤ ∑ _y ∈ R i, mult := sum_le_sum fun y _ => trans x hx y
         _ = _ := by simp
  have total : (∑ g ∈ G, ∑ i ∈ J, hits g i) ≤ U.card * ∑ i ∈ J, (R i).card * mult := by
    calc _ = ∑ i ∈ J, ∑ x ∈ U, (G.filter fun g => move g x ∈ R i).card := by
           rw [sum_comm]
           apply sum_congr rfl
           intro i _
           simp only [hits,card_filter]
           exact sum_comm
         _ = _ := sum_comm
         _ ≤ ∑ _x ∈ U, ∑ i ∈ J, (R i).card * mult :=
           sum_le_sum fun x hx => sum_le_sum fun i _ => each x hx i
         _ = _ := by simp
  by_contra! failure
  have lower (g : Ω) (hg : g ∈ G) : budget ≤ ∑ i ∈ J, hits g i := by
    obtain ⟨i,hi,h⟩ := failure g hg
    exact h.trans (single_le_sum (fun j _ => Nat.zero_le (hits g j)) hi)
  apply (Nat.not_le_of_lt small)
  calc G.card * budget = ∑ _g ∈ G, budget := by simp
       _ ≤ _ := (sum_le_sum lower).trans total

/-- In a centred difference fibre, the diagonal atom forces an additional
sum of squares on the other atoms. No uniformity of the fibre is required. -/
theorem diagonal_variance {ι : Type*} (rest : Finset ι) (delta : ι → ℝ) (diagonal : ℝ)
    (centered : diagonal + ∑ i ∈ rest, delta i = 0) :
    ((rest.card : ℝ)+1)*diagonal^2 ≤
      rest.card * (diagonal^2 + ∑ i ∈ rest, (delta i)^2) := by
  have cauchy := sq_sum_le_card_mul_sum_sq (s := rest) (f := delta)
  rw [show (∑ i ∈ rest, delta i) = -diagonal by linarith] at cauchy
  nlinarith

/-- An old mask lifted to the product group sees a sum of translated
old colour rows. The high target drops out exactly. -/
theorem lifted_mixed_row {G K I : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] (old : G → ℝ) (colour : I → G → ℝ)
    (active : K → Finset I) (shift : K → G) (s : G) (t : K) :
    (∑ z : K, ∑ x : G, (fun v : G × K => old v.1) ((s,t)-(x,z)) *
      ∑ i ∈ active z, colour i (x-shift z)) =
    ∑ z : K, ∑ i ∈ active z, ∑ y : G, old ((s-shift z)-y) * colour i y := by
  classical
  apply sum_congr rfl
  intro z _
  simp only [Prod.fst_sub]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  let e : G ≃ G := Equiv.subRight (shift z)
  apply Fintype.sum_equiv e
  intro x
  change old (s-x) * colour i (x-shift z) =
    old (s-shift z-(x-shift z)) * colour i (x-shift z)
  rw [show s-shift z-(x-shift z) = s-x by abel]

/-- A different shift and a different choice of colours in every high
fibre preserve the same relative error against a fixed earlier mask. -/
theorem inherited_mixed_bounds {G K I : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] (old : G → ℝ) (colour : I → G → ℝ)
    (active : K → Finset I) (shift : K → G) (s : G) (t : K)
    (mean : I → ℝ) (lo hi : ℝ)
    (h : ∀ i a, lo * mean i ≤ ∑ y : G, old (a-y) * colour i y ∧
      (∑ y : G, old (a-y) * colour i y) ≤ hi * mean i) :
    let row := ∑ z : K, ∑ x : G, (fun v : G × K => old v.1) ((s,t)-(x,z)) *
      ∑ i ∈ active z, colour i (x-shift z)
    let mass := ∑ z : K, ∑ i ∈ active z, mean i
    lo * mass ≤ row ∧ row ≤ hi * mass := by
  dsimp only
  rw [lifted_mixed_row]
  simp_rw [mul_sum]
  exact ⟨sum_le_sum fun z _ => sum_le_sum fun i _ => (h i (s-shift z)).1,
    sum_le_sum fun z _ => sum_le_sum fun i _ => (h i (s-shift z)).2⟩

/-- The degree-four and degree-two coefficients of a prospective monic
cubic square already contradict one another in odd characteristic. -/
theorem cubic_square_coefficients {K : Type*} [Field K] {b : K}
    (two : (2 : K) ≠ 0) (eight : (8 : K) ≠ 0)
    (fourth : 2*b = -4) (second : b^2 = -4) : False := by
  have hb : b = -2 := by
    apply mul_left_cancel₀ two
    linear_combination fourth
  rw [hb] at second
  apply eight
  linear_combination second

/-- The two leading binary forms have no common projective direction. -/
theorem cubic_quartic_direction {K : Type*} [Field K] {t : K}
    (two : (2 : K) ≠ 0) (third : t^3 = -1) (fourth : t^4 = -1) : False := by
  have ht : t = 1 := by linear_combination t*third-fourth
  rw [ht] at third
  apply two
  linear_combination third

/-- Rounding each quotient fibre by majority costs at most twice the
conditional variance of its zero-one occupancy, in counting units. -/
theorem majority_fibre_cost {I : Type*} (S : Finset I) (w : I → ℝ) (m : ℝ)
    (lo : ∀ i ∈ S, 0 ≤ w i) (hi : ∀ i ∈ S, w i ≤ m) :
    m * (∑ i ∈ S, min (w i) (m-w i)) ≤ 2 * ∑ i ∈ S, w i*(m-w i) := by
  simp_rw [mul_sum]
  apply sum_le_sum
  intro i hiS
  by_cases half : w i ≤ m-w i
  · rw [min_eq_left half]
    nlinarith [mul_nonneg (lo i hiS) (sub_nonneg.mpr half)]
  · rw [min_eq_right (le_of_not_ge half)]
    nlinarith [mul_nonneg (sub_nonneg.mpr (hi i hiS))
      (sub_nonneg.mpr (le_of_not_ge half))]

end Erdos66AffineWindows

#print axioms Erdos66AffineWindows.copy_branches
#print axioms Erdos66AffineWindows.branch_sum
#print axioms Erdos66AffineWindows.nested_covariance
#print axioms Erdos66AffineWindows.fibre_variance
#print axioms Erdos66AffineWindows.private_incidence
#print axioms Erdos66AffineWindows.select_orientation
#print axioms Erdos66AffineWindows.diagonal_variance
#print axioms Erdos66AffineWindows.lifted_mixed_row
#print axioms Erdos66AffineWindows.inherited_mixed_bounds
#print axioms Erdos66AffineWindows.cubic_square_coefficients
#print axioms Erdos66AffineWindows.cubic_quartic_direction
#print axioms Erdos66AffineWindows.majority_fibre_cost
