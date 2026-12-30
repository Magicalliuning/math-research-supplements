import Erdos66BinaryLift
import Mathlib

/-! Weighted fourth-moment tests and finite counting for variable-width integer cells. -/

namespace Erdos66CoarseCarrier
open Finset AdditiveCombinatorics
open scoped Classical

/-- Weighted form of the rectangular fourth-moment estimate. It allows the mass
in a single coarse cell to be arbitrarily large. -/
theorem weighted_fourth {I J : Type*} (U : Finset I) (V : Finset J)
    (a : I → ℝ) (b : J → ℝ) (h : I → J → ℝ) :
    (∑ i ∈ U, a i * ∑ j ∈ V, b j * h i j)^4 ≤
      ((∑ i ∈ U, (a i)^2) * ∑ j ∈ V, (b j)^2)^2 *
        ∑ j ∈ V, ∑ k ∈ V, (∑ i ∈ U, h i j * h i k)^2 := by
  let row i := ∑ j ∈ V, b j * h i j
  let cor j k := ∑ i ∈ U, h i j * h i k
  have expand : ∑ i ∈ U, (row i)^2 = ∑ j ∈ V, ∑ k ∈ V, (b j * b k) * cor j k := by
    have one (i : I) : (row i)^2 = ∑ j ∈ V, ∑ k ∈ V, b j * b k * (h i j * h i k) := by
      simp only [row,sq,sum_mul,mul_sum]
      apply sum_congr rfl; intro j _; apply sum_congr rfl; intro k _; ring
    simp_rw [one]
    rw [sum_comm]; apply sum_congr rfl; intro j _; rw [sum_comm]
    simp [cor,mul_sum]
  have lhs := sum_mul_sq_le_sq_mul_sq U a row
  have hs := mul_self_le_mul_self (sq_nonneg _) lhs
  have rhs := sum_mul_sq_le_sq_mul_sq (V ×ˢ V) (fun p ↦ b p.1*b p.2) (fun p ↦ cor p.1 p.2)
  simp only [sum_product,mul_pow,← mul_sum,← sum_mul] at rhs
  calc
    _ = ((∑ i ∈ U, a i * row i)^2)*((∑ i ∈ U, a i * row i)^2) := by dsimp [row]; ring
    _ ≤ _ := hs
    _ = (∑ i ∈ U, (a i)^2)^2 * (∑ i ∈ U, (row i)^2)^2 := by ring
    _ = _ := by rw [expand]
    _ ≤ _ := mul_le_mul_of_nonneg_left rhs (sq_nonneg _)
    _ = _ := by dsimp [cor]; ring

/-- Two points assigned up to D coarse indices away from their containing cell
can move their sum by at most 2D cells downward and 2D+1 upward. -/
theorem cell_carry (x y q b c D : ℕ) (hq : 0 < q)
    (xb : x/q ≤ b+D) (bx : b ≤ x/q+D) (yc : y/q ≤ c+D) (cy : c ≤ y/q+D) :
    b+c ≤ (x+y)/q+2*D ∧ (x+y)/q ≤ b+c+2*D+1 := by
  rw [Nat.add_div hq]; split <;> omega

/-- One interval of K coarse sums charges at most K+4D+1 fine quotient cells. -/
theorem block_image (x y q b c D j K : ℕ) (hq : 0 < q)
    (xb : x/q ≤ b+D) (bx : b ≤ x/q+D) (yc : y/q ≤ c+D) (cy : c ≤ y/q+D)
    (lo : j ≤ b+c) (hi : b+c < j+K) :
    j ≤ (x+y)/q + 2*D ∧ (x+y)/q < j+K+2*D+1 := by
  obtain ⟨l,r⟩ := cell_carry x y q b c D hq xb bx yc cy
  omega

/-- The squared mass of any finite collection of sites inside an interval
is bounded by the number of available sum rows times their upper bound. -/
theorem interval_mass (S : Set ℕ) (T : Finset ℕ) (u w R : ℕ)
    (sub : ∀ i ∈ T, i ∈ S ∧ u ≤ i ∧ i < u+w)
    (rows : ∀ n ∈ Ico (2*u) (2*(u+w)), sumRep S n ≤ R) :
    T.card^2 ≤ 2*w*R := by
  classical
  let P := T ×ˢ T
  let J := Ico (2*u) (2*(u+w))
  have covers (v : ℕ × ℕ) (hv : v ∈ P) : v.1+v.2 ∈ J := by
    have ha := sub _ (mem_product.mp hv).1
    have hb := sub _ (mem_product.mp hv).2
    exact mem_Ico.mpr (by omega)
  have cnt (n : ℕ) : (P.filter (fun v ↦ v.1+v.2=n)).card ≤ sumRep S n := by
    rw [sumRep_def]; apply card_le_card
    intro v hv
    obtain ⟨hp,he⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨by simpa using he,
      (sub _ (mem_product.mp hp).1).1,(sub _ (mem_product.mp hp).2).1⟩
  calc
    T.card^2 = P.card := by simp [P,sq]
    _ = ∑ n ∈ J, (P.filter (fun v ↦ v.1+v.2=n)).card := by
      simp only [card_filter]; rw [sum_comm]; simp
      rw [filter_eq_self.mpr covers]
    _ ≤ ∑ _n ∈ J, R := sum_le_sum fun n hn ↦ (cnt n).trans (rows n hn)
    _ = _ := by simp [J,show 2*(u+w)-2*u=2*w by omega]

theorem cell_second_moment {I : Type*} (U : Finset I) (a : I → ℝ) (M : ℝ)
    (nonneg : ∀ i ∈ U, 0 ≤ a i) (bound : ∀ i ∈ U, a i ≤ M) :
    ∑ i ∈ U, (a i)^2 ≤ M*∑ i ∈ U, a i := by
  rw [mul_sum]; apply sum_le_sum; intro i hi; rw [sq]
  exact mul_le_mul_of_nonneg_right (bound i hi) (nonneg i hi)

/-- The margin in a K-row tilt survives the loss of b boundary cells. -/
theorem block_gap (K b z base missing err : ℝ)
    (lower : z*(base-missing) ≤ (1+b/K)*base+err) :
    (z-1-b/K)*base ≤ z*missing+err := by linarith

/-- A full fiber paired with a half fiber reads only a prefix of its digits.
If each adjacent pair has total one, all even-length prefixes have zero error. -/
theorem half_prefix (d : ℕ → ℝ) (paired : ∀ j, d (2*j)+d (2*j+1)=1) (k : ℕ) :
    (∑ j ∈ range (2*k), d j) = (k:ℝ) ∧
    (∑ j ∈ range (2*k+1), d j) - (2*(k:ℝ)+1)/2 = d (2*k)-1/2 := by
  have h (m : ℕ) : (∑ j ∈ range (2*m), d j) = (m:ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ,ih]
      push_cast; linarith [paired m]
  refine ⟨h k,?_⟩
  rw [sum_range_succ,h]; ring

/-- One level of disjoint rectangles costs just one bilinear norm. The row
and column Euclidean masses are added in squares, independently of digit width. -/
theorem staircase_level {I : Type*} (S : Finset I) (x a b : I → ℝ) (M : ℝ)
    (bound : ∀ i ∈ S, |x i| ≤ M*(a i*b i)) :
    |∑ i ∈ S, x i|^2 ≤ M^2*(∑ i ∈ S, (a i)^2)*(∑ i ∈ S, (b i)^2) := by
  have hh : |∑ i ∈ S, x i| ≤ M*(∑ i ∈ S, a i*b i) := by
    rw [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum bound)
  have sqh := mul_self_le_mul_self (abs_nonneg _) hh
  have cs := sum_mul_sq_le_sq_mul_sq S a b
  calc
    _ ≤ (M*(∑ i ∈ S, a i*b i))^2 := by simpa only [sq] using sqh
    _ = M^2*(∑ i ∈ S, a i*b i)^2 := mul_pow _ _ _
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left cs (sq_nonneg M)

open Filter Topology

private theorem no_linear_growth (v : ℕ → ℝ)
    (sub : Tendsto (fun n : ℕ ↦ v n / n) atTop (𝓝 0))
    (inc : ∀ᶠ n : ℕ in atTop, 1 ≤ v (n+1)-v n) : False := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp inc
  have grow (j : ℕ) : v K + j ≤ v (K+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := hK (K+j) (by omega)
      rw [Nat.add_assoc] at h
      push_cast; linarith only [ih,h]
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (sub.eventually_lt_const (by norm_num : (0:ℝ)<1/2))
  obtain ⟨s,hs⟩ := exists_nat_gt ((K:ℝ)+J+2*|v K|+2)
  have sJ : (J:ℝ)<s := by linarith [abs_nonneg (v K),show 0≤(K:ℝ) by positivity]
  have sJn : J<s := by exact_mod_cast sJ
  have small := hJ (K+s) (by omega)
  have pos : 0 < ((K+s:ℕ):ℝ) := by exact_mod_cast (show 0<K+s by omega)
  have low := grow s
  have upper := (div_lt_iff₀ pos).mp small
  push_cast at upper
  linarith only [hs,low,upper,neg_abs_le (v K),show 0≤(J:ℝ) by positivity]

/-- A sublinear sequence cannot have a nonzero limiting increment after
division by a positive scale tending to infinity. -/
theorem increment_limit_zero (v L : ℕ → ℝ) (d : ℝ)
    (sub : Tendsto (fun n : ℕ ↦ v n / n) atTop (𝓝 0)) (infL : Tendsto L atTop atTop)
    (lim : Tendsto (fun n : ℕ ↦ (v (n+1)-v n)/L n) atTop (𝓝 d)) : d=0 := by
  have rule (u : ℕ → ℝ) (a : ℝ) (ha : 0<a)
      (little : Tendsto (fun n : ℕ ↦ u n / n) atTop (𝓝 0))
      (conv : Tendsto (fun n : ℕ ↦ (u (n+1)-u n)/L n) atTop (𝓝 a)) : False := by
    apply no_linear_growth u little
    filter_upwards [conv.eventually_const_lt (show a/2<a by linarith),
      infL.eventually_ge_atTop (2/a)] with n h g
    have pos : 0<L n := lt_of_lt_of_le (by positivity : 0<2/a) g
    have gt := (lt_div_iff₀ pos).mp h
    have prod := mul_le_mul_of_nonneg_left g (show 0≤a/2 by positivity)
    rw [show a/2*(2/a)=1 by field_simp] at prod
    linarith
  rcases lt_trichotomy d 0 with h|h|h
  · exfalso
    refine rule (fun n ↦ -v n) (-d) (neg_pos.mpr h) ?_ ?_
    · simpa only [neg_div,neg_zero] using sub.neg
    · apply lim.neg.congr
      intro n
      ring
  · exact h
  · exact (rule v d h sub lim).elim

open Erdos66BinaryLift

/-- If the odd-row imbalance vanishes, even-row convergence with an unspecified
value already suffices for the exact original statement. -/
theorem original_of_even_limit (E O : Set ℕ) (c d : ℝ) (hc : c ≠ 0)
    (mean : Tendsto (fun n : ℕ ↦ conv (total E O) (total E O) n / Real.log n) atTop (𝓝 c))
    (balance : Tendsto (fun n : ℕ ↦ conv (sign E O) (sign E O) n / Real.log n) atTop (𝓝 0))
    (even : Tendsto (fun n : ℕ ↦ (sumRep (liftSet E O) (2*n):ℝ)/Real.log n) atTop (𝓝 d)) :
    type_of% @Erdos66.erdos_66 := by
  have nn (S : Set ℕ) (i : ℕ) : 0 ≤ bit S i := by unfold bit; split <;> norm_num
  have dom (i : ℕ) : bit O i ≤ total E O i := le_add_of_nonneg_left (nn E i)
  have cap (n : ℕ) : (sumRep O n : ℝ) ≤ conv (total E O) (total E O) n := by
    rw [rep_eq]; apply sum_le_sum
    intro i hi
    exact mul_le_mul (dom _) (dom _) (nn _ _) ((nn _ _).trans (dom _))
  have slow : Tendsto (fun n : ℕ ↦ Real.log n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have m := mean.mul slow
  rw [mul_zero] at m
  have sub : Tendsto (fun n : ℕ ↦ (sumRep O n:ℝ)/n) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun n ↦ by positivity) _ m
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    rw [div_mul_div_cancel₀ hl.ne']
    exact div_le_div_of_nonneg_right (cap n) (by positivity)
  have gap := even.sub ((mean.add balance).div_const 2)
  rw [add_zero] at gap
  have carry : Tendsto (fun n : ℕ ↦ ((sumRep O (n-1):ℝ)-sumRep O n)/Real.log n)
      atTop (𝓝 (d-c/2)) := by
    apply gap.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [even_identity E O n hn]; ring
  have shifted := (tendsto_add_atTop_iff_nat 1).mpr carry
  have same : d-c/2=0 := by
    apply increment_limit_zero (fun n ↦ -(sumRep O n:ℝ)) (fun n ↦ Real.log (↑(n+1):ℝ))
    · simpa only [neg_div,neg_zero] using sub.neg
    · exact (tendsto_add_atTop_iff_nat 1).mpr (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    · apply shifted.congr
      intro n
      simp only [Nat.add_sub_cancel]; ring
  exact original_of_lift E O c hc mean balance (by simpa only [same] using carry)

end Erdos66CoarseCarrier
#print axioms Erdos66CoarseCarrier.weighted_fourth
#print axioms Erdos66CoarseCarrier.cell_carry
#print axioms Erdos66CoarseCarrier.block_image
#print axioms Erdos66CoarseCarrier.interval_mass
#print axioms Erdos66CoarseCarrier.cell_second_moment
#print axioms Erdos66CoarseCarrier.block_gap

#print axioms Erdos66CoarseCarrier.half_prefix

#print axioms Erdos66CoarseCarrier.staircase_level

#print axioms Erdos66CoarseCarrier.increment_limit_zero

#print axioms Erdos66CoarseCarrier.original_of_even_limit
