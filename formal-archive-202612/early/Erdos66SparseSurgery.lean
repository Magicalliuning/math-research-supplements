import Mathlib
import FormalConjectures.ErdosProblems.«66»

/-! Finite estimates for removing representations on a periodic carrier and
rounding fractional coordinates on different scales. -/

namespace Erdos66SparseSurgery
open Finset

theorem quotient_carry (x y d : ℕ) (hd : 0 < d) :
    ∃ e ≤ 1, (x+y)/d = x/d+y/d+e := by
  rw [Nat.add_div hd]
  by_cases h : d ≤ x%d+y%d <;> simp [h]

section Field
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def graph (a b c : K) : Finset (K × K) :=
  univ.filter fun z ↦ z.2 = a*z.1^2+b*z.1+c

omit [Fintype K] [DecidableEq K] in
/-- Two quadratics agreeing at three distinct abscissas agree identically. -/
theorem three_roots {a b c x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : a*x^2+b*x+c = 0) (hy : a*y^2+b*y+c = 0) (hz : a*z^2+b*z+c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have xy : (x-y)*(a*(x+y)+b) = 0 := by linear_combination hx-hy
  have xz : (x-z)*(a*(x+z)+b) = 0 := by linear_combination hx-hz
  have s := (mul_eq_zero.mp xy).resolve_left (sub_ne_zero.mpr hxy)
  have t := (mul_eq_zero.mp xz).resolve_left (sub_ne_zero.mpr hxz)
  have az : a*(y-z)=0 := by linear_combination s-t
  have ha := (mul_eq_zero.mp az).resolve_right (sub_ne_zero.mpr hyz)
  subst a
  simp only [zero_mul, zero_add] at s
  subst b
  simpa using hx

theorem graph_inter {a b c A B C : K} (hne : a ≠ A ∨ b ≠ B ∨ c ≠ C) :
    ((graph a b c) ∩ (graph A B C)).card ≤ 2 := by
  by_contra! h
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp h
  let U := graph a b c ∩ graph A B C
  have val (i : K × K) (hi : i ∈ U) : i.2 = a*i.1^2+b*i.1+c :=
    (mem_filter.mp (mem_inter.mp hi).1).2
  have sep (i j : K × K) (hi : i∈U) (hj : j∈U) (ne : i ≠ j) : i.1 ≠ j.1 := by
    intro eq
    exact ne (Prod.ext eq (by rw [val i hi,val j hj,eq]))
  have root (i : K × K) (hi : i ∈ U) : (a-A)*i.1^2+(b-B)*i.1+(c-C)=0 := by
    have other := (mem_filter.mp (mem_inter.mp hi).2).2
    linear_combination other - val i hi
  obtain ⟨ha,hb,hc⟩ := three_roots (sep _ _ hx hy hxy) (sep _ _ hx hz hxz)
    (sep _ _ hy hz hyz) (root _ hx) (root _ hy) (root _ hz)
  rcases hne with h | h | h <;> exact h (sub_eq_zero.mp ‹_›)

omit [Fintype K] [DecidableEq K] in
/-- Coefficients distinguish translated parabolas over a field of odd
characteristic. -/
theorem translated_coefficients {a d x y X Y : K} (ha : a ≠ 0) (h2 : (2:K) ≠ 0)
    (top : a=d) (mid : -2*a*x = -2*d*X) (low : a*x^2+y = d*X^2+Y) :
    x=X ∧ y=Y := by
  subst d
  have h := mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr h2) ha) mid
  subst X
  exact ⟨rfl,add_left_cancel low⟩
end Field

section Incidence
variable {I P : Type*} [DecidableEq I] [DecidableEq P]

def overlaps (S : Finset I) (F : I → Finset P) : Finset P :=
  S.biUnion fun i ↦ (S.erase i).biUnion fun j ↦ F i ∩ F j

theorem overlaps_card (S : Finset I) (F : I → Finset P) (K : ℕ)
    (bound : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (F i ∩ F j).card ≤ K) :
    (overlaps S F).card ≤ S.card*(S.card*K) := by
  calc
    _ ≤ ∑ i ∈ S, ((S.erase i).biUnion fun j ↦ F i ∩ F j).card := card_biUnion_le
    _ ≤ ∑ i ∈ S, S.card*K := by
      apply sum_le_sum
      intro i hi
      calc
        _ ≤ ∑ j ∈ S.erase i, (F i ∩ F j).card := card_biUnion_le
        _ ≤ ∑ _j ∈ S.erase i, K := sum_le_sum fun j hj ↦
          bound i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
        _ ≤ S.card*K := by
          simpa using Nat.mul_le_mul_right K (card_le_card (erase_subset i S))
    _ = _ := by simp

theorem outside_overlap (S : Finset I) (F : I → Finset P) (w : I → ℕ)
    (z : P) (hz : z ∉ overlaps S F) (M : ℕ) (hw : ∀ i ∈ S, w i ≤ M) :
    (∑ i ∈ S with z ∈ F i, w i) ≤ M := by
  let V := S.filter fun i ↦ z ∈ F i
  have unique (i j : I) (hi : i ∈ V) (hj : j ∈ V) : i=j := by
    by_contra h
    exact hz (mem_biUnion.mpr ⟨i,(mem_filter.mp hi).1,mem_biUnion.mpr
      ⟨j,mem_erase.mpr ⟨Ne.symm h,(mem_filter.mp hj).1⟩,
        mem_inter.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩⟩⟩)
  have card : V.card ≤ 1 := card_le_one.mpr fun i hi j hj ↦ unique i j hi hj
  calc
    _ ≤ ∑ _i ∈ V, M := sum_le_sum fun i hi ↦ hw i (mem_filter.mp hi).1
    _ ≤ M := by simpa using Nat.mul_le_mul_right M card
end Incidence

noncomputable def nearest (x : ℝ) : ℝ := if x < 1/2 then 0 else 1

theorem nearest_error (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1) :
    |nearest x-x| ≤ 2*(x*(1-x)) := by
  by_cases h : x < 1/2
  · simp only [nearest,if_pos h,zero_sub,abs_neg,abs_of_nonneg lo]
    nlinarith [mul_nonneg lo (show 0 ≤ 1-2*x by linarith)]
  · simp only [nearest,if_neg h,abs_of_nonneg (sub_nonneg.mpr hi)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 2*x-1 by linarith)]

/-- A prefix variance budget controls every self-convolution row, including
the influence of decisions taken on all earlier dyadic scales. -/
theorem prefix_round (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (n : ℕ) :
    |∑ i ∈ range (n+1), (nearest (p i)*nearest (p (n-i))-p i*p (n-i))| ≤
    4 * ∑ i ∈ range (n+1), p i*(1-p i) := by
  let v (i : ℕ) := p i*(1-p i)
  have unit (i : ℕ) : |nearest (p i)| ≤ 1 := by unfold nearest; split <;> norm_num
  have row (i j : ℕ) : |nearest (p i)*nearest (p j)-p i*p j| ≤ 2*v i+2*v j := by
    rw [show nearest (p i)*nearest (p j)-p i*p j =
      (nearest (p i)-p i)*nearest (p j)+p i*(nearest (p j)-p j) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (unit j)).trans (nearest_error _ (hp i).1 (hp i).2)
    · rw [abs_mul,abs_of_nonneg (hp i).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hp i).2).trans (nearest_error _ (hp j).1 (hp j).2)
  have flip : ∑ i ∈ range (n+1), v (n-i) = ∑ i ∈ range (n+1), v i := by
    simpa using sum_range_reflect v (n+1)
  calc
    _ ≤ ∑ i ∈ range (n+1), |nearest (p i)*nearest (p (n-i))-p i*p (n-i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (n+1), (2*v i+2*v (n-i)) := sum_le_sum fun i _ ↦ row i (n-i)
    _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum,flip]; dsimp [v]; ring

open Filter Topology

theorem nearest_sum (p : ℕ → ℝ) (n : ℕ) :
    (AdditiveCombinatorics.sumRep {i | 1/2 ≤ p i} n : ℝ) =
      ∑ i ∈ range (n+1), nearest (p i)*nearest (p (n-i)) := by
  classical
  rw [AdditiveCombinatorics.sumRep_def, natCast_card_filter,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i _
  have pair (x y t : ℝ) : (if t ≤ x ∧ t ≤ y then (1:ℝ) else 0) =
      (if x < t then 0 else 1)*(if y < t then 0 else 1) := by
    split_ifs <;> grind
  exact pair _ _ _

/-- A globally calibrated profile whose accumulated variance is sublogarithmic
provides an explicit witness for the unmodified upstream statement. -/
theorem original_of_prefix_variance (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (c : ℝ) (hc : c ≠ 0)
    (mean : Tendsto (fun n : ℕ ↦ (∑ i ∈ range (n+1), p i*p (n-i))/Real.log n) atTop (𝓝 c))
    (small : Tendsto (fun n : ℕ ↦ (∑ i ∈ range (n+1), p i*(1-p i))/Real.log n)
      atTop (𝓝 0)) : type_of% @Erdos66.erdos_66 := by
  refine ⟨{i | 1/2 ≤ p i},c,hc,?_⟩
  have upper := small.const_mul 4
  rw [mul_zero] at upper
  have error : Tendsto (fun n : ℕ ↦
      (AdditiveCombinatorics.sumRep {i | 1/2 ≤ p i} n : ℝ)/Real.log n -
      (∑ i ∈ range (n+1), p i*p (n-i))/Real.log n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _) _ upper
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    rw [← sub_div,abs_div,abs_of_pos hl,nearest_sum,← sum_sub_distrib,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (prefix_round p hp n) hl.le
  simpa only [sub_add_cancel,zero_add] using error.add mean

/-- Count pairs of distinct fractional partners in the same integer row. -/
theorem repeated_partners {I P : Type*} [DecidableEq I] [DecidableEq P]
    (F : Finset I) (T : Finset P) (rows : I → Finset P) :
    (∑ n ∈ T, (F.filter fun i ↦ n ∈ rows i).offDiag.card) =
      ∑ v ∈ F.offDiag, (T.filter fun n ↦ n ∈ rows v.1 ∧ n ∈ rows v.2).card := by
  classical
  have point (n : P) : (F.filter fun i ↦ n ∈ rows i).offDiag =
      F.offDiag.filter fun v ↦ n ∈ rows v.1 ∧ n ∈ rows v.2 := by
    ext v
    simp only [mem_offDiag,mem_filter]
    tauto
  simp only [point,card_filter]
  rw [sum_comm]

theorem excess_cost (h w : ℕ) (hw : 1 ≤ w) :
    w*(h-w) ≤ h*(h-1) := by
  by_cases large : w ≤ h
  · exact Nat.mul_le_mul large (Nat.sub_le_sub_left hw h)
  · simp [Nat.sub_eq_zero_of_le (by omega : h ≤ w)]

/-- Accurate anchor rows fix any possible full-tail limit. Cofinal tests
that escape a fixed neighborhood then exclude every candidate limit. -/
theorem no_rounding_limit (f : ℕ → ℝ) (a : ℕ → ℕ) (c δ : ℝ) (positive : 0 < δ)
    (cofinal : Tendsto a atTop atTop) (anchors : Tendsto (f ∘ a) atTop (𝓝 c))
    (tests : ∀ N, ∃ n ≥ N, δ ≤ |f n - c|) :
    ¬ ∃ d, Tendsto f atTop (𝓝 d) := by
  rintro ⟨d,hd⟩
  have same : d = c := tendsto_nhds_unique (hd.comp cofinal) anchors
  subst d
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hd δ positive)
  obtain ⟨n,hn,bad⟩ := tests N
  exact (not_lt.mpr bad) (by simpa [Real.dist_eq] using hN n hn)

/-- `H` changed sites meet at most `C*H` targets through an unchanged
partner and at most `H²` more through two changed sites. -/
theorem affected_targets (D : Finset ℕ) (one : ℕ → Finset ℕ)
    (T : Finset ℕ) (C : ℕ) (deg : ∀ x ∈ D, (one x).card ≤ C)
    (covered : T ⊆ (D.biUnion one) ∪ ((D ×ˢ D).image fun z ↦ z.1+z.2)) :
    T.card ≤ D.card*C+D.card^2 := by
  refine (card_le_card covered).trans (card_union_le _ _ |>.trans (Nat.add_le_add ?_ ?_))
  · refine card_biUnion_le.trans ((sum_le_sum deg).trans ?_)
    simp
  · simpa [sq] using (card_image_le (s := D ×ˢ D) (f := fun z : ℕ × ℕ ↦ z.1+z.2))

end Erdos66SparseSurgery

#print axioms Erdos66SparseSurgery.quotient_carry
#print axioms Erdos66SparseSurgery.three_roots
#print axioms Erdos66SparseSurgery.graph_inter
#print axioms Erdos66SparseSurgery.translated_coefficients
#print axioms Erdos66SparseSurgery.overlaps_card
#print axioms Erdos66SparseSurgery.outside_overlap
#print axioms Erdos66SparseSurgery.nearest_error
#print axioms Erdos66SparseSurgery.prefix_round
#print axioms Erdos66SparseSurgery.nearest_sum
#print axioms Erdos66SparseSurgery.original_of_prefix_variance
#print axioms Erdos66SparseSurgery.repeated_partners
#print axioms Erdos66SparseSurgery.excess_cost
#print axioms Erdos66SparseSurgery.no_rounding_limit
#print axioms Erdos66SparseSurgery.affected_targets
