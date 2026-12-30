import ThroughAudit
open Set
noncomputable section
namespace V13.Orbit
variable {ι : Type} [Fintype ι] {v : ι → E} {p : ι → ι} {r : ι}

theorem heightBound (h : rooted r p) :
    ∃ d : ι → ℕ, (∀ i, i ≠ r → d (p i) < d i) ∧ ∀ i, d i ≤ Fintype.card ι - 1 := by
  classical
  obtain ⟨l,q⟩ := h
  let C := fun j => Finset.univ.filter fun i => l i < l j
  refine ⟨fun j => (C j).card,?_,?_⟩
  · intro i ne
    apply Finset.card_lt_card
    constructor
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.trans (q i ne)⟩
    intro incl
    exact lt_irrefl _ (Finset.mem_filter.mp
      (incl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q i ne⟩))).2
  intro i
  have ss : C i ⊂ Finset.univ := by
    refine ⟨Finset.subset_univ _,fun inc => ?_⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (inc (Finset.mem_univ i))).2
  have lt := Finset.card_lt_card ss
  rw [Finset.card_univ] at lt
  exact Nat.le_sub_one_of_lt lt

theorem positiveGain {x y ε : ℝ} (e : 0 ≤ ε) (h : x*(x-y) ≤ ε) :
    (max x 0)^2 ≤ (max y 0)^2 + 2*ε := by
  rcases le_total x 0 with a|a
  · rw [max_eq_right a];nlinarith [sq_nonneg (max y 0)]
  rw [max_eq_left a]
  have d := mul_le_mul_of_nonneg_left (le_max_left y 0) a
  linarith only [h,d,sq_nonneg (x-max y 0)]

omit [Fintype ι] in
theorem boundWalk (d : ι → ℕ) (down : ∀ i, i ≠ r → d (p i) < d i)
    (f : ι → ℝ) (root : f r ≤ 0) {ε : ℝ} (e : 0 ≤ ε)
    (le : ∀ i, i ≠ r → f i*(f i-f (p i)) ≤ ε) (i : ι) :
    (max (f i) 0)^2 ≤ 2*d i*ε := by
  by_cases ne : i = r
  · rw [ne,max_eq_right root];simp;positivity
  have small := boundWalk d down f root e le (p i)
  have step := positiveGain e (le i ne)
  have diff : (d (p i):ℝ)+1 ≤ d i := by exact_mod_cast down i ne
  linarith only [small,step,mul_le_mul_of_nonneg_right diff e]
termination_by d i
decreasing_by exact down i ne

theorem projectedRange (body : Body (hull v)) (tree : rooted r p)
    {u : E} (root : inner ℝ u (spoke v r) ≤ 0) {ε : ℝ} (nn : 0 ≤ ε)
    (le : ∀ i, i ≠ r → loss v p u i ≤ ε) :
    ∃ M : ℝ, 0 ≤ M ∧ M^2 ≤ 2*((Fintype.card ι - 1 : ℕ):ℝ)*ε ∧
      ∀ i, -3*M ≤ inner ℝ u (spoke v i) ∧ inner ℝ u (spoke v i) ≤ M := by
  obtain ⟨d,down,bud⟩ := heightBound tree
  let f (i) := inner ℝ u (spoke v i)
  have walk (i) (n : i ≠ r) : f i*(f i-f (p i)) ≤ ε := by
    have q := le i n
    unfold f
    rw [← inner_sub_right,spoke,spoke,sub_sub_sub_cancel_right]
    exact q
  obtain ⟨k,_,top⟩ := Finset.exists_max_image Finset.univ f ⟨r,Finset.mem_univ _⟩
  let M := max (f k) 0
  have up (i) : f i ≤ M := (top i (Finset.mem_univ _)).trans (le_max_left _ _)
  refine ⟨M,le_max_right _ _,(boundWalk d down f root nn walk k).trans ?_,fun i => ⟨?_,up i⟩⟩
  · have q : (d k:ℝ) ≤ (↑(Fintype.card ι - 1 : ℕ):ℝ) := by exact_mod_cast bud k
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q (by norm_num)) nn
  obtain ⟨j,hj⟩ := opposite body (-u) i
  rw [inner_neg_left,inner_neg_left] at hj
  change -f i ≤ -3*(-f j) at hj
  change -3*M ≤ f i
  linarith only [hj,up j]

end V13.Orbit
