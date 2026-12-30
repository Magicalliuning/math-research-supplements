import Mathlib
namespace E86Pattern

theorem same_bit (q : ℝ) (h : 2*q*(1-q) = 0) : q=0 ∨ q=1 := by
  rcases mul_eq_zero.mp h with h|h
  · left; linarith
  · right; linarith

theorem bias_identity (m : ℝ) :
    m*(1-m*m)*m=m^2*(1-m^2) := by ring

theorem trivalent (m : ℝ) (h : m^2*(1-m^2)=0) : m=0 ∨ m=1 ∨ m= -1 := by
  rcases mul_eq_zero.mp h with h|h
  · left; exact sq_eq_zero_iff.mp h
  · right
    have e : (m-1)*(m+1)=0 := by nlinarith
    rcases mul_eq_zero.mp e with h|h
    · left; linarith
    · right; linarith

theorem distance_low (u : ℝ) (h : 0 ≤ u) (k : u ≤ 1/2) :
    3*(u/2)^2 ≤ u^2*(1-u^2) := by
  have hh : 0 ≤ 1/4-u^2 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg u) hh]

theorem distance_high (u : ℝ) (h : 1/2 ≤ u) (k : u ≤ 1) :
    3*((1-u)/2)^2 ≤ u^2*(1-u^2) := by
  have hu : 0 ≤ (u^2 - 1/4)*(1+u) := mul_nonneg (by nlinarith) (by linarith)
  have hv : 0 ≤ u^2*(1+u)-3*(1-u)/4 := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr k) hv]

theorem xor_edge (e x y : Bool) :
    ((e && x) ^^ (e && y)) = (e && (x ^^ y)) := by
  revert e x y
  decide

section
variable {ι V : Type*} [DecidableEq ι]

-- A term not contained in L meets a derivative already taken.
theorem crossing (A L S : Finset ι) (hS : S ⊆ A) (h : ¬ S ⊆ L) :
    ∃ i, i ∈ S ∧ i ∈ A \ L := by
  by_contra hn
  apply h
  intro i hi
  by_contra hl
  exact hn ⟨i, hi, Finset.mem_sdiff.mpr ⟨hS hi,hl⟩⟩

-- The finite linear combination after multiplying by the complement of L.
theorem isolate_minimum [AddCommMonoid V]
    (A L : Finset ι) (P : Finset (Finset ι)) (hL : L ∈ P)
    (hs : ∀ S ∈ P, S ⊆ A)
    (hmin : ∀ S ∈ P, S ⊆ L → S = L)
    (D : Finset ι → V)
    (kill : ∀ S ∈ P, (∃ i, i ∈ S ∧ i ∈ A \ L) → D S=0) :
    ∑ S ∈ P, D S = D L := by
  apply Finset.sum_eq_single_of_mem L hL
  intro S hS hn
  exact kill S hS (crossing A L S (hs S hS) (fun h => hn (hmin S hS h)))

theorem min_survivor (U S : Finset ι) (i : ι)
    (hi : i ∈ U) (hn : i ∉ S) (hs : S ⊆ U)
    (hc : U.card ≤ S.card+1) : S=U.erase i := by
  have sub : S ⊆ U.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hj), hs hj⟩
  apply Finset.eq_of_subset_of_card_le sub
  rw [Finset.card_erase_of_mem hi]
  omega
end

theorem swap_out {V : Type*} [AddCommGroup V] (x y z : V)
    (h : x+z=0) (k : y+z=0) : x=y := by
  exact add_right_cancel (h.trans k.symm)

theorem anchor_reduce {ι V : Type*} [AddCommGroup V] (A : Finset ι)
    (g : ι → V) (x : V) (B D : ι → V →+ V) (L W : V →+ V)
    (comm : ∀ i ∈ A, ∀ v, L (B i v) = B i (L v))
    (swap : ∀ i ∈ A, L (g i) = W (D i x))
    (commW : ∀ i ∈ A, ∀ v, B i (W v) = W (B i v))
    (h : ∑ i ∈ A, B i (g i)=0) :
    W (∑ i ∈ A, B i (D i x)) = 0 := by
  have hh := congrArg L h
  rw [map_sum, map_zero] at hh
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) hh
  intro i hi
  rw [comm i hi, swap i hi, commW i hi]

theorem residual (m l : ℕ) (h : 1 ≤ l) (k : l ≤ m) :
    m - l + (l - 1) = m-1 ∧ m + (l-1) ≤ 2*m-1 := by omega

theorem curl_coef (x y : Bool) (h : (x ^^ y)=false) : x=y := by
  revert x y
  decide

theorem cut_square (a b c d : Bool) :
    (((a ^^ b) ^^ (c ^^ d)) ^^ ((a ^^ c) ^^ (b ^^ d))) = false := by
  revert a b c d
  decide

theorem rank_cost {ι : Type*} (A : Finset ι) (n : ι → ℕ)
    (h : ∀ i ∈ A, 1 ≤ n i) :
    (∑ i ∈ A, n i) = A.card + ∑ i ∈ A, (n i-1) := by
  calc
    _ = ∑ i ∈ A, (1 + (n i - 1)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have := h i hi
      omega
    _ = _ := by rw [Finset.sum_add_distrib]; simp

end E86Pattern
#print axioms E86Pattern.same_bit
#print axioms E86Pattern.bias_identity
#print axioms E86Pattern.trivalent
#print axioms E86Pattern.distance_low
#print axioms E86Pattern.distance_high
#print axioms E86Pattern.xor_edge
#print axioms E86Pattern.crossing
#print axioms E86Pattern.isolate_minimum
#print axioms E86Pattern.min_survivor
#print axioms E86Pattern.swap_out
#print axioms E86Pattern.anchor_reduce
#print axioms E86Pattern.residual
#print axioms E86Pattern.curl_coef
#print axioms E86Pattern.cut_square
#print axioms E86Pattern.rank_cost
