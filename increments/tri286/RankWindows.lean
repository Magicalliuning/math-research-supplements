import OMAReductions.R_oeis_a286297_R1_H2_R1_H1_R1

/-! Different window lengths for different gap ranks. Throughout this file,
A is cumulative absolute or one-sided excess, without a square inside the sum.
We use the parent sum_windows separately for each rank. -/
namespace Tri286.Ranks
open Finset OMA.R_oeis_a286297_R1_H2_R1_H1_R1
open scoped Classical

lemma telescope (L B : ℝ) (hl : 0 < L) (hb : 0 ≤ B) (n : ℕ) :
    L*(∑ j ∈ range n, B/(L+j+1)^2) ≤ B := by
  let g (j : ℕ) := B/(L+j)
  have h (j : ℕ) (_ : j ∈ range n) : B/(L+j+1)^2 ≤ g j - g (j+1) := by
    dsimp [g]
    push_cast
    rw [← add_assoc]
    have h₁ : 0 < L+j := by positivity
    have h₂ : 0 < L+j+1 := by positivity
    field_simp
    linarith
  have hs := sum_le_sum h
  rw [sum_range_sub' g] at hs
  have h₀ : g 0=B/L := by simp [g]
  have hn : 0 ≤ g n := by dsimp [g]; positivity
  rw [mul_comm]
  apply (le_div_iff₀ hl).mp
  linarith

lemma rank_price (W A η u n : ℝ) (he : 0<η) (hu : 0<u) (hn : 0≤n) :
    (2*((2*A+W)/u)*A+n*W)/u ≤
      (5*A^2+W^2+n*W^2/(4*η))/u^2 + η*n := by
  field_simp
  nlinarith only [mul_nonneg hn (sq_nonneg (W-2*η*u)),
    mul_nonneg he.le (sq_nonneg (A-W))]

/-- Each nonzero m has a rank in [0,2N). The bound uses the fixed
window M(j) = floor((2 A(N)+W)/(L+j+1)) only for that rank. -/
lemma rank_sum (N : ℕ) (A Q : ℕ → ℝ) (ha : Monotone A) (nn : ∀ n, 0≤A n)
    (L W η : ℝ) (hl : 0 < L) (hw : 0 ≤ W) (he : 0 < η)
    (cut : ∀ n < N, ∃ (G : Finset ℕ) (j m : ℕ → ℕ),
      Set.InjOn j ↑G ∧ Q n = 2*(∑ t ∈ G, (m t:ℝ)) ∧
      ∀ t ∈ G, m t ≠ 0 → j t < 2*N ∧
        (m t:ℝ)*(L+j t+1) ≤ 2*(A n-A (n-m t))+W) :
    L*(∑ n ∈ range N, Q n) ≤
      2*(5*(A N)^2+W^2+N*W^2/(4*η))+4*η*L*N^2 := by
  let u (j : ℕ) := L+j+1
  have hu (j : ℕ) : 0 < u j := by dsimp [u]; positivity
  let M (j : ℕ) := ⌊(2*A N+W)/u j⌋₊
  let b (n j : ℕ) := (2*(A n-A (n-M j))+W)/u j
  have hpos (n j : ℕ) : 0 ≤ b n j := by
    have := sub_nonneg.mpr (ha (Nat.sub_le n (M j)))
    have := hu j
    dsimp [b]
    positivity
  have row (n : ℕ) (hn : n ∈ range N) :
      Q n ≤ 2*(∑ k ∈ range (2*N), b n k) := by
    obtain ⟨G,j,m,ji,hq,price⟩ := cut n (mem_range.mp hn)
    let S := G.filter (fun t => m t ≠ 0)
    have sub : S.image j ⊆ range (2*N) := by
      intro k hk
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hk
      obtain ⟨ht',hm⟩ := mem_filter.mp ht
      exact mem_range.mpr (price t ht' hm).1
    have eq : (∑ t ∈ G, (m t:ℝ)) = ∑ t ∈ S, (m t:ℝ) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro t ht h
      have hm : m t=0 := by_contra fun hh => h (mem_filter.mpr ⟨ht,hh⟩)
      simp [hm]
    rw [hq,eq]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hpos n i))
    rw [sum_image (ji.mono (show ↑S ⊆ (↑G : Set ℕ) from fun _ h => (mem_filter.mp h).1))]
    apply sum_le_sum
    intro t ht
    obtain ⟨ht',hm⟩ := mem_filter.mp ht
    have hh : (m t:ℝ)*u (j t) ≤ 2*(A n-A (n-m t))+W := (price t ht' hm).2
    have htM : m t ≤ M (j t) := by
      apply Nat.le_floor
      apply (le_div_iff₀ (hu _)).mpr
      linarith [ha (mem_range.mp hn).le,nn (n-m t)]
    exact (le_div_iff₀ (hu _)).mpr (by
      linarith [ha (Nat.sub_le_sub_left htM n)])
  let B := 5*(A N)^2+W^2+N*W^2/(4*η)
  have col (j : ℕ) (_ : j ∈ range (2*N)) :
      (∑ n ∈ range N, b n j) ≤ B/(L+j+1)^2 + η*N := by
    have hM : (M j:ℝ) ≤ (2*A N+W)/u j :=
      Nat.floor_le (div_nonneg (by linarith [nn N]) (hu _).le)
    dsimp only [b]
    rw [← sum_div,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
    apply le_trans _ (rank_price W (A N) η (u j) N he (hu j) (Nat.cast_nonneg _))
    apply div_le_div_of_nonneg_right _ (hu _).le
    linarith only [sum_windows N (M j) A ha nn,mul_le_mul_of_nonneg_right hM (nn N)]
  have a := sum_le_sum row
  rw [← mul_sum,sum_comm] at a
  have c := sum_le_sum col
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at c
  push_cast at c
  have t := telescope L B hl (by dsimp [B]; positivity) (2*N)
  change _ ≤ 2*B+4*η*L*N^2
  linarith only [t,mul_le_mul_of_nonneg_left a hl.le,mul_le_mul_of_nonneg_left c hl.le]

end Tri286.Ranks
