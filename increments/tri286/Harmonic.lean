import RankWindows

/-! Sum the constant part of the window price over the ranks directly.
This retains the logarithm, rather than a factor growing as a power of N. -/
namespace Tri286.Ranks
open Finset OMA.R_oeis_a286297_R1_H2_R1_H1_R1

lemma harmonic (L : ℝ) (hl : 0<L) (k : ℕ) :
    (∑ j ∈ range (2^k), 1/(L+j+1)) ≤ k+1 := by
  induction k with
  | zero =>
    simp only [pow_zero,sum_range_one,Nat.cast_zero,add_zero,zero_add]
    exact (div_le_iff₀ (by positivity : 0 < L+1)).mpr (by linarith)
  | succ k ih =>
    rw [pow_succ,mul_two,sum_range_add]
    have hs : (∑ j ∈ range (2^k), 1/(L+(↑(2^k+j : ℕ):ℝ)+1)) ≤
        ∑ _j ∈ range (2^k), 1/(2:ℝ)^k := by
      apply sum_le_sum
      intro j _
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    rw [sum_const,card_range,nsmul_eq_mul] at hs
    push_cast at hs ⊢
    rw [mul_one_div,div_self (by positivity)] at hs
    linarith

lemma harmonic_cut (L : ℝ) (hl : 0<L) (N : ℕ) :
    (∑ j ∈ range (2*N), 1/(L+j+1)) ≤ 2*Nat.log 4 N+4 := by
  let k := Nat.log 4 N
  have hn : 2*N ≤ 2^(2*k+3) := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1<4) N
    rw [show 2*k+3=2*(k+1)+1 by omega,pow_succ,pow_mul,show (2:ℕ)^2=4 by decide]
    change N < 4^(k+1) at h
    omega
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun j _ _ => by positivity)).trans ?_
  have h := harmonic L hl (2*k+3)
  push_cast at h
  dsimp [k] at h
  linarith

lemma harmonic_ranks (N : ℕ) (A Q : ℕ → ℝ) (ha : Monotone A) (nn : ∀ n, 0≤A n)
    (L W : ℝ) (hl : 0 < L) (hw : 0 ≤ W)
    (cut : ∀ n < N, ∃ (G : Finset ℕ) (j m : ℕ → ℕ),
      Set.InjOn j ↑G ∧ Q n = 2*(∑ t ∈ G, (m t:ℝ)) ∧
      ∀ t ∈ G, m t ≠ 0 → j t < 2*N ∧
        (m t:ℝ)*(L+j t+1) ≤ 2*(A n-A (n-m t))+W) :
    L*(∑ n ∈ range N, Q n) ≤
      2*(5*(A N)^2+W^2)+2*L*N*W*(2*Nat.log 4 N+4) := by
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
  let B := 5*(A N)^2+W^2
  have col (j : ℕ) (_ : j ∈ range (2*N)) :
      (∑ n ∈ range N, b n j) ≤ B/(L+j+1)^2 + N*W*(1/(L+j+1)) := by
    have hM : (M j:ℝ) ≤ (2*A N+W)/u j :=
      Nat.floor_le (div_nonneg (by linarith [nn N]) (hu _).le)
    dsimp only [b]
    rw [← sum_div,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
    apply le_trans (b:= (2*((2*A N+W)/u j)*A N+N*W)/u j)
    · apply div_le_div_of_nonneg_right _ (hu _).le
      linarith only [sum_windows N (M j) A ha nn,mul_le_mul_of_nonneg_right hM (nn N)]
    change _ ≤ B/(u j)^2 + N*W*(1/u j)
    have := hu j
    dsimp [B]
    field_simp
    linarith only [sq_nonneg (A N-W)]
  have a := sum_le_sum row
  rw [← mul_sum,sum_comm] at a
  have c := sum_le_sum col
  rw [sum_add_distrib,← mul_sum] at c
  have h := harmonic_cut L hl N
  have t := telescope L B hl (by dsimp [B]; positivity) (2*N)
  change _ ≤ 2*B+2*L*N*W*(2*Nat.log 4 N+4)
  linarith only [t,mul_le_mul_of_nonneg_left a hl.le,mul_le_mul_of_nonneg_left c hl.le,
    mul_le_mul_of_nonneg_left h (show 0 ≤ L*N*W by positivity)]

lemma quadratic_pow (n : ℕ) : (n+1)^2 ≤ 4*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hn : n<2
    · interval_cases n <;> decide
    rw [pow_succ (2:ℕ) n]
    nlinarith

lemma iter_bound (M N : ℕ) (hm : 2 ≤ M) (hn : N ≠ 0) :
    let k := Nat.log 4 N
    ((k:ℝ)+1)^2 * 2^(2*k-k/M) ≤ 4*M^2*(N:ℝ) := by
  let k := Nat.log 4 N
  have hm' : 0 < M := by omega
  have h : k+1 ≤ M*(k/M+1) := by
    have he := Nat.mod_add_div k M
    rw [mul_add,mul_one]
    have := Nat.mod_lt k hm'
    omega
  have hp : (k+1)^2 ≤ 4*M^2*2^(k/M) := calc
    _ ≤ (M*(k/M+1))^2 := Nat.pow_le_pow_left h _
    _ = M^2*(k/M+1)^2 := mul_pow _ _ _
    _ ≤ M^2*(4*2^(k/M)) := Nat.mul_le_mul_left _ (quadratic_pow _)
    _ = _ := by ring
  have hq := Nat.mul_le_mul_right (2^(2*k-k/M)) hp
  rw [mul_assoc (4*M^2),← pow_add,Nat.add_sub_of_le (by have := Nat.div_le_self k M; omega),
    pow_mul,show (2:ℕ)^2=4 by decide] at hq
  have hh := hq.trans (Nat.mul_le_mul_left (4*M^2) (Nat.pow_log_le_self 4 hn))
  dsimp only
  exact_mod_cast hh

end Tri286.Ranks
