import Parity

/-! A bounded reordering of all positive distances costs a bounded amount
in the prefix recurrence. Its negative linear drift conflicts with the
one-sided lower bound on input labels. The split is LRC07's rounded
quadratic split, as in sparse_Q. -/
namespace Tri286.Parity
open Finset OMA.R_oeis_a286297_R1_H2_R1

lemma bounded_cost (d : ℕ → ℕ) (onto : Function.Surjective d) (inj : Function.Injective d)
    (K : ℕ) (h : ∀ i, i ≤ d i+K ∧ d i ≤ i+K) (n : ℕ) :
    (∑ i ∈ range n, d i) ≤ (∑ i ∈ range n, i) + K*(2*K) := by
  let S := (range n).image d
  have card : S.card=n := by simp [S,card_image_of_injective _ inj]
  let a := n-K
  have inside : range a ⊆ S := by
    intro y hy
    obtain ⟨i,rfl⟩ := onto y
    have := mem_range.mp hy
    have := h i
    exact mem_image.mpr ⟨i,mem_range.mpr (by dsimp [a] at *; omega),rfl⟩
  have sub : range a ⊆ range n := range_mono (Nat.sub_le _ _)
  have top : (∑ i ∈ S \ range a, i) ≤ ∑ _i ∈ S \ range a, (a+2*K) := by
    apply sum_le_sum
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_sdiff.mp hi).1
    have := mem_range.mp hj
    have := h j
    dsimp [a]
    omega
  have low : (∑ _i ∈ range n \ range a, a) ≤ ∑ i ∈ range n \ range a, i := by
    apply sum_le_sum
    intro i hi
    exact le_of_not_gt fun e => (mem_sdiff.mp hi).2 (mem_range.mpr e)
  rw [sum_const,card_sdiff_of_subset inside,card,card_range,smul_eq_mul,mul_add] at top
  rw [sum_const,card_sdiff_of_subset sub,card_range,card_range,smul_eq_mul] at low
  have hK := Nat.mul_le_mul_right (2*K) (show n-a≤K by dsimp [a]; omega)
  rw [← sum_image (f:=fun i : ℕ => i) (s:=range n) inj.injOn]
  change (∑ i ∈ S, i) ≤ _
  rw [← sum_sdiff inside,← sum_sdiff sub]
  omega

lemma growing_loss (G : ℕ → ℝ) (B : ℝ) (_hb : 0≤B) (h₀ : G 0=0)
    (lo : ∃ D : ℝ, ∀ n : ℕ, -(D*(n:ℝ)) ≤ G n)
    (h : ∀ n : ℕ, ∃ p q : ℕ, p+q=n ∧ G (n+1) ≤ G p+G q-(n:ℝ)/2+B) : False := by
  have base (n : ℕ) : G n ≤ B*n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simp [h₀]
      | succ n =>
        obtain ⟨p,q,e,step⟩ := h n
        have e' : (p:ℝ)+q=n := by exact_mod_cast e
        push_cast
        linarith [ih p (by omega),ih q (by omega),congrArg (fun t => B*t) e',
          Nat.cast_nonneg (α:=ℝ) n]
  have iter (k : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, G n ≤ (B-k/2)*n+C := by
    induction k with
    | zero => exact ⟨0,le_rfl,fun n => by simpa using base n⟩
    | succ k ih =>
      obtain ⟨C,hc,hc'⟩ := ih
      refine ⟨2*C+(k:ℝ)+1,by positivity,?_⟩
      rintro (_|n)
      · rw [h₀,Nat.cast_zero,mul_zero,zero_add]
        positivity
      obtain ⟨p,q,e,s⟩ := h n
      subst n
      push_cast at *
      linarith [hc' p,hc' q,Nat.cast_nonneg (α:=ℝ) k]
  obtain ⟨D,hD⟩ := lo
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(B+D+1))
  obtain ⟨C,_,hc⟩ := iter k
  obtain ⟨n,hn⟩ := exists_nat_gt C
  linarith [hc n,hD n,mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg (α:=ℝ) n)]

lemma no_sparse (x d : ℕ → ℕ) (K B : ℕ) (L : ℝ)
    (lower : ∀ i, Real.sqrt 2*i ≤ (x i:ℝ)+L)
    (hp : Function.Bijective d) (hd : ∀ i, i ≤ d i+K ∧ d i ≤ i+K)
    (split : ∀ p q : ℕ,
      (∑ i ∈ range (p+q+1), x i) ≤
      (∑ i ∈ range p, x i)+(∑ i ∈ range q, x i)+
      (∑ i ∈ range p, (d i+1))+2*(∑ i ∈ range q, (d i+1))+B) : False := by
  let s := Real.sqrt 2
  let G (n : ℕ) := 2*(∑ i ∈ range n, (x i:ℝ))-s*n^2
  let A : ℝ := K*(2*(K:ℝ))
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have h₁ : 7/5<s := sqrt_bounds_Q.1
  have h₂ : s<3/2 := sqrt_bounds_Q.2
  have cost (n : ℕ) : 2*(∑ i ∈ range n, ((d i:ℝ)+1)) ≤ (n:ℝ)^2+n+2*A := by
    have h := Nat.cast_le (α:=ℝ) |>.mpr (bounded_cost d hp.2 hp.1 K hd n)
    have t := congrArg (Nat.cast : ℕ → ℝ) (twice_tri_Q n)
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    push_cast at h t
    dsimp [A]
    linarith
  apply growing_loss G (10+2*B+6*A) (by dsimp [A]; positivity) (by simp [G])
  · refine ⟨s+2*L,fun n => ?_⟩
    have ht := sum_le_sum (s:=range n) (fun i _ => lower i)
    rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at ht
    have t := congrArg (Nat.cast : ℕ → ℝ) (twice_tri_Q n)
    push_cast at t
    change s*_ ≤ _ at ht
    dsimp [G]
    linarith only [ht,congrArg (fun a => s*a) t]
  intro n
  obtain ⟨p,q,hp',h⟩ := rounded_quadratic_Q s hs h₁ h₂ n
  refine ⟨p,q,hp',?_⟩
  have e := Nat.cast_le (α:=ℝ) |>.mpr (split p q)
  rw [hp'] at e
  have e' : (p:ℝ)+q=n := by exact_mod_cast hp'
  dsimp [G]
  push_cast at e ⊢
  linarith only [cost p,cost q,e,h,e',h₁,Nat.cast_nonneg (α:=ℝ) p,
    mul_le_mul_of_nonneg_right h₁.le (Nat.cast_nonneg (α:=ℝ) n)]

end Tri286.Parity
