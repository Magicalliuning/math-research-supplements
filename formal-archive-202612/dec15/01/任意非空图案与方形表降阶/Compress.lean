import Mathlib

namespace E86Compress

-- Homogeneous positions before and after i, with or without i.
theorem dual_count (k L : ℕ) : (k+1)*L+k*L=(2*k+1)*L := by ring

theorem bound_images {F V ι κ : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V]
    [Fintype ι] [Fintype κ] (f : ι → V) (g : κ → V)
    (hi : LinearIndependent F f)
    (h : ∀ i, f i ∈ Submodule.span F (Set.range g)) :
    Fintype.card ι ≤ Fintype.card κ := by
  classical
  have h₁ : Submodule.span F (Set.range f) ≤ Submodule.span F (Set.range g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  rw [← finrank_span_eq_card hi]
  exact (Submodule.finrank_mono h₁).trans (finrank_range_le_card g)

theorem kernel_protect {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (P : V →ₗ[F] W) (E : Submodule F V)
    (hi : Set.InjOn P E) (v : V) (hv : v ∈ E) (hk : P v = 0) : v = 0 :=
  hi hv E.zero_mem (hk.trans (map_zero P).symm)

theorem rectangle (a b c d t u v w z : ZMod 2)
    (h₁ : a+t+v+z=0) (h₂ : b+t+w+z=0)
    (h₃ : c+u+v+z=0) (h₄ : d+u+w+z=0) : a+b+c+d=0 := by
  have he (x : ZMod 2) : x+x=0 := by
    rw [← two_mul, show (2 : ZMod 2)=0 by decide, zero_mul]
  linear_combination h₁+h₂+h₃+h₄-he t-he u-he v-he w-2*he z

theorem cancel_edges (a b c d : ZMod 2) (h : a+b+c+d=0) : a=b+c+d := by
  have he (x : ZMod 2) : x+x=0 := by
    rw [← two_mul, show (2 : ZMod 2)=0 by decide, zero_mul]
  linear_combination h-he b-he c-he d

theorem affine_sign (x : ℝ) (h : x^2*(1-x^2)=0) :
    x=0 ∨ x=1 ∨ x= -1 := by
  rcases mul_eq_zero.mp h with h|h
  · exact Or.inl (by nlinarith)
  · right
    have hx : (x-1)*(x+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hx with g|g
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

theorem digit_price (A e m b l : ℝ) (hA : 0 ≤ A) (he : 0 < e)
    (hl : l ≤ b) (hl' : b-e ≤ l) :
    m-e-(1+A/e)*|m-b| ≤ l-A*(if m < l-e then 1 else 0) := by
  have g := le_abs_self (m-b)
  have f := neg_le_abs (m-b)
  have hdiv := div_nonneg hA he.le
  split
  · next hh =>
    have hlow : A ≤ A/e*|m-b| := by
      calc
        A = A/e*e := (div_mul_cancel₀ A he.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hdiv
    linarith
  · nlinarith [mul_nonneg hdiv (abs_nonneg (m-b))]

-- Orthogonal finite character sums with a normalized weight p.
theorem sum_orthogonal {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (p : Ω → ℝ) (χ : ι → Ω → ℝ) (a : ι → ℝ)
    (h : ∀ i j, ∑ x, p x*χ i x*χ j x = if i=j then 1 else 0) :
    ∑ x, p x*(∑ i, a i*χ i x)^2 = ∑ i, (a i)^2 := by
  calc
    _ = ∑ x, ∑ i, ∑ j, (a i*a j)*(p x*χ i x*χ j x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ∑ j, (a i*a j)*(∑ x, p x*χ i x*χ j x) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by simp [h, sq]

theorem filtered_energy {E ι : Type*} [Fintype E] [Fintype ι]
    (a : E → ι → ℝ) (p : E → ℝ) (τ : ℝ)
    (h : ∀ i, ∑ e, p e*(a e i)^2 ≤ τ) :
    ∑ e, p e*(∑ i, (a e i)^2) ≤ (Fintype.card ι : ℝ)*τ := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp)

theorem average_square {Ω : Type*} [Fintype Ω] (p f : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    (∑ x, p x * |f x|)^2 ≤ ∑ x, p x * (f x)^2 := by
  let t := ∑ x, p x * |f x|
  have h : 0 ≤ ∑ x, p x*(f x)^2 - 2*t*(∑ x, p x * |f x|) + t^2*(∑ x, p x) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro x _
    have h' := mul_nonneg (hp x) (sq_nonneg (|f x|-t))
    rw [sub_sq, sq_abs] at h'
    linarith
  rw [hs] at h
  unfold t at h
  linarith

theorem coset_translate {V : Type*} [AddCommGroup V] [Fintype V]
    (χ : V → ℝ) (u : V) (h : ∀ x, χ (x+u) = -χ x) : ∑ x, χ x = 0 := by
  have h₁ : ∑ x, χ (x+u) = ∑ x, χ x := Equiv.sum_comp (Equiv.addRight u) χ
  simp_rw [h, Finset.sum_neg_distrib] at h₁
  linarith

theorem order_step (x y ε : ℝ) (he : 0 < ε) (hx : 3*ε/4 < x)
    (hy : y < ε/16) : 5*ε/8 < x-y := by linarith

theorem signed_average (p q d t : ℝ) (ht : 0 ≤ d) (h : |p-q| ≤ t) :
    d*|p| ≤ d*|q| + d*t := by
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ ht
  linarith [abs_sub_abs_le_abs_sub p q]

end E86Compress

#print axioms E86Compress.dual_count
#print axioms E86Compress.bound_images
#print axioms E86Compress.kernel_protect
#print axioms E86Compress.rectangle
#print axioms E86Compress.cancel_edges
#print axioms E86Compress.affine_sign
#print axioms E86Compress.digit_price
#print axioms E86Compress.sum_orthogonal
#print axioms E86Compress.filtered_energy
#print axioms E86Compress.average_square
#print axioms E86Compress.coset_translate
#print axioms E86Compress.order_step
#print axioms E86Compress.signed_average
