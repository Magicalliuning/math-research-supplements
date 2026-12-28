import Mathlib

open Finset
namespace GroupHit

theorem two_blocks {ι : Type*} (s : Finset ι) (u v a L : ι → ℝ)
    (K : ι → ι → ℝ) :
    (1 - ∑ i ∈ s, u i * L i) * (1 - ∑ j ∈ s, v j * L j) -
    (1 - ∑ i ∈ s, (u i + v i + a i) * L i
       + ∑ i ∈ s, ∑ j ∈ s, u i * v j * K i j) =
    ∑ i ∈ s, a i * L i + ∑ i ∈ s, ∑ j ∈ s, u i * v j * (L i * L j - K i j) := by
  have h : (∑ i ∈ s, ∑ j ∈ s, u i * v j * (L i * L j - K i j)) =
      (∑ i ∈ s, u i * L i) * (∑ j ∈ s, v j * L j)
       - ∑ i ∈ s, ∑ j ∈ s, u i * v j * K i j := by
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [h]
  simp only [add_mul, sum_add_distrib]
  ring

theorem lower {ι : Type*} (s : Finset ι) (u v a L : ι → ℝ)
    (K : ι → ι → ℝ) (e : ι) (he : e ∈ s) (hl : L e = 1)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i)
    (ha : ∀ i ∈ s, 0 ≤ a i * L i)
    (hk : ∀ i ∈ s, ∀ j ∈ s, K i j ≤ L i * L j) :
    a e ≤ (1 - ∑ i ∈ s, u i * L i) * (1 - ∑ j ∈ s, v j * L j) -
    (1 - ∑ i ∈ s, (u i + v i + a i) * L i
       + ∑ i ∈ s, ∑ j ∈ s, u i * v j * K i j) := by
  rw [two_blocks]
  have h1 := single_le_sum ha he
  rw [hl,mul_one] at h1
  refine le_add_of_le_of_nonneg h1 (sum_nonneg ?_)
  intro i hi
  exact sum_nonneg fun j hj =>
    mul_nonneg (mul_nonneg (hu i hi) (hv j hj)) (sub_nonneg.mpr (hk i hi j hj))

theorem square (A B C D E F G H I x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₀ : A * C ≤ B * D) (h₁ : A * F ≤ E * D)
    (h₂ : A * H ≤ B * G) (h₃ : A * I ≤ E * G) :
    A * (C + x*F + y*H + x*y*I) ≤ (B + x*E) * (D + y*G) := by
  linarith only [h₀, mul_le_mul_of_nonneg_left h₁ hx, mul_le_mul_of_nonneg_left h₂ hy,
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg hx hy)]

theorem ratio (a b x y : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hx : 0 < x)
    (hxy : x ≤ y) : a/y^2 ≤ b/x^2 := by
  exact (div_le_div_of_nonneg_left ha (sq_pos_of_pos hx)
    (pow_le_pow_left₀ hx.le hxy 2)).trans (div_le_div_of_nonneg_right hab (sq_nonneg x))

theorem probe (q h x y Z T N : ℝ) (hq : 0 < q) (hqh : q+h=1)
    (hN : N = 1-x-y+T-Z) :
    h/q*Z-(h/q)^2*N+((h/q)*(1-x))*((h/q)*(1-y)) =
      h/q^2*(Z-h*(T-x*y)) := by
  rw [hN, show h = 1-q by linarith]
  field_simp
  ring

#print axioms two_blocks
#print axioms lower
#print axioms square
#print axioms ratio
#print axioms probe
end GroupHit
