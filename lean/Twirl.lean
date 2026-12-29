import CertAlgebra
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

def omega21 := Complex.exp (2 * Real.pi * Complex.I / 21)
theorem prim21 : IsPrimitiveRoot omega21 21 := by
  simpa [omega21] using Complex.isPrimitiveRoot_exp 21 (by decide)
def tw (F : ℂ → ℂ) := (∑ n ∈ Finset.range 21, F (omega21^n))/(21:ℂ)
theorem tw_sum {α : Type} [Fintype α] (f : ℂ → α → ℂ) :
    tw (fun w => ∑ i, f w i) = ∑ i, tw (fun w => f w i) := by
  unfold tw
  rw [Finset.sum_comm,Finset.sum_div]
theorem tw_mul (c : ℂ) (f : ℂ → ℂ) :
    tw (fun w => c*f w) = c*tw f := by
  rw [tw,← Finset.mul_sum,tw,mul_div_assoc]
theorem tw_add (f g : ℂ → ℂ) :
    tw (fun w => f w+g w) = tw f+tw g := by
  simp only [tw,Finset.sum_add_distrib,add_div]
theorem tw_nn (f : ℂ → ℂ) (h : ∀ w : ℂ, ‖w‖=1 → 0 ≤ (f w).re) :
    0 ≤ (tw f).re := by
  have hn : ∀ n : ℕ, ‖omega21^n‖=1 := fun n => by
    rw [norm_pow,prim21.norm'_eq_one (by decide),one_pow]
  have h0 : 0 ≤ (∑ n ∈ Finset.range 21, f (omega21^n)).re := by
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun n _ => h _ (hn n)
  rw [tw,Complex.div_re]
  norm_num
  positivity

theorem degree_bound : ∀ i : Idx, degree i ≤ 10 := by decide +kernel
theorem tw_pair (X : Op) (i j k l : Idx) :
    tw (fun w => rotate w X i j*rotate w X k l) =
    if charge (Xc i j)+charge (Xc k l)=0 then X i j*X k l else 0 := by
  have h (w : ℂ) : rotate w X i j * rotate w X k l =
      (w^(degree j+degree l)*star (w^(degree i+degree k))) * (X i j * X k l) := by
    simp only [rotate,of_apply,pow_add,star_mul]
    ring
  have hh : charge (Xc i j)+charge (Xc k l)=0 ↔ degree j+degree l=degree i+degree k := by
    simp only [charge]; omega
  unfold tw
  simp only [h,← Finset.sum_mul]
  rw [root_sum prim21 (by have := degree_bound j; have := degree_bound l; omega)
      (by have := degree_bound i; have := degree_bound k; omega)]
  by_cases he : degree j+degree l=degree i+degree k
  · rw [if_pos he,if_pos (hh.mpr he)]
    ring
  · rw [if_neg he,if_neg (mt hh.mp he),zero_mul,zero_div]

theorem tw_re (X Q : Op) (i j k l : Idx) :
    (tw (fun w => rotate w X i j * rotate w X k l)).re = unrot X Q (Xc i j) (Xc k l) := by
  rw [tw_pair,unrot]
  split <;> rfl

end
end Wave.SOS

#print axioms Wave.SOS.tw_re
#print axioms Wave.SOS.tw_nn
