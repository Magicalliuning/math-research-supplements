import Energy
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube

def av (f : Col → ℂ) : ℂ :=
  let t (z : ℂ) := f ![1,z,0] + f ![1,0,z] + f ![0,1,z]
  (t 1 + t (-1) + t Complex.I + t (-Complex.I))/4
theorem av_mono {f g : Col → ℂ} (h : ∀ x, (f x).re ≤ (g x).re) :
    (av f).re ≤ (av g).re := by
  have z (a b c d : ℂ) : ((a+b+c+d)/4).re = (a.re+b.re+c.re+d.re)/4 := by
    rw [show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,Complex.div_ofReal_re]
    simp
  simp only [av,z,Complex.add_re]
  exact div_le_div_of_nonneg_right
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (h _) (h _)) (h _))
      (add_le_add (add_le_add (h _) (h _)) (h _))) (add_le_add (add_le_add (h _) (h _)) (h _)))
      (add_le_add (add_le_add (h _) (h _)) (h _))) (by norm_num)

theorem av_sum {ι : Type} [Fintype ι] (f : ι → Col → ℂ) :
    av (fun x => ∑ i, f i x) = ∑ i, av (f i) := by
  simp only [av,← Finset.sum_add_distrib,Finset.sum_div]
theorem av_add (f g : Col → ℂ) :
    av (fun x => f x + g x) = av f + av g := by
  unfold av
  dsimp only
  ring
theorem av_mul (z : ℂ) (f : Col → ℂ) :
    av (fun x => f x * z) = av f * z := by
  unfold av
  dsimp only
  ring

def mon (i j k l : I3) (x : Col) := x i * star (x j) * x k * star (x l)

set_option maxHeartbeats 2500000 in
theorem av_index (i j k l : I3) : av (mon i j k l) =
    (if i=j ∧ k=l then (1:ℂ) else 0) + (if i=l ∧ k=j then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [av,mon,Complex.I_mul_I,Complex.star_def,Complex.I_sq,Complex.conj_I]

theorem av_four (f : I3 → I3 → I3 → I3 → ℂ) :
    av (fun x => ∑ i, ∑ j, ∑ k, ∑ l, mon i j k l x * f i j k l) =
    ∑ i, ∑ k, (f i i k k + f i k k i) := by
  simp only [av_sum,av_mul,av_index,add_mul,Finset.sum_add_distrib,
    ite_mul,one_mul,zero_mul,ite_and]
  congr 1
  · simp
  · simp


end
end Wave.Witness

#print axioms Wave.Witness.av_four
