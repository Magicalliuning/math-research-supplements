import ZeroCross

/-! A simultaneous norm inequality at product zeros in all finite
bipartite dimensions. It retains both the original operator and its
first partial transpose on the same product. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder ComplexConjugate Kronecker
namespace Qutrit.ZeroTest
open U117 U126
variable {I J : Type} [Fintype I] [Fintype J]

def left (W : Bi I J) : Matrix I I ℂ :=
  Matrix.of fun i k => ∑ j, W (i,j) (k,j)

def right (W : Bi I J) : Matrix J J ℂ :=
  Matrix.of fun j l => ∑ i, W (i,j) (i,l)

def residue (W : Bi I J) : Bi I J :=
  left W ⊗ₖ right W - W*W - revA (revA W * revA W)

omit [Fintype I] [Fintype J] in
theorem rev_hermitian {W : Bi I J} (h : W.IsHermitian) : (revA W).IsHermitian := by
  ext ⟨i,j⟩ ⟨k,l⟩
  exact h.apply (k,j) (i,l)

theorem rev_energy (W : Bi I J) (a : I → ℂ) (b : J → ℂ) :
    energy (revA W) (ket a b) = energy W (ket (star a) b) := by
  have he := rev_eval W (star a) (star a) b b
  rw [star_star] at he
  exact congrArg Complex.re he

theorem kron_eval (A : Matrix I I ℂ) (B : Matrix J J ℂ) (a : I → ℂ) (b : J → ℂ) :
    evalC (A ⊗ₖ B) (ket a b) (ket a b) = evalC A a a * evalC B b b := by
  have he : (A ⊗ₖ B) *ᵥ ket a b = ket (A *ᵥ a) (B *ᵥ b) := by
    funext ⟨i,j⟩
    simp only [ket,mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [evalC,he,evalC,evalC]
  simp only [ket,dotProduct,Fintype.sum_prod_type,Pi.star_apply,star_mul]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem kron_energy {A : Matrix I I ℂ} (ha : A.IsHermitian) (B : Matrix J J ℂ)
    (a : I → ℂ) (b : J → ℂ) :
    energy (A ⊗ₖ B) (ket a b) = energy A a * energy B b := by
  have he : (evalC A a a).im = 0 := by
    have h := congrArg Complex.im (eval_swap ha a a)
    rw [Complex.conj_im] at h
    linarith
  change (evalC (A ⊗ₖ B) (ket a b) (ket a b)).re = (evalC A a a).re * (evalC B b b).re
  rw [kron_eval,Complex.mul_re,he,zero_mul,sub_zero]

omit [Fintype I] in
theorem left_hermitian {W : Bi I J} (hw : W.IsHermitian) : (left W).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp only [left,of_apply,star_sum,hw.apply]

theorem left_energy [DecidableEq J] (W : Bi I J) (a : I → ℂ) :
    (∑ j, energy W (ket a (Pi.single j 1))) = energy (left W) a := by
  have he (j : J) : evalC W (ket a (Pi.single j 1)) (ket a (Pi.single j 1)) =
      ∑ i, ∑ k, star (a i) * W (i,j) (k,j) * a k := by
    simp [evalC,ket,Pi.single_apply,dotProduct,mulVec,Fintype.sum_prod_type,
      Finset.mul_sum,mul_assoc,apply_ite (starRingEnd ℂ),ite_mul]
  change (∑ j, (evalC W (ket a (Pi.single j 1)) (ket a (Pi.single j 1))).re) = (evalC (left W) a a).re
  simp only [he,← Complex.re_sum]
  apply congrArg Complex.re
  rw [Finset.sum_comm]
  simp only [evalC,left,mulVec,dotProduct,of_apply,Finset.mul_sum,Finset.sum_mul,Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem right_energy [DecidableEq I] (W : Bi I J) (b : J → ℂ) :
    (∑ i, energy W (ket (Pi.single i 1) b)) = energy (right W) b := by
  have he (i : I) : evalC W (ket (Pi.single i 1) b) (ket (Pi.single i 1) b) =
      ∑ j, ∑ l, star (b j) * W (i,j) (i,l) * b l := by
    simp [evalC,ket,Pi.single_apply,dotProduct,mulVec,Fintype.sum_prod_type_right,
      Finset.mul_sum,mul_assoc,apply_ite (starRingEnd ℂ),ite_mul]
  change (∑ i, (evalC W (ket (Pi.single i 1) b) (ket (Pi.single i 1) b)).re) = (evalC (right W) b b).re
  simp only [he,← Complex.re_sum]
  apply congrArg Complex.re
  rw [Finset.sum_comm]
  simp only [evalC,right,mulVec,dotProduct,of_apply,Finset.mul_sum,Finset.sum_mul,Pi.star_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem entry_eval [DecidableEq I] [DecidableEq J] (W : Bi I J)
    (i : I) (j : J) (z : ProdKet I J) :
    evalC W (ket (Pi.single i 1) (Pi.single j 1)) z = (W *ᵥ z) (i,j) := by
  simp [evalC,ket,dotProduct,Fintype.sum_prod_type,Pi.single_apply,apply_ite (starRingEnd ℂ),ite_mul]

theorem double_norm {W : Bi I J} (hw : BlockPositive W) {a : I → ℂ} {b : J → ℂ}
    (hz : energy W (ket a b) = 0) :
    sqLen (W *ᵥ ket a b) + sqLen (revA W *ᵥ ket (star a) b) ≤
      energy (left W) a * energy (right W) b := by
  classical
  have he (i : I) : star (Pi.single i 1 : I → ℂ) = (Pi.single i 1 : I → ℂ) := by
    funext j; simp [Pi.single_apply,apply_ite (starRingEnd ℂ)]
  rw [sqLen_sum,sqLen_sum,Fintype.sum_prod_type,Fintype.sum_prod_type,← Finset.sum_add_distrib,
    ← left_energy,← right_energy,mul_comm (∑ j, energy W (ket a (Pi.single j 1))),Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hh := simultaneous hw (Pi.single i 1) (Pi.single j 1) hz
  rwa [he,entry_eval,entry_eval] at hh

theorem zero_bound {W : Bi I J} (hw : BlockPositive W) {a : I → ℂ} {b : J → ℂ}
    (hz : energy W (ket a b) = 0) :
    0 ≤ energy (residue W) (ket a b) := by
  have he (M : Bi I J) (hm : M.IsHermitian) (z : ProdKet I J) :
      energy (M*M) z = sqLen (M *ᵥ z) := by
    have h := energy_of_gram M z
    rwa [hm.eq] at h
  rw [residue,energy_sub,energy_sub,kron_energy (left_hermitian hw.1),
    rev_energy,he W hw.1,he _ (rev_hermitian hw.1)]
  linarith only [double_norm hw hz]

#check zero_bound
#print axioms double_norm
#print axioms zero_bound
end Qutrit.ZeroTest
