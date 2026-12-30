import RationalFilter
/-! The returned state is an actual matrix over Gaussian rationals.
Normalization of individual basis vectors is unnecessary for its entries. -/
open Matrix
namespace Qutrit.Exact

abbrev QOp := Matrix Ix Ix Gauss

def entryQ (q : Data) (i j : Ix) : Gauss := ∑ k,
  times (q.2.1 k,0) (times (q.1 k i) (bar (q.1 k j)))

def output (q : Data) : QOp :=
  Matrix.of fun i j => times ((sumQ (stateQ q))⁻¹,0) (entryQ q i j)

noncomputable def realize (X : QOp) : Op := Matrix.of fun i j => embed (X i j)

theorem entry_cast (q : Data) (i j : Ix) :
    embed (entryQ q i j) = assemble (columns q.1) (cast q.2.1) i j := by
  rw [entryQ,embed_sum,assemble,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [embed_mul,embed_bar,Matrix.smul_apply,outer,vecMulVec_apply,Pi.star_apply,
    Complex.real_smul,columns,column,cast]
  simp [embed]

theorem output_eq {q : Data} {n : ℕ} (h : verify q n = true) :
    realize (output q) = orbit (normalize (columns q.1))
      ((total (cast (stateQ q)))⁻¹ • cast (stateQ q)) := by
  have hs := ((verify_iff q n).mp h).2.2.1.1
  have hp (i : Fin 9) : 0 < size (columns q.1) i := by
    rw [← embed_size,cast]
    exact_mod_cast hs i
  rw [orbit_scale,show cast (stateQ q) = cast q.2.1 * size (columns q.1) by
      rw [stateQ,cast_mul,embed_size],norm_orbit hp]
  have ht : (sumQ (stateQ q) : ℝ) = total (cast q.2.1 * size (columns q.1)) := by
    rw [← embed_size,← cast_mul]
    simp [sumQ,total,stateQ,cast]
  ext i j
  rw [realize,Matrix.of_apply,output,Matrix.of_apply,embed_mul,entry_cast,
    Matrix.smul_apply,Complex.real_smul,← ht]
  simp [embed]

theorem output_bad {q : Data} {n : ℕ} (h : verify q n = true) :
    Density (realize (output q)) ∧ AbsolutePPT (realize (output q)) ∧
      ¬ Mixture (realize (output q)) := by
  rw [output_eq h]
  exact verified_density h

theorem rational_matrix_iff :
    (¬ DensityQuestion) ↔ ∃ A : QOp, Density (realize A) ∧ AbsolutePPT (realize A) ∧
      ¬ Mixture (realize A) := by
  constructor
  · intro h
    obtain ⟨q,n,hq⟩ := verified_failure.mp h
    exact ⟨_,output_bad hq⟩
  · rintro ⟨A,ha,hp,hn⟩ he
    have hm := (he _ ha.1 ha.2).mp hp 1 (by simp) (by simp)
    apply hn
    simpa using hm

#check rational_matrix_iff
#print axioms output
#print axioms output_bad
#print axioms rational_matrix_iff
end Qutrit.Exact
