import ExtremeMetric
import RankGap
import Mathlib.Analysis.Matrix.Spectrum

/-!
A trace-one singular metric in the tree slice has rank exactly two.
The two surviving rows can be chosen perpendicular. Rank one is ruled out
using the full box and the rooted order, including zero-length steps.
-/
noncomputable section
namespace V13.Orbit.Extreme
open Matrix

variable {z w : Six}

theorem eqOfEval (h : ∀ x y, evaluate x y z = evaluate x y w) : z=w := by
  have h0 := h (axis 0) (axis 0)
  have h1 := h (axis 1) (axis 1)
  have h2 := h (axis 2) (axis 2)
  have h3 := h (axis 0) (axis 1)
  have h4 := h (axis 0) (axis 2)
  have h5 := h (axis 1) (axis 2)
  simp [pairSix,axis] at h0 h1 h2 h3 h4 h5
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem orderedFrame (z : Six) :
    ∃ (e : OrthonormalBasis (Fin 3) ℝ E) (l : Fin 3 → ℝ),
      (∀ i, l 2 ≤ l i) ∧ ∀ i, action (full z) (e i) = l i • e i := by
  let e := (fullSym z).eigenvectorBasis
  let l := (fullSym z).eigenvalues
  have eq (i) : action (full z) (e i) = l i • e i := by
    ext j
    exact congrFun ((fullSym z).mulVec_eigenvectorBasis i) j
  obtain ⟨i,_,low⟩ := Finset.exists_min_image Finset.univ l Finset.univ_nonempty
  let a := Equiv.swap i 2
  refine ⟨e.reindex a,l ∘ a.symm,fun j => ?_,fun j => ?_⟩
  · have hit : a.symm 2 = i := by simp [a]
    simp only [Function.comp_apply,hit]
    exact low _ (Finset.mem_univ _)
  rw [OrthonormalBasis.reindex_apply]
  exact eq _

theorem spectralPair {e : OrthonormalBasis (Fin 3) ℝ E} {l : Fin 3 → ℝ}
    (eq : ∀ i, action (full z) (e i) = l i • e i) (x y : E) :
    evaluate x y z = ∑ i, l i * inner ℝ (e i) x * inner ℝ (e i) y := by
  change inner ℝ x (action (full z) y) = _
  have h := congrArg (action (full z)) (e.sum_repr' y)
  rw [← h,map_sum,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,eq,inner_smul_right,inner_smul_right,real_inner_comm (e i) x]
  ring

theorem planeFactor (h : psd z) (bad : z ∉ positiveMetrics) :
    ∃ (e : OrthonormalBasis (Fin 3) ℝ E) (s t : ℝ), z = shadow (s • e 0) (t • e 1) := by
  obtain ⟨e,l,low,eq⟩ := orderedFrame z
  have nn (i) : 0 ≤ l i := by
    have p : 0 ≤ inner ℝ (e i) (action (full z) (e i)) := h _
    rw [eq,inner_smul_right,real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow,mul_one] at p
    exact p
  have zero : l 2 = 0 := by
    refine le_antisymm (le_of_not_gt ?_) (nn _)
    intro pos
    apply bad
    refine ⟨l 2,pos,fun x => ?_⟩
    rw [spectralPair eq,← e.sum_sq_inner_right x,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_assoc (l i),← sq]
    exact mul_le_mul_of_nonneg_right (low i) (sq_nonneg _)
  refine ⟨e,Real.sqrt (l 0),Real.sqrt (l 1),eqOfEval fun x y => ?_⟩
  rw [spectralPair eq,shadowEval]
  simp [real_inner_smul_left,Fin.sum_univ_succ,zero]
  ring_nf
  rw [Real.sq_sqrt (nn 0),Real.sq_sqrt (nn 1)]
  ring

variable {ι : Type} [Fintype ι] {v : ι → E} {p : ι → ι} {r : ι}

theorem noSingle (bx : box v r) (tree : rooted r p) (a : E)
    (mem : projCoord a ∈ slice v r p) : False := by
  have q := rankBound bx tree a (ε:=0) le_rfl (fun i n => by
    have e := mem.2.2 i n
    rwa [testRow,evalProj] at e)
  rw [mul_zero] at q
  have az : a = 0 := by
    by_contra nz
    exact (sq_pos_of_pos (norm_pos_iff.mpr nz)).not_ge q
  have eq := mem.1
  simp [az,tr,projCoord] at eq

theorem twoAxes (bx : box v r) (tree : rooted r p) (mem : z ∈ slice v r p)
    (bad : z ∉ positiveMetrics) :
    ∃ a b c : E, a ≠ 0 ∧ b ≠ 0 ∧ inner ℝ a b = 0 ∧ generates a b c ∧ z = shadow a b := by
  obtain ⟨e,s,t,h⟩ := planeFactor mem.2.1 bad
  have az : s • e 0 ≠ 0 := by
    intro zero
    apply noSingle bx tree (t • e 1)
    rw [h,shadow,zero,show projCoord 0 = 0 by ext i;fin_cases i <;> simp [projCoord],
      zero_add] at mem
    exact mem
  have bz : t • e 1 ≠ 0 := by
    intro zero
    apply noSingle bx tree (s • e 0)
    rw [h,shadow,zero,show projCoord 0 = 0 by ext i;fin_cases i <;> simp [projCoord],
      add_zero] at mem
    exact mem
  refine ⟨_,_,e 2,az,bz,?_,?_,h⟩
  · rw [real_inner_smul_left,inner_smul_right,e.inner_eq_zero (by decide : (0:Fin 3) ≠ 1),
      mul_zero,mul_zero]
  have sn : s ≠ 0 := fun eq => az (by rw [eq,zero_smul])
  have tn : t ≠ 0 := fun eq => bz (by rw [eq,zero_smul])
  intro u
  refine ⟨inner ℝ (e 0) u/s,inner ℝ (e 1) u/t,inner ℝ (e 2) u,?_⟩
  rw [smul_smul,smul_smul,div_mul_cancel₀ _ sn,div_mul_cancel₀ _ tn]
  simpa [Fin.sum_univ_succ,add_assoc] using (e.sum_repr' u).symm

end V13.Orbit.Extreme

#print axioms V13.Orbit.Extreme.planeFactor
#print axioms V13.Orbit.Extreme.noSingle
#print axioms V13.Orbit.Extreme.twoAxes
