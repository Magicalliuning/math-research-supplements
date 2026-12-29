import MinEig
import Fifth
import GlobalF
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube

open Wave.Mom

theorem tail_hi {w : Spec} (hw : Antitone w) (ht : p2 w ≤ 1)
    (i : Nine) (hi : 3 ≤ i.val) : w i ≤ 1/2 := by
  by_contra! h
  have h0 (j : Nine) (hj : j.val < 4) : 1/4 < w j^2 := by
    have e : j ≤ i := by change j.val ≤ i.val; omega
    have h' := h.trans_le (hw e)
    nlinarith only [h']
  have h1 : (∑ j, (1/4:ℝ)*picked 4 j) < ∑ j, w j ^ 2 := by
    apply Finset.sum_lt_sum
    · intro j _
      rw [picked]
      split
      next hj => rw [mul_one]; exact (h0 j hj).le
      next => rw [mul_zero]; exact sq_nonneg _
    · exact ⟨0,Finset.mem_univ _,by rw [picked,if_pos (by decide),mul_one]; exact h0 0 (by decide)⟩
  rw [← Finset.mul_sum,picked_card (Or.inl rfl)] at h1
  norm_num at h1
  exact not_lt_of_ge ht h1

def heads4 (w : Spec) : Fin 5 → ℝ := ![w 0,w 1,w 2,w 3,w 4]
def heads5 (w : Spec) : Fin 4 → ℝ := ![w 0,w 1,w 2,w 3]
def tails (w : Spec) : Fin 4 → ℝ := ![w 5,w 6,w 7,w 8]

structure Wprop (w : Spec) : Prop where
  tr : (∑ i,w i) = 1
  pure : p2 w ≤ 1
  sorted : Antitone w
  edge : ∀ i, -1/2 ≤ w i
  half : 0 ≤ w 4
theorem wprop {W U : Op} {e : Nine ≃ Idx} {s : Idx → ℝ} (hw : Normal W)
    (h : Sorted W U e s) : Wprop (s ∘ e) := by
  obtain ⟨ht,h2,_⟩ := sorted_totals h
  rw [hw.2,Complex.one_re] at ht
  exact ⟨ht.symm,h2.ge.trans (trace_normal hw),h.sorted,fun i => sorted_floor hw h _,
    fifth_nonneg hw.1 h⟩
theorem tails_bound {w : Spec} (h : Wprop w) (i : Fin 4) :
    tails w i ∈ Set.Icc (-1/2:ℝ) (1/2) := by
  fin_cases i
  · exact ⟨h.edge 5,tail_hi h.sorted h.pure 5 (by decide)⟩
  · exact ⟨h.edge 6,tail_hi h.sorted h.pure 6 (by decide)⟩
  · exact ⟨h.edge 7,tail_hi h.sorted h.pure 7 (by decide)⟩
  · exact ⟨h.edge 8,tail_hi h.sorted h.pure 8 (by decide)⟩

theorem parts4 {w : Spec} (h : Wprop w) (ht : 5*R4.m ≤ partialS 5 w) :
    Parts R4 (heads4 w) 0 (tails w) (p2 w) (p4 w) := by
  refine ⟨?_,tails_bound h,by norm_num,?_,?_,?_,h.pure⟩
  · simp only [partialS,Nine,Fin.sum_univ_succ] at ht
    norm_num [picked] at ht
    simpa [heads4,Fin.sum_univ_succ,add_assoc] using ht
  · have tr := h.tr
    simpa [heads4,tails,Nine,Fin.sum_univ_succ,add_assoc] using tr
  · simp [p2,heads4,tails,Fin.sum_univ_succ,add_assoc]
  · simp [p4,heads4,tails,Fin.sum_univ_succ,add_assoc]

theorem parts5 {w : Spec} (h : Wprop w) (ht : 4*R5.m ≤ partialS 4 w) :
    Parts R5 (heads5 w) (w 4) (tails w) (p2 w) (p4 w) := by
  refine ⟨?_,tails_bound h,⟨h.half,tail_hi h.sorted h.pure 4 (by decide)⟩,?_,?_,?_,h.pure⟩
  · simp only [partialS,Nine,Fin.sum_univ_succ] at ht
    norm_num [picked] at ht
    simpa [heads5,Fin.sum_univ_succ,add_assoc] using ht
  · have tr := h.tr
    simpa [heads5,tails,Nine,Fin.sum_univ_succ,add_assoc] using tr
  · simp [p2,heads5,tails,Fin.sum_univ_succ,add_assoc]
  · simp [p4,heads5,tails,Fin.sum_univ_succ,add_assoc]

end
end Wave.Witness

#print axioms Wave.Witness.parts4
#print axioms Wave.Witness.parts5
