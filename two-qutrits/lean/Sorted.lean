import Chart
import Optimum
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube

abbrev Nine := Fin 9
abbrev Spec := Nine → ℝ
structure Sorted (W : Op) (U : Op) (e : Nine ≃ Idx) (s : Idx → ℝ) : Prop where
  un : ortho U
  out : W = model U s
  sorted : Antitone (s ∘ e)

theorem sorted_exists {W : Op} (hw : W.IsHermitian) :
    ∃ U e s, Sorted W U e s := by
  let α : Fin (Fintype.card Idx) ≃ Idx := Fintype.equivOfCardEq (Fintype.card_fin _)
  let β := finCongr (show 9 = Fintype.card Idx by simp [Idx,I3])
  refine ⟨_,β.trans α,_,(standard hw).1,(standard hw).2,?_⟩
  intro i j hij
  change hw.eigenvalues₀ (α.symm (α (β j))) ≤ hw.eigenvalues₀ (α.symm (α (β i)))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact hw.eigenvalues₀_antitone (show β i ≤ β j from hij)

theorem sorted_totals {W U : Op} {e : Nine ≃ Idx} {s : Idx → ℝ}
    (h : Sorted W U e s) :
    W.trace.re = ∑ i, s (e i) ∧ purity W = ∑ i, (s (e i))^2 ∧
    fourth W = ∑ i, (s (e i))^4 := by
  rw [h.out,model_trace h.un,Complex.ofReal_re]
  refine ⟨(e.sum_comp s).symm,?_,?_⟩
  · exact (model_energy h.un s).trans (e.sum_comp (fun i => s i^2)).symm
  · exact (model_fourth h.un s).trans (e.sum_comp (fun i => s i^4)).symm

def picked (k : ℕ) (i : Nine) : ℝ := if i.val < k then 1 else 0
def partialS (k : ℕ) (w : Spec) := ∑ i, w i * picked k i

theorem picked_card {k : ℕ} (hk : k=4 ∨ k=5) : (∑ i, picked k i) = k := by
  rcases hk with rfl|rfl <;> simp only [Nine,Fin.sum_univ_succ] <;> norm_num [picked]

theorem peak_bound {k : ℕ} (hk : k=4 ∨ k=5) (w a : Spec) (hw : Antitone w)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (ht : ∑ i, a i = k) :
    (∑ i, w i*a i) ≤ partialS k w := by
  let j : Nine := ⟨k, by rcases hk with rfl|rfl <;> decide⟩
  have h (i : Nine) : (w i-w j)*a i ≤ (w i-w j)*picked k i := by
    by_cases h : i.val<k
    · have e : i<j := h
      rw [picked,if_pos h]
      exact mul_le_mul_of_nonneg_left (ha i).2 (sub_nonneg.mpr (hw e.le))
    · have e : j ≤ i := le_of_not_gt (show ¬i<j from h)
      rw [picked,if_neg h]
      exact mul_le_mul_of_nonpos_left (ha i).1 (sub_nonpos.mpr (hw e))
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,ht,picked_card hk] at e
  exact (sub_le_sub_iff_right _).mp e

end
end Wave.Witness

#print axioms Wave.Witness.sorted_exists
#print axioms Wave.Witness.peak_bound
