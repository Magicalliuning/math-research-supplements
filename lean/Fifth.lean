import Segre
import Peak
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube


theorem fifth_nonneg {W U : Op} {e : Nine ≃ Idx} {s : Idx → ℝ} (hw : BP W)
    (h : Sorted W U e s) : 0 ≤ s (e 4) := by
  by_contra! hev
  let seq : Fin 4 → Vec := fun j => star (colV U (e ⟨j.val,by omega⟩))
  obtain ⟨x,y,hne,hs⟩ := Wave.Segre.segre seq
  let v := tensorCol x y
  let a : Idx → ℂ := Uᴴ *ᵥ v
  have hzero (i : Nine) (hi : i.val<4) : a (e i) = 0 := hs ⟨i.val,hi⟩
  have hneg (i : Nine) (hi : ¬ i.val < 4) : s (e i) < 0 :=
    (h.sorted (show (4:Nine) ≤ i from le_of_not_gt hi)).trans_lt hev
  have hg : 0 ≤ ∑ i, s (e i) * ‖a (e i)‖ ^ 2 := by
    have h0 := hw.2 x y
    rw [h.out,form_model] at h0
    rw [e.sum_comp (fun i => s i * ‖a i‖ ^ 2)]
    exact h0
  have hn (i : Nine) : s (e i) * ‖a (e i)‖ ^ 2 ≤ 0 := by
    by_cases hi : i.val<4
    · simp [hzero i hi]
    · exact mul_nonpos_of_nonpos_of_nonneg (hneg i hi).le (sq_nonneg _)
  have heq := le_antisymm (Finset.sum_nonpos (fun i _ => hn i)) hg
  have hall := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hn i)).mp heq
  have ha : a = 0 := by
    funext u
    obtain ⟨i,rfl⟩ := e.surjective u
    by_cases hi : i.val<4
    · exact hzero i hi
    have hh := (mul_eq_zero.mp (hall i (Finset.mem_univ _))).resolve_left (hneg i hi).ne
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
  have hh : U *ᵥ a = v := by rw [show a = Uᴴ *ᵥ v from rfl,Matrix.mulVec_mulVec,h.un.2,one_mulVec]
  rw [ha,Matrix.mulVec_zero] at hh
  exact hne hh.symm

end
end Wave.Witness

#print axioms Wave.Witness.fifth_nonneg
