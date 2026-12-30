import Sorted
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube

variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem model_product (U B : Matrix ι ι ℂ) (s : ι → ℝ) :
    (model U s * B).trace.re = ∑ i, s i * ((Uᴴ*B*U) i i).re := by
  rw [model,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm U,Matrix.mul_assoc]
  simp only [Matrix.trace,diag_apply,diagonal_mul,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem ortho_trace {U : Matrix ι ι ℂ} (hu : ortho U) (Q : Matrix ι ι ℂ) :
    (Uᴴ*Q*U).trace = Q.trace := by
  rw [trace_mul_cycle,hu.2,one_mul]

def topProj (U : Op) (e : Nine ≃ Idx) (k : ℕ) := model U (picked k ∘ e.symm)
theorem top_valid {U : Op} (hu : ortho U) (e : Nine ≃ Idx) {k : ℕ} (hk : k=4 ∨ k=5) :
    Proj k (topProj U e k) := by
  unfold topProj
  refine ⟨model_herm _ _,?_,?_⟩
  · rw [model_mul hu]
    congr 1
    funext i
    simp [picked]
  · rw [model_trace hu]
    simp only [Function.comp_apply]
    rw [e.symm.sum_comp,picked_card hk]
    norm_cast

theorem comm_peak {W U : Op} {e : Nine ≃ Idx} {s : Idx → ℝ}
    (h : Sorted W U e s) (k : ℕ) :
    W * topProj U e k = topProj U e k * W := by
  rw [h.out,topProj,model_mul h.un,model_mul h.un]
  congr 1
  ext i
  exact mul_comm _ _
theorem trace_peak {W U : Op} {e : Nine ≃ Idx} {s : Idx → ℝ}
    (h : Sorted W U e s) (k : ℕ) :
    (W * topProj U e k).trace.re = partialS k (s ∘ e) := by
  rw [h.out,topProj,model_mul h.un,model_trace h.un,Complex.ofReal_re,
     ← e.sum_comp (fun i => s i * (picked k ∘ e.symm) i)]
  simp only [partialS,Function.comp_apply,Equiv.symm_apply_apply]

theorem peak_max {W U Q : Op} {e : Nine ≃ Idx} {s : Idx → ℝ}
    (h : Sorted W U e s) {k : ℕ} (hk : k=4 ∨ k=5) (hq : Proj k Q) :
    (W * Q).trace.re ≤ (W * topProj U e k).trace.re := by
  rw [trace_peak h,h.out,model_product,← e.sum_comp (fun i => s i * ((Uᴴ*Q*U) i i).re)]
  let R := Uᴴ*Q*U
  have hp := compression_psd hq.1 hq.2.1
    (L:=U) (by rw [h.un.1,mul_one]) (by rw [h.un.1,mul_one])
  refine peak_bound hk (s ∘ e) (fun i => (R (e i) (e i)).re) h.sorted
    (fun i => diag_bounds hp.1 hp.2.1 _) ?_
  have he : R.trace.re = (k:ℝ) := by rw [show R.trace=Q.trace from ortho_trace h.un _,hq.2.2,Complex.natCast_re]
  rw [← he]
  simp only [Matrix.trace,diag_apply,Complex.re_sum]
  exact e.sum_comp (fun i => (R i i).re)

theorem sort_pair {W Q : Op} {k : ℕ} (hk : k=4 ∨ k=5) (hm : MaxPair k W Q) :
    ∃ U e s P, Sorted W U e s ∧ MaxPair k W P ∧ W*P=P*W ∧
       (W*P).trace.re = partialS k (s ∘ e) ∧ (W*Q).trace.re ≤ (W*P).trace.re := by
  obtain ⟨U,e,s,h⟩ := sorted_exists hm.1.1.1
  have hq := peak_max h hk hm.2.1
  exact ⟨U,e,s,topProj U e k,h,
    ⟨hm.1,top_valid h.un e hk, fun A B ha hb => (hm.2.2 A B ha hb).trans hq⟩,
    comm_peak h _,trace_peak h _,hq⟩

end
end Wave.Witness

#print axioms Wave.Witness.sort_pair
