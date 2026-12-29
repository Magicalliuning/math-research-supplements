import Request
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.Mom
noncomputable section

def R6 : Par 3 := ⟨1/2,-1/8,408249/1000000,1/2,1⟩
theorem moment3 : moment 3 (1/2) := by
  intro z h
  simp only [p2,p4,Fin.sum_univ_three] at h ⊢
  rw [show z 2 = -(z 0+z 1) by linarith only [h]]
  exact le_of_eq (by ring)

theorem good6 : Good R6 := by
  constructor <;> norm_num [base,R6]
  exact moment3

end
end Wave.Mom
namespace Wave.Witness.Three
open Wave.Cube Wave.Mom
noncomputable section

theorem picked_card {k : ℕ} (hk : k=3) : (∑ i, picked k i) = k := by
  subst k
  simp only [Nine,Fin.sum_univ_succ]
  norm_num [picked]

theorem peak_bound {k : ℕ} (hk : k=3) (w a : Spec) (hw : Antitone w)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (ht : ∑ i, a i = k) :
    (∑ i, w i*a i) ≤ partialS k w := by
  let j : Nine := ⟨k, by subst k; decide⟩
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


theorem top_valid {U : Op} (hu : ortho U) (e : Nine ≃ Idx) {k : ℕ} (hk : k=3) :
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

theorem peak_max {W U Q : Op} {e : Nine ≃ Idx} {s : Idx → ℝ}
    (h : Sorted W U e s) {k : ℕ} (hk : k=3) (hq : Proj k Q) :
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

theorem sort_pair {W Q : Op} {k : ℕ} (hk : k=3) (hm : MaxPair k W Q) :
    ∃ U e s P, Sorted W U e s ∧ MaxPair k W P ∧ W*P=P*W ∧
       (W*P).trace.re = partialS k (s ∘ e) ∧ (W*Q).trace.re ≤ (W*P).trace.re := by
  obtain ⟨U,e,s,h⟩ := sorted_exists hm.1.1.1
  have hq := peak_max h hk hm.2.1
  exact ⟨U,e,s,topProj U e k,h,
    ⟨hm.1,top_valid h.un e hk, fun A B ha hb => (hm.2.2 A B ha hb).trans hq⟩,
    comm_peak h _,trace_peak h _,hq⟩


end
end Wave.Witness.Three
#print axioms Wave.Mom.good6
#print axioms Wave.Witness.Three.sort_pair
