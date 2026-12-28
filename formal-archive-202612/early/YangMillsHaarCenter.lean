import YangMillsTemporalMark

namespace YangMillsHaarCenter
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonSlab YangMillsWilsonTransfer YangMillsTemporalMark YangMillsKineticHaar YangMillsResponse
open Matrix MeasureTheory
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] {g : GaugeGroup} {l : ℕ+}

/-- Subtract the actual Haar mass from the Wilson Gram matrix by comparing
two common right translates of the whole indexed family. -/
theorem centered (C : WilsonFamily g) (V : I → g.image) {β : ℝ} (hb : 0 ≤ β)
    (e : SpatialEdge l) :
    (Matrix.of fun i j => incrementWeight β (V j*(V i)⁻¹)-linkMass C β).PosSemidef := by
  classical
  let : CompactSpace g.image := YangMillsCut.compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  let : C.haar.IsMulRightInvariant := YangMillsCycle.right_invariant C
  let w := incrementWeight (g := g) β
  have cont : Continuous w := by
    have tr : Continuous (fun x : g.image => x.val.val.trace.re) := by
      apply Complex.continuous_re.comp
      exact continuous_finsetSum _ (fun i _ =>
        (continuous_subtype_val.comp continuous_subtype_val).matrix_elem i i)
    exact Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub ((tr.comp continuous_inv).div_const _)))
  let K (u v : g.image) := w (v*u⁻¹)
  have gram (u v : g.image) : K u v=K v u := by
    let a : Bool → g.image := fun t => if t then u else v
    have h := (one_gram β hb a e).1.apply true false
    simpa [a,K,w,eq_comm] using h
  have hm (u v : g.image) : (∫ t, K u (v*t) ∂C.haar)=linkMass C β := by
    change (∫ t, w ((v*t)*u⁻¹) ∂C.haar)=_
    rw [integral_mul_left_eq_self (μ := C.haar) (fun t => w (t*u⁻¹)) v,
      integral_mul_right_eq_self]
    rfl
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    change K (V j) (V i)-_=K (V i) (V j)-_
    rw [gram (V j) (V i)]
  · intro x
    let q := ∑ i, ∑ j, x i*(K (V i) (V j)*x j)
    let h (i j : I) (t : g.image) := x i*(K (V i) (V j*t)*x j)
    have step (t : g.image) : (∑ i, ∑ j, h i j t) ≤ q := by
      let a : I ⊕ I → g.image := Sum.elim V (fun i => V i*t)
      let v : I ⊕ I → ℝ := Sum.elim x (fun i => -x i)
      have p := (one_gram β hb a e).dotProduct_mulVec_nonneg v
      simp only [dotProduct,mulVec,star_trivial,Fintype.sum_sum_type,Matrix.of_apply,
        a,v,Sum.elim_inl,Sum.elim_inr] at p
      have swap : (∑ i, ∑ j, x i * (K (V i*t) (V j)*x j)) =
          ∑ i, ∑ j, h i j t := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        dsimp [h]
        rw [gram (V j*t) (V i)]
        ring
      have kk (i j : I) : K (V i*t) (V j*t)=K (V i) (V j) := by
        simp [K,mul_assoc]
      change 0 ≤ (∑ i, x i*((∑ j, K (V i) (V j)*x j)+(∑ j, K (V i) (V j*t)* -x j)))+
        ∑ i, -x i*((∑ j, K (V i*t) (V j)*x j)+(∑ j, K (V i*t) (V j*t)* -x j)) at p
      simp only [kk,mul_neg,Finset.sum_neg_distrib,mul_add,Finset.mul_sum,neg_mul,neg_neg,
        Finset.sum_add_distrib,Finset.sum_neg_distrib] at p
      dsimp only [h] at swap ⊢
      dsimp only [q]
      linarith
    have hi (i j : I) : Integrable (h i j) C.haar := by
      apply compact_int
      exact continuous_const.mul ((cont.comp ((continuous_const.mul continuous_id).mul
        continuous_const)).mul continuous_const)
    have int := integral_mono (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j)
      (integrable_const (μ := C.haar) q) step
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))] at int
    simp_rw [integral_finsetSum _ (fun j _ => hi _ j)] at int
    simp only [h,integral_const_mul,integral_mul_const,hm,integral_const,probReal_univ,one_smul] at int
    change 0 ≤ ∑ i, x i*(∑ j, (K (V i) (V j)-linkMass C β)*x j)
    simpa only [q,Finset.mul_sum,sub_mul,mul_sub,Finset.sum_sub_distrib,sub_nonneg] using
      (sub_nonneg.mpr int)

theorem actual_floor (C : WilsonFamily g) (V : I → YangMillsWilsonSlab.Slice g l)
    (e : SpatialEdge l) {β : ℝ} (hb : 0 ≤ β) :
    (Matrix.of fun i j =>
      (incrementWeight β (V j e*(V i e)⁻¹)-linkMass C (β/2)*incrementWeight (β/2) (V j e*(V i e)⁻¹))*
      ∏ f ∈ Finset.univ.erase e, incrementWeight β (V j f*(V i f)⁻¹)).PosSemidef :=
  slice_floor β hb V e _ (centered C (fun i => V i e) (by positivity) e)
end
end YangMillsHaarCenter
