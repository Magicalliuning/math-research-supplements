import BallAtoms
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Near
open Wave.Witness Wave.Edge Wave.Contact
noncomputable section

/-- The pairing with the Schmidt vector is complex bilinear in local factors. -/
def align (a : Shape) (x y : Col) : ℂ := ∑ i, (a i : ℂ) * x i * y i
def prod (H : Op) (x y : Col) : ℝ := (star (tensorCol x y) ⬝ᵥ H *ᵥ tensorCol x y).re
def Restricted (a : Shape) (H : Op) : Prop := ∀ x y : Col, align a x y=0 → 0 ≤ prod H x y
def remove (a : Shape) (i : I3) (x y : Col) : Col :=
  ((a i:ℂ)*x i) • y - align a x y • Pi.single i 1
def Tests (a : Shape) (H : Op) : Prop :=
  ∀ (i : I3) (x y : Col), 0 ≤ prod H x (remove a i x y)
theorem as_dot (a : Shape) (x y : Col) :
    star (diagv a) ⬝ᵥ tensorCol x y = align a x y := by
  simp [dotProduct,Fintype.sum_prod_type,diagv,apply_ite star,tensorCol,align,ite_mul,mul_assoc]

theorem align_flip (a : Shape) (x y : Col) : align a x y=align a y x := by
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem align_remove (a : Shape) (i : I3) (x y : Col) :
    align a x (remove a i x y)=0 := by
  rw [align,remove]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_sub,Finset.sum_sub_distrib,
    mul_ite,mul_one,mul_zero]
  simp [align,Finset.mul_sum,mul_left_comm,mul_comm]
theorem Restricted.tests {a : Shape} {H : Op} (h : Restricted a H) : Tests a H :=
  fun i x y => h x _ (align_remove a i x y)

theorem prod_scale (H : Op) (x y : Col) (c : ℂ) :
    prod H x (c • y)=‖c‖^2 * prod H x y := by
  have e : tensorCol x (c • y) = c • tensorCol x y := by
    ext p
    simp [tensorCol,mul_left_comm]
  rw [prod,prod,e,← trace_form,← trace_form,low_ket_scale,Matrix.mul_smul,trace_smul,
    smul_eq_mul,Complex.star_def,Complex.mul_conj,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.normSq_eq_norm_sq]

theorem Tests.active {a : Shape} {H : Op} (ht : Tests a H)
    {x y : Col} (he : align a x y=0) {i : I3} (hi : (a i:ℂ)*x i≠0) :
    0 ≤ prod H x y := by
  have h := ht i x y
  rw [remove,he,zero_smul,sub_zero,prod_scale] at h
  exact nonneg_of_mul_nonneg_right h (sq_pos_of_pos (norm_pos_iff.mpr hi))

theorem transverse {a : Shape} (ha : a 0 ≠ 0) (hb : a 1 ≠ 0) (y : Col) :
    ∃ (z : Col) (k : I3), align a z y=0 ∧ (a k:ℂ)*z k≠0 := by
  have h0 : (a 0:ℂ) ≠ 0 := by exact_mod_cast ha
  have h1 : (a 1:ℂ) ≠ 0 := by exact_mod_cast hb
  by_cases hy : y 0=0
  · refine ⟨![1,0,0],0,?_,?_⟩ <;> simp [align,Fin.sum_univ_three,hy,h0]
  · refine ⟨![-(a 1:ℂ)*y 1,(a 0:ℂ)*y 0,0],1,?_,?_⟩
    · simp [align,Fin.sum_univ_three]; ring
    · simp [h0,h1,hy]

theorem prod_cont {α : Type} [TopologicalSpace α] {H : α → Op} {x y : α → Col}
    (ha : Continuous H) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => prod (H t) (x t) (y t)) := by
  have v : Continuous (fun t => tensorCol (x t) (y t)) := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i.1).comp hx).mul ((continuous_apply i.2).comp hy)
  unfold prod dotProduct
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp v.star).mul ((continuous_apply i).comp (ha.matrix_mulVec v)))

theorem close_nn {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, t≠0 → 0≤f t) : 0 ≤ f 0 := by
  have hlim : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi (0:ℝ))) (nhds (f 0)) :=
    (hf.continuousAt.continuousWithinAt).tendsto
  exact ge_of_tendsto hlim
    (Filter.eventually_of_mem self_mem_nhdsWithin (fun t hi => h t (ne_of_gt hi)))

theorem Tests.restricted {a : Shape} {H : Op} (ht : Tests a H)
    (ha : a 0 ≠ 0) (hb : a 1 ≠ 0) : Restricted a H := by
  intro x y he
  obtain ⟨z,k,hz,hk⟩ := transverse ha hb y
  by_cases hx : (a k:ℂ)*x k≠0
  · exact ht.active he hx
  push Not at hx
  have h (t : ℝ) (t0 : t≠0) : 0 ≤ prod H (x+(t:ℂ) • z) y := by
    apply ht.active (i:=k)
    · have e : align a (x+(t:ℂ) • z) y = align a x y + (t:ℂ)*align a z y := by
        simp only [align,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e,he,hz,mul_zero,add_zero]
    · rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,hx,zero_add,mul_left_comm]
      exact mul_ne_zero (by exact_mod_cast t0) hk
  have hc : Continuous fun t : ℝ => prod H (x+(t:ℂ) • z) y :=
    prod_cont continuous_const (continuous_const.add (Complex.continuous_ofReal.smul continuous_const))
        continuous_const
  simpa using close_nn hc h

theorem closed_tests : IsClosed {p : Shape × Op | Tests p.1 p.2} := by
  simp only [Tests,Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun x => isClosed_iInter fun y => ?_
  apply isClosed_le continuous_const
  have hrs : Continuous (fun p : Shape × Op => remove p.1 i x y) := by
    unfold remove align
    fun_prop
  exact prod_cont continuous_snd continuous_const hrs

end
end Wave.Near
#print axioms Wave.Near.Tests.restricted
#print axioms Wave.Near.closed_tests

