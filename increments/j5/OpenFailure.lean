import OpenPencil

/-! The same orthogonal columns represent the trial state and the
separating witness. Every boundary failure gives a strict interior one.
The product margin holds uniformly in an open parameter neighbourhood. -/
noncomputable section
open Matrix Filter Set Topology
open scoped Matrix.Norms.Elementwise ComplexConjugate
namespace Qutrit.Exact

abbrev Trial := Columns × Spec × Spec

def values (t : Trial) := t.2.1 * size (project t.1)
def readings (t : Trial) := t.2.2 * size (project t.1)
def test (t : Trial) := pairing (assemble (project t.1) t.2.2)

def BasePass (t : Trial) : Prop :=
  (∀ i, 0 < size (project t.1) i) ∧ StrictSpec (values t) ∧
    price (values t) (readings t) < 0

def Margin (t : Trial) : Prop :=
  ∀ a ∈ annulus, ∀ b ∈ annulus, 0 < test t (crossOp a b a b)

theorem size_cont : Continuous (fun t : Trial => size (project t.1)) := by
  have h : Continuous (fun t : Trial => project t.1) := (continuous_chain 9).comp continuous_fst
  unfold size overlap dotProduct
  fun_prop

theorem base_open : IsOpen {t : Trial | BasePass t} := by
  have hx : Continuous values := (continuous_fst.comp continuous_snd).mul size_cont
  have hw : Continuous readings := (continuous_snd.comp continuous_snd).mul size_cont
  have hp : Continuous (fun t => price (values t) (readings t)) := by unfold price; fun_prop
  simp only [BasePass,ofPred_and,ofPred_forall]
  exact (isOpen_iInter_of_finite fun i : Fin 9 =>
    isOpen_lt continuous_const ((continuous_apply i).comp size_cont)).inter
      ((strict_open.preimage hx).inter (isOpen_lt hp continuous_const))

theorem eval_cont : Continuous (fun p : Trial × Pair =>
    test p.1 (crossOp p.2.1 p.2.2 p.2.1 p.2.2)) := by
  have h : Continuous (fun p : Trial × Pair => project p.1.1) :=
    (continuous_chain 9).comp (continuous_fst.comp continuous_fst)
  have he (t : Trial) (a b : Point) :
      test t (crossOp a b a b) = ∑ i, t.2.2 i * Complex.normSq
        (overlap (project t.1 i) (productVec (vec a) (vec b))) := by
    change tr (_ * _) = _
    rw [cross_same,assemble,Matrix.sum_mul,map_sum]
    simp only [Matrix.smul_mul,map_smul,smul_eq_mul,trace_pair]
  simp only [he,overlap,dotProduct,productVec,vec]
  fun_prop

theorem open_products {T : Type} [TopologicalSpace T] {f : T × Pair → ℝ}
    (hf : Continuous f) : IsOpen {t | ∀ a ∈ annulus, ∀ b ∈ annulus, 0 < f (t,a,b)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  have hs : ({t} : Set T) ×ˢ (annulus ×ˢ annulus) ⊆ f ⁻¹' Ioi 0 := by
    rintro ⟨u,a,b⟩ ⟨(rfl : u = t),ha,hb⟩
    exact ht a ha b hb
  obtain ⟨u,v,hu,_,htu,hv,huv⟩ := generalized_tube_lemma isCompact_singleton
    (compact_annulus.prod compact_annulus) (isOpen_Ioi.preimage hf) hs
  refine mem_of_superset (hu.mem_nhds (singleton_subset_iff.mp htu)) ?_
  intro s hs a ha b hb
  exact huv (mk_mem_prod hs (hv (show (a,b) ∈ annulus ×ˢ annulus from ⟨ha,hb⟩)))

theorem margin_open : IsOpen {t : Trial | Margin t} := open_products eval_cont

theorem strict_shift {x w : Spec} (hx : Feasible x) (hn : price x w < 0) :
    ∃ y : Spec, StrictSpec y ∧ price y w < 0 := by
  have he : Continuous (fun r : ℝ => price (x + r • inward) w) := by
    unfold price
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have hh : ∀ᶠ r in 𝓝[>] (0 : ℝ), price (x + r • inward) w < 0 :=
    (he.continuousWithinAt).eventually (gt_mem_nhds (by simpa using hn))
  have hh0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hr'⟩ := (hh0.and hh).exists
  exact ⟨_,open_up hx hr,hr'⟩

theorem strict_failure (h : ¬ Problem) :
    ∃ t : Trial, BasePass t ∧ Margin t := by
  obtain ⟨V,w,x,hv,_,h1,hg,hx,hs,hn⟩ := grid_contact_iff.mp h
  have hz := ((normal_certificate_iff hx.1 hs h1).mp hn).2
  obtain ⟨r,hr,hb⟩ := grid_strict hg
  let u : Spec := fun i => w i - r/2
  have hneg : price x u < 0 := by
    have he : price x u = price x w - total x * (r/2) := by
      simp only [price,total,u,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
    rw [he,hz]
    exact sub_neg.mpr (mul_pos (section_pos hx) (by positivity))
  obtain ⟨y,hy,hn'⟩ := strict_shift hx.1 hneg
  refine ⟨(V.col,y,u),?_,?_⟩
  · simpa only [BasePass,values,readings,project_fixed hv,size_fixed hv,Pi.one_apply,
      mul_one] using (show (∀ _i : Fin 9, (0 : ℝ) < 1) ∧ StrictSpec y ∧ price y u < 0 from
        ⟨fun _ => zero_lt_one,hy,hn'⟩)
  · intro a ha b hb'
    have hf := (block_iff _ _).mp hb (vec a) (vec b)
    change 0 ≤ shifted V w r (outer (productVec (vec a) (vec b))) at hf
    change 0 < pairing (assemble (project V.col) u) _
    rw [project_fixed hv,show assemble V.col u = orbit V u from (expansion _ _).symm,cross_same]
    change 0 < shifted V w (r/2) _
    rw [shift_eval hv,tr_product] at hf ⊢
    linarith only [hf,mul_pos hr (mul_pos (weight_positive ha) (weight_positive hb'))]

#print axioms base_open
#print axioms margin_open
#print axioms strict_failure
end Qutrit.Exact
