import NearBad
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Near
open Wave.Witness Wave.Edge Wave.Contact
noncomputable section

theorem compact_H : IsCompact {H : Op | H.IsHermitian ∧ purity H=1} := by
  apply (isCompact_closedBall (0:Op) 1).of_isClosed_subset
  · have hp : Continuous purity := Complex.continuous_re.comp (ctrace.comp (continuous_id.mul continuous_id))
    exact closed_h.inter (isClosed_eq hp continuous_const)
  intro H h
  change H.IsHermitian ∧ purity H=1 at h
  have e := h.2
  rw [purity_eq h.1,norm_unroll] at e
  rw [Metric.mem_closedBall,dist_zero_right,Matrix.norm_le_iff (by norm_num : (0:ℝ)≤1)]
  intro i j
  have h1 := Finset.single_le_sum (f:=fun l => ‖H i l‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)
  have h2 := Finset.single_le_sum (f:=fun k => ∑ l, ‖H k l‖^2)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i)
  nlinarith only [h1,h2,e]

theorem compact_shape : IsCompact {a : Shape | ShapeOK a} := by
  apply (isCompact_Icc (a:=(0:Shape)) (b:=(1:Shape))).of_isClosed_subset
  · have he : {a : Shape | ShapeOK a} =
        {a | ∀ i, 0≤a i} ∩ ({a | ∀ i j : I3, i≤j → a j≤a i} ∩ {a | ∑ i, a i^2=1}) := by
      ext a
      exact ⟨fun h => ⟨h.pos,(fun _ _ e => h.order e),h.norm⟩,
        fun h => ⟨h.1,(fun {i j} => h.2.1 i j),h.2.2⟩⟩
    rw [he]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply j) (continuous_apply i)
    · exact isClosed_eq (by fun_prop) continuous_const
  intro a ha
  change ShapeOK a at ha
  refine ⟨ha.pos,?_⟩
  intro i
  have hr := Finset.single_le_sum (f:=fun j => a j^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  change a i ≤ 1
  nlinarith only [hr,ha.norm]

theorem cpt : Continuous (fun A : Op => rowPT A) := by
  apply continuous_matrix
  intro i j
  simp only [rowPT,of_apply]; fun_prop

theorem cdv : Continuous (fun a : Shape => diagv a) := by
  apply continuous_pi
  intro i
  unfold diagv
  split <;> fun_prop

/-- Existential quantification over a compact set preserves closedness. -/
theorem project_closed {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hk : IsCompact K) (P : X → Y → Prop)
    (h : IsClosed {p : X × Y | P p.1 p.2}) :
    IsClosed {x | ∃ y ∈ K, P x y} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let f : X × K → X × Y := fun p => (p.1,p.2.val)
  have h1 : Continuous f := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have e : {x | ∃ y ∈ K, P x y} = Prod.fst '' (f ⁻¹' {p : X × Y | P p.1 p.2}) := by
    ext x
    constructor
    · rintro ⟨y,hy,hp⟩
      exact ⟨(x,⟨y,hy⟩),hp,rfl⟩
    · rintro ⟨⟨x,⟨y,hy⟩⟩,hp,rfl⟩
      exact ⟨y,hy,hp⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (h.preimage h1)

abbrev Bundle := Op × Op × Shape × ℝ
def cond (X : Op) (p : Bundle) := BadAt X p.1 p.2.1 p.2.2.1 p.2.2.2

theorem closed_cond : IsClosed {p : Op × Bundle | cond p.1 p.2} := by
  let W (p : Op × Bundle) := p.2.1
  let H (p : Op × Bundle) := p.2.2.1
  let a (p : Op × Bundle) := p.2.2.2.1
  let L (p : Op × Bundle) := p.2.2.2.2
  have cW : Continuous W := by unfold W; fun_prop
  have cH : Continuous H := by unfold H; fun_prop
  have ca : Continuous a := by unfold a; fun_prop
  have cL : Continuous L := by unfold L; fun_prop
  have e : {p : Op × Bundle | cond p.1 p.2} =
      {p | rowPT (W p) *ᵥ diagv (a p)=(L p:ℂ) • diagv (a p)} ∩
      ({p | H p *ᵥ diagv (a p)=0} ∩
      ({p | Tests (a p) (H p)} ∩
      ({p | (W p*p.1).trace.re≤0} ∩ {p | (rowPT (H p)*p.1).trace.re≤0}))) := by
    ext p
    exact ⟨fun h => ⟨h.eigen,h.kill,h.tests,h.first,h.rest⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩⟩
  rw [e]
  refine IsClosed.inter (isClosed_eq ((cpt.comp cW).matrix_mulVec (cdv.comp ca)) ?_)
    (IsClosed.inter (isClosed_eq (cH.matrix_mulVec (cdv.comp ca)) continuous_const)
    (IsClosed.inter (closed_tests.preimage (ca.prodMk cH))
    (IsClosed.inter (isClosed_le ?_ continuous_const) (isClosed_le ?_ continuous_const))))
  · exact (Complex.continuous_ofReal.comp cL).smul (cdv.comp ca)
  · exact Complex.continuous_re.comp (ctrace.comp (cW.mul continuous_fst))
  · exact Complex.continuous_re.comp (ctrace.comp ((cpt.comp cH).mul continuous_fst))

theorem closed_scar : IsClosed {X | Scar X} := by
  let K := {W : Op | Normal W} ×ˢ ({H : Op | H.IsHermitian ∧ purity H=1} ×ˢ
    ({a : Shape | ShapeOK a} ×ˢ Set.Icc (1/9:ℝ) 1))
  have hc : IsCompact K := compact_normal.prod (compact_H.prod (compact_shape.prod isCompact_Icc))
  have e : {X | Scar X} = {X | ∃ p ∈ K, cond X p} := by
    ext X
    constructor
    · rintro ⟨W,H,a,L,hw,hh,ha,hl,hb⟩
      exact ⟨(W,H,a,L),⟨hw,hh,ha,hl⟩,hb⟩
    · rintro ⟨⟨W,H,a,L⟩,⟨hw,hh,ha,hl⟩,hb⟩
      exact ⟨W,H,a,L,hw,hh,ha,hl,hb⟩
  rw [e]
  exact project_closed hc cond closed_cond

end
end Wave.Near
#print axioms Wave.Near.compact_shape
#print axioms Wave.Near.closed_scar

