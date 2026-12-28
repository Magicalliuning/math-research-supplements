import Interpolate

/-! Completeness by compactness on the real-coordinate annulus, followed by
interpolation at four independently varying grid arguments. -/
noncomputable section
open Set Matrix Filter Topology
open scoped ComplexConjugate Matrix.Norms.Elementwise
namespace Qutrit

def annulus : Set Point := {p | 1/2 ≤ ‖p‖ ∧ ‖p‖ ≤ 1}

theorem compact_annulus : IsCompact annulus := by
  apply (isCompact_closedBall (0 : Point) 1).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro p hp
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hp.2

theorem weight_positive {a : Point} (ha : a ∈ annulus) : 0 < weight (vec a) := by
  have hp : 0 < ‖a‖ := lt_of_lt_of_le (by norm_num) ha.1
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (vec_ne hp)
  exact Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨i,Finset.mem_univ _,pow_pos (norm_pos_iff.mpr hi) _⟩

abbrev Pair := Point × Point

def perturbed (F : TestFn) (p : Pair × Pair) : ℝ :=
  F (crossOp p.2.1 p.2.2 (p.2.1 + p.1.1) (p.2.2 + p.1.2))

theorem cont_perturbed (F : TestFn) : Continuous (perturbed F) := by
  apply F.continuous_of_finiteDimensional.comp
  change Continuous (fun p : Pair × Pair => fun i j : Ix =>
    productVec (vec p.2.1) (vec p.2.2) i *
      conj (productVec (vec (p.2.1 + p.1.1)) (vec (p.2.2 + p.1.2)) j))
  unfold productVec vec
  fun_prop

theorem mesh_complete {F : TestFn}
    (h : ∀ a ∈ annulus, ∀ b ∈ annulus, 0 < F (crossOp a b a b)) :
    ∃ n : ℕ, 2 ≤ n ∧ MeshPass F n := by
  have hpos : ({0} : Set Pair) ×ˢ (annulus ×ˢ annulus) ⊆ perturbed F ⁻¹' Ioi 0 := by
    rintro ⟨z,⟨a,b⟩⟩ ⟨(rfl : z = 0),ha,hb⟩
    simpa [perturbed] using h a ha b hb
  obtain ⟨u,v,hu,_,hu0,hv,huv⟩ :=
    generalized_tube_lemma isCompact_singleton (compact_annulus.prod compact_annulus)
      (isOpen_Ioi.preimage (cont_perturbed F)) hpos
  obtain ⟨δ,hδ,huδ⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (singleton_subset_iff.mp hu0))
  obtain ⟨m,hm⟩ := exists_nat_gt (2/δ)
  let n := m+2
  have hn : 0 < (n : ℝ) := by unfold n; positivity
  have hnδ : 2/(n : ℝ) < δ := by
    have hmn : 2/δ < (n : ℝ) := hm.trans_le (by unfold n; push_cast; linarith)
    exact (div_lt_iff₀ hn).mpr (by linarith [(div_lt_iff₀ hδ).mp hmn])
  refine ⟨n,by omega,?_⟩
  intro a ha b hb c _ d _ hac hbd
  have hmem : (c-a,d-b) ∈ u := by
    apply huδ
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    apply max_lt
    · rw [← dist_eq_norm,dist_comm]; exact hac.trans_lt hnδ
    · rw [← dist_eq_norm,dist_comm]; exact hbd.trans_lt hnδ
  have hbase : (a,b) ∈ annulus ×ˢ annulus := ⟨ha.2,hb.2⟩
  have hp : 0 < perturbed F ((c-a,d-b),(a,b)) :=
    huv (mk_mem_prod hmem (hv hbase))
  simpa [perturbed,add_sub_cancel] using hp.le

theorem strict_grid {V : Frame} (hv : Unitary V) {w : Spec} (hs : StrictBlock V w) :
    GridCert V w := by
  obtain ⟨r,hr,hb⟩ := hs
  refine ⟨r/2,by positivity,mesh_complete ?_⟩
  intro a ha b hba
  have h := (block_iff V _).mp hb (vec a) (vec b)
  change 0 ≤ shifted V w r (outer (productVec (vec a) (vec b))) at h
  rw [shift_eval hv, tr_product] at h
  rw [cross_same, shift_eval hv, tr_product]
  have hp := mul_pos hr (mul_pos (weight_positive ha) (weight_positive hba))
  linarith

theorem grid_iff {V : Frame} (hv : Unitary V) (w : Spec) : StrictBlock V w ↔ GridCert V w :=
  ⟨strict_grid hv,grid_strict⟩

/-- The redundant rigidity and face restrictions may be dropped for soundness.
The reduced core uses only the two spectral PSD conditions, endpoint positivity,
a normal certificate and a grid. No original separability condition occurs. -/
def GridContact (V : Frame) (w x : Spec) : Prop :=
  Unitary V ∧ Monotone w ∧ total w = 1 ∧ GridCert V w ∧
  x ∈ sectionOne ∧ x 7 < x 0 ∧ NormalCertificate x w

theorem grid_contact_iff : (¬ Problem) ↔ ∃ V w x, GridContact V w x := by
  constructor
  · intro h
    obtain ⟨V,w,x,hv,hw,h1,hb,hx,hr,_,hn⟩ := certified_iff.mp h
    exact ⟨V,w,x,hv,hw,h1,strict_grid hv hb,hx,hr.2.2.2.2.1,hn⟩
  · rintro ⟨V,w,x,hv,_,h1,hg,hx,hs,hn⟩ hp
    have hz := ((normal_certificate_iff hx.1 hs h1).mp hn).2
    exact strict_bad hx hv (grid_strict hg) hz (homogeneous.mp hp x hx.1 V hv)

#check grid_contact_iff
#print axioms mesh_complete
#print axioms grid_iff
#print axioms grid_contact_iff
end Qutrit
