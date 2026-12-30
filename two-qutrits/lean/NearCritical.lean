import NearZone
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Near
open Wave.Witness Wave.Edge Wave.Contact
noncomputable section

theorem compact_local : IsCompact {U : Mat | ortho U} := by
  have cc : Continuous fun U : Mat => Uᴴ := by
    apply continuous_matrix
    intro i j
    simp only [conjTranspose_apply]; fun_prop
  apply (isCompact_closedBall (0:Mat) 2).of_isClosed_subset
  · exact (isClosed_eq (cc.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul cc) continuous_const)
  intro U hu
  change ortho U at hu
  have e : (norm2 U).re=3 := by rw [norm2,hu.2,trace_one,Fintype.card_fin]; norm_num
  rw [norm_unroll] at e
  rw [Metric.mem_closedBall,dist_zero_right,Matrix.norm_le_iff (by norm_num : (0:ℝ)≤2)]
  intro i j
  have h1 := Finset.single_le_sum (f:=fun l => ‖U i l‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)
  have h2 := Finset.single_le_sum (f:=fun k => ∑ l, ‖U k l‖^2)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i)
  nlinarith only [h1,h2,e]

def LocalBad (A : Op) := ∃ U V : Mat, ortho U ∧ ortho V ∧
    Scar ((carrier U V)ᴴ*A*carrier U V)
theorem closed_local : IsClosed {X | LocalBad X} := by
  let C (p : Op × Mat × Mat) := carrier p.2.1 p.2.2
  have hh : Continuous C := by
    apply continuous_matrix
    intro i j
    change Continuous fun p : Op × Mat × Mat => star (p.2.1 i.1 j.1) * p.2.2 i.2 j.2
    fun_prop
  have hp : Continuous fun p => (C p)ᴴ := by
    apply continuous_matrix
    intro i j
    simp only [conjTranspose_apply]
    fun_prop
  have hx := closed_scar.preimage ((hp.mul continuous_fst).mul hh)
  let K := {U : Mat | ortho U} ×ˢ {V : Mat | ortho V}
  let Q : Op → Mat × Mat → Prop := fun X z => Scar ((C (X,z))ᴴ*X*C (X,z))
  have e : {X | LocalBad X}={X | ∃ z ∈ K, Q X z} := by
    ext X
    constructor
    · rintro ⟨U,V,hU,hV,h⟩; exact ⟨(U,V),⟨hU,hV⟩,h⟩
    · rintro ⟨⟨U,V⟩,⟨hU,hV⟩,h⟩; exact ⟨U,V,hU,hV,h⟩
  rw [e]
  exact project_closed (compact_local.prod compact_local) Q hx

theorem pull_singular {p : ℕ} {r : ℝ} {P : Op} (hs : SingularAt P r)
    {U V : Mat} (hu : ortho U) (hv : ortho V) (hp : IsProjection p P) :
    IsProjection p ((carrier U V)ᴴ*P*carrier U V) ∧
    SingularAt ((carrier U V)ᴴ*P*carrier U V) r := by
  obtain ⟨v,hv0,he⟩ := hs
  have hc := carrier_ortho hu hv
  have hL := kron_ortho hu hv
  have hproj := conjugate_projection hp (U:=(carrier U V)ᴴ)
    (by rw [conjTranspose_conjTranspose,hc.2])
  rw [conjTranspose_conjTranspose] at hproj
  refine ⟨hproj,(U ⊗ₖ V)ᴴ *ᵥ v,?_,?_⟩
  · rw [Matrix.star_mulVec,← dotProduct_mulVec,Matrix.mulVec_mulVec,
      conjTranspose_conjTranspose,hL.2,one_mulVec,hv0]
  · have hrev : (U ⊗ₖ V) *ᵥ ((U ⊗ₖ V)ᴴ *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec,hL.2,one_mulVec]
    rw [← move_ray r P hc,pt_pull,← Matrix.mulVec_mulVec,hrev,
      ← Matrix.mulVec_mulVec,he,Matrix.mulVec_zero]

/-- A genuinely two-sided neighbourhood at each PPT-critical point.
    This proof is independent of a global SOS certificate. -/
theorem near_kernel {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op} (hp : IsProjection p P)
    (hs : SingularAt P r) :
    ∃ δ : ℝ, 0<δ ∧ ∀ X : Op, Density X → purity (X-rayState p r P)<δ^2 →
      (PPT X ↔ Sep X) := by
  have h0 : rayState p r P ∈ {X | LocalBad X}ᶜ := by
    rintro ⟨U,V,hU,hV,hx⟩
    obtain ⟨hp',hs'⟩ := pull_singular hs hU hV hp
    have hl := carrier_ortho hU hV
    have hu : (carrier U V)ᴴᴴ*(carrier U V)ᴴ=1 := by rw [conjTranspose_conjTranspose,hl.2]
    have he := conjugate_ray (P:=P) (p:=p) (t:=r) (U:=(carrier U V)ᴴ) hu
    rw [conjTranspose_conjTranspose] at he
    rw [he] at hx
    exact outside_kernel h hp' hs' hx
  obtain ⟨δ,hd,hb⟩ := Metric.isOpen_iff.mp closed_local.isOpen_compl _ h0
  refine ⟨δ,hd,?_⟩
  intro X hx hn
  refine ⟨fun h1 => ?_,sep_ppt⟩
  by_contra h2
  have hh := hx.1.isHermitian.sub (ray_density hp (at_positive h).le).1.isHermitian
  have hm : X ∈ Metric.ball (rayState p r P) δ := by
    rw [Metric.mem_ball,dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hd.le).mp ((norm_energy hh).trans_lt hn)
  exact hb hm (exists_local h1 (by rw [hx.2,Complex.one_re]; norm_num) h2)

end
end Wave.Near
#print axioms Wave.Near.compact_local
#print axioms Wave.Near.closed_local
#print axioms Wave.Near.near_kernel

