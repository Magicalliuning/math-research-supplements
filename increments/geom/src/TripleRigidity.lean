import CoreFrame

/-! Planar rigidity with a common centre of homothety. Unlike the
unconstrained mixability question this has a triangle obstruction. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
namespace Wang.Radial

variable {K : Set (Vec 2)} {b : Vec 2}

lemma forced_triangle (h : Orthant K) (hm : RadialTriple K b)
    (he : ∀ i, b - Pi.single i 1 ∈ K) : K = base 2 ∧ b = 1 := by
  have hk : K = base 2 := by
    by_contra hne
    let w := b - (1:Vec 2)
    have hw (i : Fin 2) : Pi.single i 1 + w ∈ K := by
      have hsum : (Pi.single 0 1 : Vec 2) + Pi.single 1 1 = 1 := by
        funext j
        rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp
      unfold w
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · rw [← hsum,show Pi.single 0 1 + (b - (Pi.single 0 1 + Pi.single 1 1)) =
          b - Pi.single 1 1 by abel]
        exact he 1
      · rw [← hsum,show Pi.single 1 1 + (b - (Pi.single 0 1 + Pi.single 1 1)) =
          b - Pi.single 0 1 by abel]
        exact he 0
    have ht := strict_offset (by decide) h hne w hw
    have hi : (∫ x, total 2 x ∂uniform volume K) =
        total 2 (∫ x, x ∂uniform volume K) :=
      (total 2).toContinuousLinearMap.integral_comp_comm (body_int h.body)
    have hb := congrArg (total 2) (hm.mean_eq h.body)
    rw [map_smul,smul_eq_mul] at hb
    rw [hi,show total 2 w = total 2 b - 2 by
      rw [show w = b - 1 from rfl,map_sub]; simp [total_apply,Fin.sum_univ_two]] at ht
    norm_num at ht
    linarith
  have h₀ := he 0
  have h₁ := he 1
  rw [hk] at h₀ h₁
  have h0 := h₀.1 0
  have h1 := h₁.1 1
  have h2 := h₀.2
  simp [Fin.sum_univ_two] at h0 h1 h2
  refine ⟨hk,?_⟩
  funext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp only [Pi.one_apply] <;> linarith

/-- In the plane, a constant-sum triple meeting the radial budget
forces either symmetry about the origin or a triangle with vertex zero. -/
theorem RadialTriple.alternatives (h : RadialTriple K b) (hk : Body K)
    (h0 : (0:Vec 2) ∈ K) :
    (b = 0 ∧ ∀ x ∈ K, -x ∈ K) ∨
      ∃ e : Vec 2 ≃L[ℝ] Vec 2, e '' K = base 2 ∧ e b = 1 := by
  by_cases hb : b ∈ K
  · exact Or.inl (h.central hk h0 hb)
  obtain ⟨e,he,hb'⟩ := h.frame hk h0 hb
  exact Or.inr ⟨e,forced_triangle he (h.image hk e) hb'⟩

lemma fits_base {x : Fin 3 → Vec 2} (hx : ∀ i, x i ∈ base 2)
    (hs : ∑ i, x i = 1) : Fits (base 2) x := by
  refine ⟨fun i => total 2 (x i),fun i => ?_,?_⟩
  · have h0 : 0 ≤ total 2 (x i) := by
      rw [total_apply]
      exact Finset.sum_nonneg fun j _ => (hx i).1 j
    refine ⟨⟨h0,by change total 2 (x i) ≤ 1; rw [total_apply]; exact (hx i).2⟩,?_⟩
    rcases h0.eq_or_lt with h|h
    · refine ⟨0,base_zero _,?_⟩
      rw [smul_zero]
      rw [total_apply] at h
      funext j
      exact (le_trans (Finset.single_le_sum (f := x i) (fun l _ => (hx i).1 l)
        (Finset.mem_univ j)) h.ge).antisymm ((hx i).1 j)
    refine ⟨(total 2 (x i))⁻¹ • x i,⟨smul_nonneg (inv_nonneg.mpr h.le) (hx i).1,?_⟩,
      (smul_inv_smul₀ h.ne' _).symm⟩
    rw [← total_apply,map_smul,smul_eq_mul,inv_mul_cancel₀ h.ne']
  · rw [← map_sum,hs,total_apply,Fin.sum_univ_two]
    norm_num

theorem base_triple : RadialTriple (base 2) 1 := by
  let w : Vec 3 := fun _ => 1
  have hj := frame_joint (m := 3) (by decide) w (T := 1) one_pos
    (fun _ => ⟨zero_le_one,le_rfl⟩) (by norm_num [w])
  let j : Fin 3 := 0
  have he : (simple 3).map (omitCoord j) = uniform volume (base 2) := by
    rw [(simple_law (by decide : 2 ≤ 3)).ext (base_law j),
      Measure.map_map (omit_cont j).measurable (attach_cont j).measurable,
      show omitCoord j ∘ attach j = id from funext fun x => omit_line j x _,
      Measure.map_id]
  let C := {x : Fin 3 → Vec 2 | ∑ i, x i = 1}
  have hc : IsClosed C := isClosed_eq
    (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have hm : Joint C (fun _ : Fin 3 => uniform volume (base 2)) := by
    rw [← he]
    apply hj.push (fun _ => omitCoord j) (fun _ => (omit_cont j).measurable)
      hc.measurableSet
    intro x hx
    change ∑ i, w i • x i = fun _ => 1 at hx
    simp only [w,one_smul] at hx
    change ∑ i, omitCoord j (x i) = 1
    funext l
    simpa only [omitCoord,Finset.sum_apply,Pi.one_apply] using congrFun hx (j.succAbove l)
  obtain ⟨π,hπ,hs,hπ'⟩ := hm
  have hmem (i : Fin 3) : ∀ᵐ x ∂π, x i ∈ base 2 := by
    apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
    rw [hπ']
    exact uniform_inside (base_compact _)
  exact ⟨π,hπ,hπ',(hs.and (ae_all_iff.mpr hmem)).mono fun _ hx =>
    ⟨hx.1,fits_base hx.2 hx.1⟩⟩

/-- Away from symmetry about the chosen anchor, the radial constraint
has an exact classification, including the value of the constant sum. -/
theorem radial_triple_iff (hk : Body K) (h0 : (0:Vec 2) ∈ K)
    (hn : ¬ ∀ x ∈ K, -x ∈ K) :
    RadialTriple K b ↔ ∃ e : Vec 2 ≃L[ℝ] Vec 2, e '' K = base 2 ∧ e b = 1 := by
  constructor
  · intro h
    exact (h.alternatives hk h0).resolve_left fun hh => hn hh.2
  · rintro ⟨e,he,hb⟩
    have hm : RadialTriple (e '' K) (e b) := by rw [he,hb]; exact base_triple
    have ht := hm.image (hk.image e) e.symm
    simpa only [image_image,e.symm_apply_apply,image_id'] using ht

end Wang.Radial
