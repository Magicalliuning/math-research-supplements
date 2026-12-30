import duality.Cone

/-! Separation and the nonzero coefficient of the budget. -/
noncomputable section
namespace Clone2.Duality
open Set
variable {X : Type*} {d : ℕ} {F : X → Vec d} {g : X → ℝ}
  {S : Set (Datum X)}

theorem separator (hf : coordinates F) (hg : ∀ x, 0 ≤ g x)
    (hs : rich S) (hq : quadrature F g S) :
    ∃ f : (Vec d × ℝ) →ₗ[ℝ] ℝ, f ≠ 0 ∧ (∀ z ∈ cone F g, f z ≤ 0) ∧
      ∀ z ∈ S, 0 ≤ f (lin F z.1, z.2) := by
  obtain ⟨f,u,hn,hl,hr⟩ := geometric_hahn_banach_of_nonempty_interior
    convex_cone (hs.2.1.linear_image (project F)) (disjoint_interior hq)
    (cone_interior hf hg) (hs.1.image (project F))
  have hu : 0 ≤ u := by
    have hz : (0 : Vec d × ℝ) ∈ cone F g :=
      ⟨0,fun _ => le_rfl, map_zero _, by simp⟩
    simpa using hl _ hz
  refine ⟨f.toLinearMap,?_,?_,fun z hz => hu.trans (hr _ ⟨z,hz,rfl⟩)⟩
  · intro h
    apply hn
    apply ContinuousLinearMap.ext; intro z
    exact DFunLike.congr_fun h z
  · intro z hz
    change f z ≤ 0
    by_contra! hp
    have hh := hl _ (scale_cone hz (show 0 ≤ (u+1)/f z by positivity))
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hp.ne'] at hh
    linarith

theorem budget_pos (hf : coordinates F) (hg : ∀ x, 0 ≤ g x)
    (hs : rich S) {f : (Vec d × ℝ) →ₗ[ℝ] ℝ} (hn : f ≠ 0)
    (hl : ∀ z ∈ cone F g, f z ≤ 0)
    (hr : ∀ z ∈ S, 0 ≤ f (lin F z.1,z.2)) :
    0 < f (0,1) := by
  have split (v : Vec d) (b : ℝ) : f (v,b) = f (v,0) + b*f (0,1) := by
    rw [show (v,b) = (v,0) + b • (0,1) by simp,map_add,map_smul,smul_eq_mul]
  have h := hl _ (orthant hf hg (v:=0) (fun _ => le_rfl) (show (-1:ℝ) ≤ 0 by norm_num))
  rw [show ((0:Vec d),(-1:ℝ)) = -(0,1) by simp,map_neg] at h
  by_contra! h'
  have hh : f (0,1) = 0 := by linarith
  have hf' (v : Vec d) (b : ℝ) : f (v,b) = f (v,0) := by simp [split v b,hh]
  let p := f.comp (LinearMap.inl ℝ (Vec d) ℝ)
  have hp (x : X) : p (F x) ≤ 0 := by
    have h₁ := hl _ (atom_mem x)
    rw [hf'] at h₁
    exact h₁
  have hx (x : X) : p (F x) = 0 := by
    obtain ⟨z,hz,hx⟩ := hs.2.2.2 x
    have h₁ := hr z hz
    rw [hf'] at h₁
    change 0 ≤ p (lin F z.1) at h₁
    simp only [lin,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
      smul_eq_mul] at h₁
    have h₂ (y : X) (_ : y ∈ z.1.support) : z.1 y * p (F y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hs.2.2.1 z hz y) (hp y)
    have h₃ := (Finset.sum_eq_zero_iff_of_nonpos h₂).mp
      (le_antisymm (Finset.sum_nonpos h₂) h₁) x (Finsupp.mem_support_iff.mpr hx.ne')
    exact (mul_eq_zero.mp h₃).resolve_left hx.ne'
  have hz (v : Vec d) : p v = 0 := by
    rw [← Finset.univ_sum_single v,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨x,he⟩ := hf i
    rw [show Pi.single i (v i) = (v i) • F x by
      rw [he]; ext j; simp [Pi.single_apply], map_smul,hx,smul_zero]
  apply hn
  apply LinearMap.ext
  rintro ⟨v,b⟩
  rw [hf']
  exact hz v

theorem universal (hf : coordinates F) (hg : ∀ x, 0 ≤ g x)
    (hs : rich S) (hq : quadrature F g S) : globalTest F g S := by
  obtain ⟨f,hn,hl,hr⟩ := separator hf hg hs hq
  have hc := budget_pos hf hg hs hn hl hr
  let p := f.comp (LinearMap.inl ℝ (Vec d) ℝ)
  have h (v : Vec d) (b : ℝ) : f (v,b) = p v + b*f (0,1) := by
    rw [show (v,b) = (v,0) + b • (0,1) by simp,map_add,map_smul,smul_eq_mul]
    rfl
  refine ⟨(f (0,1))⁻¹ • (-p),?_,?_⟩
  · intro x
    have h₁ := hl _ (atom_mem x)
    rw [h] at h₁
    simp only [LinearMap.smul_apply,LinearMap.neg_apply,smul_eq_mul,←div_eq_inv_mul]
    exact (le_div_iff₀ hc).mpr (by linarith)
  · intro z hz
    have h₁ := hr _ hz
    rw [h] at h₁
    simp only [LinearMap.smul_apply,LinearMap.neg_apply,smul_eq_mul,←div_eq_inv_mul]
    exact (div_le_iff₀ hc).mpr (by linarith)

theorem all_degrees (hf : coordinates F) (hg : ∀ x, 0 ≤ g x)
    (hs : rich S) :
    (localTest F g S ↔ globalTest F g S) ∧ (globalTest F g S ↔ quadrature F g S) := by
  have h (ha : globalTest F g S) : localTest F g S := by
    obtain ⟨p,hp,hb⟩ := ha
    exact fun z hz => ⟨p,fun x _ => hp x,hb z hz⟩
  exact ⟨⟨fun ht => universal hf hg hs (adaptive_quadrature hs ht),h⟩,
    ⟨fun ht => adaptive_quadrature hs (h ht),universal hf hg hs⟩⟩

end Clone2.Duality
