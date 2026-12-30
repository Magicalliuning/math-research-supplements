import PolygonPerimeter

/-! Approximation of a continuous support function by a finite maximum.
The positive lower bound for its width gives one compact set containing
every approximating body. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
namespace Wang.Perimeter

structure Support (P : Plane → ℝ) : Prop where
  cont : Continuous P
  hom : ∀ {r : ℝ}, 0 ≤ r → ∀ x, P (r • x) = r * P x
  atPoint : ∀ x, ∃ a : Form, (∀ y, a y ≤ P y) ∧ P x = a x
  positive : ∀ x, x ≠ 0 → 0 < P x + P (-x)

def unit (P : Plane → ℝ) := {x | P x + P (-x) ≤ 2}

variable {P : Plane → ℝ}

lemma Support.zero (h : Support P) : P 0 = 0 := by
  simpa only [zero_smul,zero_mul] using h.hom le_rfl (0:Plane)

lemma Support.convex (h : Support P) : Convex ℝ (unit P) := by
  intro x hx y hy a b ha hb hab
  change P x + P (-x) ≤ 2 at hx
  change P y + P (-y) ≤ 2 at hy
  change P _ + P _ ≤ 2
  obtain ⟨f,hf,he⟩ := h.atPoint (a • x + b • y)
  obtain ⟨g,hg,he'⟩ := h.atPoint (-(a • x + b • y))
  rw [he,he',neg_add,← smul_neg,← smul_neg,map_add,map_add,map_smul,map_smul,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left ((add_le_add (hf x) (hg (-x))).trans hx) ha,
    mul_le_mul_of_nonneg_left ((add_le_add (hf y) (hg (-y))).trans hy) hb]

lemma Support.open_zero (h : Support P) : (0:Plane) ∈ interior (unit P) := by
  have ho := isOpen_lt (h.cont.add (h.cont.comp continuous_neg)) (continuous_const (y := 2))
  have hn : P 0 + P (-0) < 2 := by rw [neg_zero,h.zero]; norm_num
  exact interior_maximal (show {x | P x + P (-x) < 2} ⊆ unit P from
    fun x hx => (show P x + P (-x) < 2 from hx).le) ho hn

lemma sphere_plane : (sphere (0:Plane) 1).Nonempty :=
  ⟨![1,0],by
    rw [mem_sphere,dist_zero_right]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm (![1,0] : Plane) 0⟩

lemma on_ray (x : Plane) (hx : x ≠ 0) :
    ∃ y ∈ sphere (0:Plane) 1, x = ‖x‖ • y := by
  have hn := norm_pos_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x,?_,(smul_inv_smul₀ hn.ne' x).symm⟩
  rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
    inv_mul_cancel₀ hn.ne']

lemma Support.lower (h : Support P) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, m * ‖x‖ ≤ P x + P (-x) := by
  obtain ⟨v,hv,he⟩ := (isCompact_sphere (0:Plane) 1).exists_isMinOn sphere_plane
    (h.cont.add (h.cont.comp continuous_neg)).continuousOn
  have hv' : v ≠ 0 := by intro hh; simp [hh] at hv
  refine ⟨_,h.positive v hv',fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx,h.zero]
  obtain ⟨y,hy,hxy⟩ := on_ray x hx
  have hl : P v + P (-v) ≤ P y + P (-y) := he hy
  have h₁ := h.hom (norm_nonneg x) y
  have h₂ := h.hom (norm_nonneg x) (-y)
  rw [← hxy] at h₁
  rw [smul_neg,← hxy] at h₂
  linarith [mul_le_mul_of_nonneg_left hl (norm_nonneg x)]

lemma Support.finite (h : Support P) {ε : ℝ} (he : 0 < ε) :
    ∃ F : Fan, ∀ x, F.p x ≤ P x ∧ P x ≤ F.p x + ε * ‖x‖ := by
  classical
  choose a ha ha' using h.atPoint
  let U := fun y : Plane => {x : Plane | P x < a y x + ε}
  have ho (y) : IsOpen (U y) :=
    isOpen_lt h.cont ((a y).continuous.add continuous_const)
  have hu : sphere (0:Plane) 1 ⊆ ⋃ y, U y := by
    intro x _
    exact mem_iUnion.mpr ⟨x,show P x < a x x + ε by rw [ha' x]; linarith⟩
  obtain ⟨s,hs⟩ := (isCompact_sphere (0:Plane) 1).elim_finite_subcover U ho hu
  obtain ⟨x,hx⟩ := sphere_plane
  obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hs hx)
  let F : Fan := ⟨s.image a,⟨a i,Finset.mem_image_of_mem _ hi⟩⟩
  refine ⟨F,fun z => ⟨?_,?_⟩⟩
  · obtain ⟨b,hb,he'⟩ := F.support z
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
    exact he'.trans_le (ha y z)
  by_cases hz : z = 0
  · simp [hz,h.zero,F.p_zero]
  obtain ⟨y,hy,hzy⟩ := on_ray z hz
  obtain ⟨j,hj,hjy⟩ := mem_iUnion₂.mp (hs hy)
  have hxy : P y ≤ F.p y + ε :=
    (show P y < a j y + ε from hjy).le.trans (add_le_add
      (F.lower (Finset.mem_image_of_mem _ hj) y) le_rfl)
  have h₁ := h.hom (norm_nonneg z) y
  have h₂ := F.scale (norm_nonneg z) y
  rw [← hzy] at h₁ h₂
  linarith [mul_le_mul_of_nonneg_left hxy (norm_nonneg z)]

lemma Support.approx (h : Support P) :
    ∃ (B : Set Plane) (F : ℕ → Fan), IsCompact B ∧
      (∀ n, unit P ⊆ (F n).region ∧ (F n).region ⊆ B) ∧
      (∀ x, Tendsto (fun n => (F n).p x) atTop (𝓝 (P x))) ∧
      ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
        ∀ (x : ℕ → Plane) (y : Plane), Tendsto x atTop (𝓝 y) →
        Tendsto (fun n => (F (φ n)).p (x n)) atTop (𝓝 (P y)) := by
  obtain ⟨m,hm,hl⟩ := h.lower
  let e (n : ℕ) := m/4 * (1/((n:ℝ)+1))
  have he (n) : 0 < e n := by unfold e; positivity
  have he' (n) : e n ≤ m/4 := by
    apply mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ m/4)
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (m/4)
  choose F hf using fun n => h.finite (he n)
  have hc (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (x : ℕ → Plane) (y : Plane) (hx : Tendsto x atTop (𝓝 y)) :
      Tendsto (fun n => (F (φ n)).p (x n)) atTop (𝓝 (P y)) := by
    have h₁ : Tendsto (fun n => P (x n)) atTop (𝓝 (P y)) := h.cont.continuousAt.tendsto.comp hx
    have h₂ := h₁.sub ((ht.comp hφ).mul hx.norm)
    rw [zero_mul,sub_zero] at h₂
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₂ h₁
      (fun n => sub_le_iff_le_add.mpr (hf (φ n) (x n)).2) (fun n => (hf (φ n) (x n)).1)
  refine ⟨closedBall 0 (4/m),F,isCompact_closedBall _ _,fun n => ⟨?_,?_⟩,
    fun x => hc id tendsto_id _ x tendsto_const_nhds,hc⟩
  · exact fun x hx => (add_le_add (hf n x).1 (hf n (-x)).1).trans hx
  intro x hx
  change (F n).p x + (F n).p (-x) ≤ 2 at hx
  rw [mem_closedBall,dist_zero_right,le_div_iff₀ hm]
  have he'' := (hf n (-x)).2
  rw [norm_neg] at he''
  linarith [(hf n x).2,hl x,mul_le_mul_of_nonneg_right (he' n) (norm_nonneg x)]

end Wang.Perimeter
