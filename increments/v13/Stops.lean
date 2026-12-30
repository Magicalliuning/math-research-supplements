import Stretch
open Set Metric
noncomputable section
namespace V13.Orbit

variable {ι : Type} [Fintype ι] {v : ι → E} {p : ι → ι} {r : ι}
def spoke (v : ι → E) (i : ι) := v i-centroid (hull v)
def slack (v : ι → E) (p : ι → ι) (i : ι) := inner ℝ (spoke v i) (v (p i)-v i)
def loss (v : ι → E) (p : ι → ι) (u : E) (i : ι) :=
  inner ℝ u (spoke v i) * inner ℝ u (v i-v (p i))

theorem slope (h : Shape v) (L : E ≃ₗ[ℝ] E) (u : E) (t : ℝ)
    (e : ∀ x y, inner ℝ (L x) (L y) = inner ℝ x y + t*(inner ℝ u x * inner ℝ u y))
    (p : ι → ι) (i : ι) :
    slack (L ∘ v) p i = slack v p i - t * loss v p u i := by
  unfold slack loss spoke
  simp only [Function.comp_apply,linearHull,linearCentroid h.body,← map_sub,e]
  rw [show v i - v (p i) = -(v (p i)-v i) by abel,inner_neg_right]
  ring

theorem positiveSide (h : Body (hull v)) {u : E} (nz : u ≠ 0) :
    ∃ i, 0 < inner ℝ u (spoke v i) := by
  let g := centroid (hull v)
  obtain ⟨a,ha,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h.inside)
  have pos := norm_pos_iff.mpr nz
  let t := a / (2*‖u‖)
  have ht : 0 < t := by unfold t;positivity
  have inside : g + t • u ∈ hull v := by
    apply sub
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    change a / (2*‖u‖) * ‖u‖ < a
    field_simp
    linarith
  by_contra! fail
  have all (i) : 0 ≤ aff (inner ℝ u g) (-u) (v i) := by
    have f : inner ℝ u (v i-g) ≤ 0 := fail i
    rw [inner_sub_right] at f
    rw [aff,inner_neg_left];linarith
  have q := affHull all _ inside
  rw [aff,inner_neg_left,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at q
  linarith only [q,mul_pos ht (sq_pos_of_pos pos)]

theorem oneSide (h : Shape v) (w : works v r p) {u : E}
    (nz : u ≠ 0) (root : inner ℝ u (spoke v r) ≤ 0) :
    ∃ i, i ≠ r ∧ 0 < loss v p u i := by
  classical
  let s := Finset.univ.filter (fun i => 0 < inner ℝ u (spoke v i))
  obtain ⟨a,ha⟩ := positiveSide h.body nz
  obtain ⟨i,hi,top⟩ := Finset.exists_max_image s (fun j => ‖spoke v j‖^2)
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  have pos := (Finset.mem_filter.mp hi).2
  have ne : i ≠ r := by rintro rfl;exact root.not_gt pos
  have up : ‖spoke v i‖^2 < ‖spoke v (p i)‖^2 :=
    rise (h.inj.ne (w i ne).1) ((arrow_iff h _ _).mp (w i ne).2)
  have other : inner ℝ u (spoke v (p i)) ≤ 0 :=
    le_of_not_gt fun q => up.not_ge (top _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩))
  refine ⟨i,ne,mul_pos pos ?_⟩
  rw [show v i-v (p i) = spoke v i-spoke v (p i) by unfold spoke;abel,inner_sub_right]
  exact sub_pos.mpr (lt_of_le_of_lt other pos)

theorem stops (h : Shape v) (w : works v r p) {u : E} (nz : u ≠ 0) :
    ∃ i, i ≠ r ∧ 0 < loss v p u i := by
  rcases le_total (inner ℝ u (spoke v r)) 0 with hr|hr
  · exact oneSide h w nz hr
  have hn : inner ℝ (-u) (spoke v r) ≤ 0 := by rw [inner_neg_left];exact neg_nonpos.mpr hr
  obtain ⟨i,n,q⟩ := oneSide h w (neg_ne_zero.mpr nz) hn
  exact ⟨i,n,by simpa [loss,inner_neg_left] using q⟩

end V13.Orbit
