import Cuts

open Set Filter
open scoped Topology
noncomputable section
namespace V13

/-- The sharp one-point centroid inequality in dimension three follows
by taking the limit of the one-copy test. -/
theorem onePoint {K : Set E} (h : Body K) {b : ℝ} {u : E}
    (positive : ∀ y ∈ K, 0 ≤ aff b u y) {x : E} (hx : x ∈ K) :
    aff b u x ≤ 4 * aff b u (centroid K) := by
  let M := aff b u (centroid K)
  let F (t : ℝ) := t^3 * aff b u x - (1+t+t^2+t^3) * M
  have lim : Tendsto F (𝓝[<] 1) (𝓝 (F 1)) :=
    (show Continuous F by unfold F; fun_prop).continuousWithinAt
  have low : F 1 ≤ 0 := by
    apply le_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
    have p : pack K {(x,t)} := by
      refine ⟨?_,?_⟩
      · simp only [Finset.mem_singleton]; rintro a rfl; exact ⟨hx,ht.1,ht.2⟩
      · rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _
    have q := budget_of_mean h positive le_rfl _ p
    rw [Finset.sum_singleton] at q
    change t^3*((1-t)*aff b u x + t*M) ≤ M at q
    apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr ht.2)
    unfold F
    linarith only [q]
  unfold F M at low
  linarith only [low]

theorem opposite {ι : Type} [Fintype ι] {v : ι → E} (h : Body (hull v))
    (u : E) (r : ι) : ∃ j, inner ℝ u (v r-centroid (hull v))
      ≤ -3 * inner ℝ u (v j-centroid (hull v)) := by
  obtain ⟨k,_,lo⟩ := Finset.exists_min_image Finset.univ
    (fun i => inner ℝ u (v i)) ⟨r, Finset.mem_univ _⟩
  have nz (j) : 0 ≤ aff (-inner ℝ u (v k)) u (v j) := by
    unfold aff; linarith only [lo j (Finset.mem_univ _)]
  have hh := onePoint h (affHull nz) (subset_convexHull ℝ _ (mem_range_self r))
  unfold aff at hh
  refine ⟨k,?_⟩
  rw [inner_sub_right, inner_sub_right]
  linarith only [hh]

def canStep (A B : E) := ‖B‖^2 ≤ inner ℝ A B

theorem step_iff (g x y : E) :
    blocked g x y ↔ canStep (y-g) (x-g) := by
  unfold blocked canStep
  rw [real_inner_comm (x-g) (y-g),← real_inner_self_eq_norm_sq,
    show y-x = (y-g)-(x-g) by abel,inner_sub_right]
  exact sub_nonneg

/-- From any nonnegative-to-negative crossing one may replace the
predecessor by a point of the actual central section. -/
theorem central {K : Set E} {g u A B : E} (cv : Convex ℝ K)
    (ha : A ∈ K) (hb : B ∈ K) (a : 0 ≤ inner ℝ u (A-g)) (b : inner ℝ u (B-g) < 0)
    (e : canStep (A-g) (B-g)) :
    ∃ C ∈ K, inner ℝ u (C-g) = 0 ∧ canStep (C-g) (B-g) := by
  let z := inner ℝ u (A-g) - inner ℝ u (B-g)
  have hz : 0 < z := sub_pos.mpr (lt_of_lt_of_le b a)
  let p := -inner ℝ u (B-g)/z
  let q := inner ℝ u (A-g)/z
  have hp : 0 ≤ p := div_nonneg (neg_nonneg.mpr b.le) hz.le
  have hq : 0 ≤ q := div_nonneg a hz.le
  have pq : p+q = 1 := by
    unfold p q; rw [← add_div,add_comm,← sub_eq_add_neg,div_self hz.ne']
  have diff : p • A + q • B-g = p • (A-g)+q • (B-g) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,pq,one_smul]
  refine ⟨_,cv ha hb hp hq pq,?_,?_⟩
  · rw [diff,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    unfold p q; ring
  · unfold canStep at *
    rw [diff,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    linarith only [mul_le_mul_of_nonneg_left e hp,congrArg (fun t => t*‖B-g‖^2) pq]

end V13
