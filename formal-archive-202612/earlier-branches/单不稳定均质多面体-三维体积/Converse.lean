import Radial

namespace Ambient
open Shadow Chord MeasureTheory
noncomputable section

theorem crossing {K : Set E} {a b : E} (cl : IsClosed K) (ha : a ∈ K) (hb : b ∉ K) :
    ∃ y ∈ segment ℝ a b, y ∈ frontier K := by
  by_contra! bad
  have h (y : E) (hy : y ∈ segment ℝ a b) (k : y ∈ K) : y ∈ interior K :=
    by_contra fun e => bad y hy ⟨subset_closure k,e⟩
  have j : segment ℝ a b ⊆ interior K ∪ Kᶜ := by
    intro y hy
    by_cases k : y ∈ K
    · exact Or.inl (h y hy k)
    exact Or.inr k
  obtain ⟨z,_,i,c⟩ := (convex_segment a b).isPreconnected (interior K) Kᶜ
    isOpen_interior cl.isOpen_compl j ⟨a,left_mem_segment _ _ _,h _ (left_mem_segment _ _ _) ha⟩
      ⟨b,right_mem_segment _ _ _,hb⟩
  exact c (interior_subset i)

theorem advance (x u : E) {ε : ℝ} (e : 0<ε) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ x+t • u ∈ Metric.ball x ε := by
  let t := min (1/2 : ℝ) (ε/(‖u‖+1))
  have p : 0<t := lt_min (by norm_num) (by positivity)
  have h : t*(‖u‖+1) ≤ ε := (le_div_iff₀ (by positivity : 0<‖u‖+1)).mp (min_le_right _ _)
  refine ⟨t,p,lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
  rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos p]
  linarith

/-- A boundary point immediately leaves a convex set in the radial
direction from any interior centre. -/
theorem beyond {K : Set E} {g x : E} (cv : Convex ℝ K)
    (inside : g ∈ interior K) (hx : x ∈ frontier K) {s : ℝ} (pos : 0<s) :
    x+s • (x-g) ∉ K := by
  intro y
  have f : 0<1+s := by positivity
  have p := cv.combo_interior_self_mem_interior inside y
    (show 0<s/(1+s) by positivity) (show 0≤1/(1+s) by positivity)
    (by rw [← add_div,add_comm s,div_self f.ne'])
  have d : (s/(1+s)) • g + (1/(1+s)) • (x+s • (x-g))=x := by
    rw [smul_add,smul_smul,smul_sub,show (1/(1+s))*s=s/(1+s) by ring]
    rw [← add_sub_assoc,add_comm ((s/(1+s)) • g),sub_add_cancel,← add_smul,← add_div,div_self f.ne',one_smul]
  exact hx.2 (d ▸ p)

theorem necessary {K : Set E} {g x : E} (cv : Convex ℝ K) (cl : IsClosed K)
    (inside : g ∈ interior K) (h : unstable K g x) : touch K g x := by
  obtain ⟨hx,ε,e,H⟩ := h
  have X := cl.closure_subset hx.1
  have non : x≠g := by rintro rfl;exact hx.2 inside
  refine ⟨X,?_⟩
  intro y hy ne
  by_contra! bad
  obtain ⟨t,p,t1,A⟩ := advance x (y-x) e
  obtain ⟨s,q,_,B⟩ := advance x (x-g) e
  have a : x+t • (y-x) ∈ K := by
    apply cv.segment_subset X hy
    rw [segment_eq_image']
    exact ⟨t,⟨p.le,t1.le⟩,rfl⟩
  have b := beyond cv inside hx q
  obtain ⟨z,hz,k⟩ := crossing cl a b
  have near := (convex_ball x ε).segment_subset A B hz
  have u : 0 ≤ inner ℝ (x-g) (x+t • (y-x)-x) := by
    rw [add_sub_cancel_left,real_inner_smul_right];exact mul_nonneg p.le bad
  have v : 0 < inner ℝ (x-g) (x+s • (x-g)-x) := by
    rw [add_sub_cancel_left,real_inner_smul_right]
    exact mul_pos q (real_inner_self_pos.mpr (sub_ne_zero.mpr non))
  obtain ⟨l,r,hl,hr,sum,rfl⟩ := hz
  have sign := affineScore g x (x+t • (y-x)) (x+s • (x-g)) sum
  generalize hz : l • (x+t • (y-x)) + r • (x+s • (x-g)) = z at sign near k
  have zn : z≠x := by
    intro same
    rw [same,sub_self,inner_zero_right] at sign
    rcases hr.eq_or_lt with j|j
    · rw [← j,add_zero] at sum
      have eq : l • (x+t • (y-x)) + r • (x+s • (x-g)) = x := hz.trans same
      rw [sum,one_smul,← j,zero_smul,add_zero,add_eq_left] at eq
      exact (smul_ne_zero p.ne' (sub_ne_zero.mpr ne)) eq
    linarith only [sign,mul_nonneg hl u,mul_pos j v]
  have high : 0 ≤ inner ℝ (x-g) (z-x) := sign.symm ▸
    add_nonneg (mul_nonneg hl u) (mul_nonneg hr v.le)
  have far := pow_le_pow_left₀ (norm_nonneg _) (H z k zn near).le 2
  have D : ‖z-g‖^2 = ‖x-g‖^2 + 2*inner ℝ (x-g) (z-x)+‖z-x‖^2 := by
    rw [← norm_add_sq_real,show x-g+(z-x)=z-g by abel]
  linarith only [D,far,high,sq_pos_of_pos (norm_sub_pos_iff.mpr zn)]

theorem boundaryIff {S : Set E} (fin : S.Finite) {g x : E}
    (inside : g ∈ interior (convexHull ℝ S)) :
    unstable (convexHull ℝ S) g x ↔ touch S g x :=
  ⟨fun h => (touchHull _ _ _).mp (necessary (convex_convexHull _ _)
    (fin.isCompact_convexHull ℝ).isClosed inside h),
    fun h => strictMaximum fin ((touchHull _ _ _).mpr h)⟩

end
end Ambient
