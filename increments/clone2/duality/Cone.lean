import duality.Laws

/-! A cone of finite quadrature formulas, with the last coordinate lowered freely. -/
noncomputable section
namespace Clone2.Duality
open Set
variable {X : Type*} {d : ℕ} {F : X → Vec d} {g : X → ℝ}

def coordinates (F : X → Vec d) := ∀ i, ∃ x, F x = Pi.single i 1

def cone (F : X → Vec d) (g : X → ℝ) : Set (Vec d × ℝ) :=
  {z | ∃ ν : Law X, positive ν ∧ lin F ν = z.1 ∧ z.2 ≤ lin g ν}

theorem convex_cone : Convex ℝ (cone F g) := by
  rintro x ⟨μ,hm,hx,hx'⟩ y ⟨ν,hn,hy,hy'⟩ a b ha hb _
  refine ⟨_,hm.mix hn ha hb,?_,?_⟩
  · simp only [map_add,map_smul,hx,hy,Prod.fst_add,Prod.smul_fst]
  · simp only [map_add,map_smul,smul_eq_mul,Prod.snd_add,Prod.smul_snd]
    exact add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)

theorem scale_cone {z : Vec d × ℝ} (hz : z ∈ cone F g) {r : ℝ} (hr : 0 ≤ r) :
    r • z ∈ cone F g := by
  obtain ⟨μ,hm,hx,hy⟩ := hz
  refine ⟨r • μ,?_,?_,?_⟩
  · intro x
    simpa only [Finsupp.smul_apply,smul_eq_mul] using mul_nonneg hr (hm x)
  · rw [map_smul,hx,Prod.smul_fst]
  · rw [map_smul,Prod.smul_snd,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hy hr

theorem atom_mem (x : X) : (F x, g x) ∈ cone F g := by
  classical
  refine ⟨Finsupp.single x 1,?_,?_,?_⟩
  · intro i
    rw [Finsupp.single_apply]
    split <;> norm_num
  · simp [lin]
  · simp [lin]

theorem orthant (hf : coordinates F) (hg : ∀ x, 0 ≤ g x)
    {v : Vec d} {t : ℝ} (hv : ∀ i, 0 ≤ v i) (ht : t ≤ 0) :
    (v,t) ∈ cone F g := by
  classical
  choose x hx using hf
  let μ := ∑ i, Finsupp.single (x i) (v i)
  refine ⟨μ,?_,?_,?_⟩
  · intro y
    unfold μ
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg (fun i _ => ?_)
    rw [Finsupp.single_apply]
    split
    · exact hv i
    · exact le_rfl
  · change lin F μ = v
    simp only [μ,lin,map_sum,Finsupp.linearCombination_single,hx]
    funext j
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul]
  · change t ≤ lin g μ
    simp only [μ,lin,map_sum,Finsupp.linearCombination_single,smul_eq_mul]
    exact ht.trans (Finset.sum_nonneg (fun i _ => mul_nonneg (hv i) (hg _)))

theorem cone_interior (hf : coordinates F) (hg : ∀ x, 0 ≤ g x) :
    (interior (cone F g)).Nonempty := by
  let U := (⋂ i, {v : Vec d | 0 < v i}) ×ˢ Iio (0:ℝ)
  have hU : IsOpen U :=
    (isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))).prod
      isOpen_Iio
  have h : U ⊆ cone F g := by
    rintro ⟨v,t⟩ ⟨hv,ht⟩
    exact orthant hf hg (fun i => le_of_lt (mem_iInter.mp hv i)) (le_of_lt ht)
  exact ⟨(fun _ => 1,-1),interior_maximal h hU (by simp [U])⟩

def project (F : X → Vec d) : Datum X →ₗ[ℝ] (Vec d × ℝ) :=
  ((lin F).comp (LinearMap.fst ℝ (Law X) ℝ)).prod (LinearMap.snd ℝ (Law X) ℝ)

theorem disjoint_interior {S : Set (Datum X)} (hq : quadrature F g S) :
    Disjoint (interior (cone F g)) (project F '' S) := by
  rw [Set.disjoint_left]
  rintro _ h ⟨z,hz,rfl⟩
  let U := (fun b : ℝ => (lin F z.1,b)) ⁻¹' interior (cone F g)
  have hU : IsOpen U := isOpen_interior.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hU z.2 h
  have h' : z.2+r/2 ∈ U := hr' (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,abs_of_pos (by positivity)]
    linarith)
  obtain ⟨μ,hm,he,hle⟩ := interior_subset h'
  have hx := hq z hz μ hm he
  change z.2+r/2 ≤ lin g μ at hle
  linarith

end Clone2.Duality
