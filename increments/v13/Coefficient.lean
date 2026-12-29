import Fibre

open Set MeasureTheory
noncomputable section
namespace V13.Weight
variable {K : Set E} {a y : E} {t : ℝ}

theorem compactFibre (h : Body K) (a y : E) : IsCompact (sectionAt K a y) := by
  have closed : IsClosed (sectionAt K a y) :=
    (graphCompact h a).isClosed.preimage (continuous_const.prodMk continuous_id)
  exact isCompact_Icc.of_isClosed_subset closed (fun _ p => (member.mp p).1)

theorem after (h : Body K) (ha : a ∈ K) (p : t ∈ sectionAt K a y) :
    Icc t 1 ⊆ sectionAt K a y := by
  obtain ⟨ht,z,hz,rfl⟩ := member.mp p
  intro r hr
  refine member.mpr ⟨⟨ht.1.trans hr.1,hr.2⟩,?_⟩
  rcases (ht.1.trans hr.1).eq_or_lt with e|e
  · exact ⟨z,hz,by rw [show r = t by linarith [ht.1,hr.1]]⟩
  have n : 0 ≤ 1-t/r := sub_nonneg.mpr ((div_le_one e).mpr hr.1)
  have w := h.convex ha hz n (div_nonneg ht.1 e.le) (sub_add_cancel _ _)
  refine ⟨_,w,?_⟩
  simp only [H,smul_add,smul_smul,mul_sub,mul_one,mul_div_cancel₀ _ e.ne']
  module

theorem takeMax (h : Body K) (ha : a ∈ K) (hy : y ∈ K) :
    0 ≤ space K a y ∧ space K a y ≤ 1 ∧
    ∃ z ∈ K, y = space K a y • a + (1-space K a y) • z := by
  have one : 1 ∈ sectionAt K a y := member.mpr
    ⟨⟨zero_le_one,le_rfl⟩,y,hy,by simp [H]⟩
  obtain ⟨t,p,least⟩ := (compactFibre h a y).exists_isMinOn
    ⟨1,one⟩ (f := id) continuous_id.continuousOn
  have eq : sectionAt K a y = Icc t 1 :=
    Subset.antisymm (fun _ e => ⟨least e,(member.mp e).1.2⟩) (after h ha p)
  obtain ⟨ht,z,hz,ez⟩ := member.mp p
  rw [spaceEq h,eq,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr ht.2)]
  refine ⟨by linarith [ht.2],by linarith [ht.1],z,hz,?_⟩
  rw [sub_sub_cancel]
  exact ez.symm

theorem bound (h : Body K) (ha : a ∈ K) {p : ℝ} (hp : 0 ≤ p) (lp : p ≤ 1)
    {z : E} (hz : z ∈ K) (eq : y = p • a + (1-p) • z) : p ≤ space K a y := by
  have sub : Icc (1-p) 1 ⊆ sectionAt K a y := by
    apply after h ha
    refine member.mpr ⟨⟨by linarith,by linarith⟩,z,hz,?_⟩
    simp [H,eq]
  have q := measureReal_mono (μ := volume) sub (compactFibre h a y).measure_ne_top
  rw [spaceEq h]
  simpa only [Real.volume_real_Icc,sub_sub_cancel,max_eq_left hp] using q

theorem mix (h : Body K) (ha : a ∈ K) {x y : E} (hx : x ∈ K) (hy : y ∈ K)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (sum : p+q=1) :
    p*space K a x+q*space K a y ≤ space K a (p • x + q • y) := by
  obtain ⟨nx,lx,X,xk,eqx⟩ := takeMax h ha hx
  obtain ⟨ny,ly,Y,yk,eqy⟩ := takeMax h ha hy
  let s := p*space K a x+q*space K a y
  let u := p*(1-space K a x)
  let v := q*(1-space K a y)
  have nu : 0 ≤ u := mul_nonneg hp (sub_nonneg.mpr lx)
  have nv : 0 ≤ v := mul_nonneg hq (sub_nonneg.mpr ly)
  have add : u+v = 1-s := by unfold u v s; linarith only [sum]
  have eq : p • x + q • y = s • a + (u • X + v • Y) := by
    calc
      _ = p • (space K a x • a+(1-space K a x) • X) +
          q • (space K a y • a+(1-space K a y) • Y) :=
        congrArg₂ (fun x y => p • x + q • y) eqx eqy
      _ = _ := by unfold s u v; module
  have ns : 0 ≤ s := add_nonneg (mul_nonneg hp nx) (mul_nonneg hq ny)
  have ls : s ≤ 1 := by linarith
  rcases (add_nonneg nu nv).eq_or_lt with z|z
  · apply bound h ha ns ls ha
    rw [eq,← add,show u = 0 by linarith,show v = 0 by linarith]
    simp
  have mem := h.convex xk yk (div_nonneg nu z.le) (div_nonneg nv z.le)
    (by rw [← add_div,div_self z.ne'])
  apply bound h ha ns ls mem
  rw [eq,← add,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ z.ne',mul_div_cancel₀ _ z.ne']

end V13.Weight
