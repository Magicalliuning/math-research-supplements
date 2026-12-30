import Interval

/-! Active normals for both Hildebrand pencils. One mixing coefficient works
for every direction, including directions that open ties. -/
noncomputable section
open Matrix Set
namespace Qutrit

def normal (i j : Fin 9) (p : V) : Row where
  toFun d := quad (H d i j) p / (2 * (p ⬝ᵥ p))
  map_add' d e := by
    simp only [H_add,quad,add_mulVec,dotProduct_add,add_div]
  map_smul' t d := by
    simp only [H_scale,quad,smul_mulVec,dotProduct_smul,smul_eq_mul,RingHom.id_apply,
      mul_div_assoc]

theorem normal_den {p : V} (hp : p 0 = 1) : 0 < 2 * (p ⬝ᵥ p) := by
  apply mul_pos (by norm_num)
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
    ⟨0,Finset.mem_univ _,by rw [hp]; norm_num⟩

theorem H_oneStep (d : Spec) (r : ℝ) (i j : Fin 9) :
    H (oneStep d r) i j = H d i j - (2*r) • (1 : Test) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [H,oneStep,one_apply] <;> ring

theorem normal_shift {p : V} (hp : p 0 = 1) (i j : Fin 9) (d : Spec) (r : ℝ) :
    normal i j p (oneStep d r) = normal i j p d - r := by
  change quad _ _ / _ = quad _ _ / _ - r
  simp only [H_oneStep,quad,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,
    dotProduct_smul,smul_eq_mul]
  have hne := (normal_den hp).ne'
  rw [div_eq_iff hne, sub_mul, div_mul_cancel₀ _ hne]
  ring

def Source (x : Spec) (i j : Fin 9) (a : Row) : Prop :=
  ∃ p : V, H x i j *ᵥ p = 0 ∧ p 0 = 1 ∧ a = normal i j p

def NormalAt (x : Spec) (a : Row) : Prop := Source x 5 6 a ∨ Source x 6 5 a

theorem select_source {x : Spec} (i j : Fin 9) (hi : 1 ≤ i)
    (hx : Feasible x) (hs : x 7 < x 0) :
    (∀ d : Spec, Inward (H x i j) (H d i j)) ∨ ∃ a, Source x i j a := by
  by_cases h : Active (H x i j)
  · obtain ⟨p,hp,hne⟩ := h
    have hp0 : p 0 ≠ 0 := fun he => hne (ker_first hx hs hi p hp he)
    right
    exact ⟨_, (p 0)⁻¹ • p, by rw [mulVec_smul,hp,smul_zero], inv_mul_cancel₀ hp0, rfl⟩
  · exact Or.inl fun _ u hu hu0 => (h ⟨u,hu0,hu⟩).elim

theorem Source.inward {x : Spec} {i j : Fin 9} (hi : 1 ≤ i)
    (hx : Feasible x) (hs : x 7 < x 0) {a : Row} (ha : Source x i j a)
    (d : Spec) (r : ℝ) (hr : r < a d) :
    Inward (H x i j) (H (oneStep d r) i j) := by
  obtain ⟨p,hp,hp0,rfl⟩ := ha
  have hpos : 0 < normal i j p (oneStep d r) := by
    rw [normal_shift hp0]
    exact sub_pos.mpr hr
  have hq : 0 < quad (H (oneStep d r) i j) p :=
    (lt_div_iff₀ (normal_den hp0)).mp hpos |>.trans_eq' (zero_mul _)
  intro z hz hk
  have hz0 : z 0 ≠ 0 := fun he => hz (ker_first hx hs hi z hk he)
  have he : z - z 0 • p = 0 := by
    apply ker_first (e := j) hx hs hi
    · rw [mulVec_sub,mulVec_smul,hk,hp,smul_zero,sub_zero]
    · simp [hp0]
  conv_rhs => rw [sub_eq_zero.mp he]
  rw [quad,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc]
  exact mul_pos (mul_self_pos.mpr hz0) hq

theorem Source.nonneg {x : Spec} {i j : Fin 9} {a : Row} (ha : Source x i j a)
    {d : Spec} (hd : (H d i j).PosSemidef) : 0 ≤ a d := by
  obtain ⟨p,_,hp0,rfl⟩ := ha
  exact div_nonneg ((psd_iff hd.1).mp hd p) (normal_den hp0).le

theorem NormalAt.nonneg {x : Spec} {a : Row} (ha : NormalAt x a)
    {d : Spec} (hd : Feasible d) : 0 ≤ a d := by
  rcases ha with h|h
  · exact h.nonneg hd.2.2.1
  · exact h.nonneg hd.2.2.2

theorem NormalAt.vanish {x : Spec} {a : Row} (ha : NormalAt x a) : a x = 0 := by
  rcases ha with ⟨p,hp,_,rfl⟩|⟨p,hp,_,rfl⟩ <;>
    simp [normal,quad,hp]

theorem pick_normals {x w : Spec} (hx : Feasible x) (hs : x 7 < x 0)
    (hw : Supports w) (hz : price x w = 0) (h1 : total w = 1) :
    ∃ a b : Row, NormalAt x a ∧ NormalAt x b ∧
      ∀ d : Spec, Allowed x d → a d ≤ price d w ∨ b d ≤ price d w := by
  have step (d : Spec) (hd : Allowed x d) (r : ℝ) (hr : price d w < r)
      (ha : Inward (H x 5 6) (H (oneStep d r) 5 6))
      (hb : Inward (H x 6 5) (H (oneStep d r) 6 5)) : False := by
    have hl := inward_price hx (bottom_pos hx hs) hw hz _ (allowed_oneStep hd r) ha hb
    rw [price_oneStep h1] at hl
    exact hr.not_ge (sub_nonneg.mp hl)
  rcases select_source 5 6 (by decide) hx hs with hA|⟨a,ha⟩
  · rcases select_source 6 5 (by decide) hx hs with hB|⟨b,hb⟩
    · exact (step 0 (fun _ _ => by simp [gap]) 1 (by simp [price]) (hA _) (hB _)).elim
    refine ⟨b,b,.inr hb,.inr hb,fun d hd => Or.inl (le_of_not_gt fun he => ?_)⟩
    obtain ⟨r,hr,hr'⟩ := exists_between he
    exact step d hd r hr (hA _) (hb.inward (by decide) hx hs d r hr')
  rcases select_source 6 5 (by decide) hx hs with hB|⟨b,hb⟩
  · refine ⟨a,a,.inl ha,.inl ha,fun d hd => Or.inl (le_of_not_gt fun he => ?_)⟩
    obtain ⟨r,hr,hr'⟩ := exists_between he
    exact step d hd r hr (ha.inward (by decide) hx hs d r hr') (hB _)
  refine ⟨a,b,.inl ha,.inr hb,?_⟩
  intro d hd
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min h.1 h.2)
  exact step d hd r hr (ha.inward (by decide) hx hs d r (lt_min_iff.mp hr').1)
    (hb.inward (by decide) hx hs d r (lt_min_iff.mp hr').2)

theorem supporting_mix {x w : Spec} (hx : Feasible x) (hs : x 7 < x 0)
    (hw : Supports w) (hz : price x w = 0) (h1 : total w = 1) :
    ∃ a b : Row, NormalAt x a ∧ NormalAt x b ∧
      ∃ t ∈ Icc (0 : ℝ) 1, ∀ d : Spec, Allowed x d →
        (1-t)*a d + t*b d ≤ price d w := by
  obtain ⟨a,b,ha,hb,h⟩ := pick_normals hx hs hw hz h1
  have hc (d : Spec) (hd : Allowed x d) :
      (a - cost w) d ≤ 0 ∨ (b - cost w) d ≤ 0 :=
    (h d hd).imp sub_nonpos.mpr sub_nonpos.mpr
  obtain ⟨t,ht,hm⟩ := mix_parameter _ _ hc
  refine ⟨a,b,ha,hb,t,ht,fun d hd => ?_⟩
  have hh : (1-t)*(a d - price d w) + t*(b d - price d w) ≤ 0 := hm d hd
  linarith

#print axioms supporting_mix
end Qutrit
