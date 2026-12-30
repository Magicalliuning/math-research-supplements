import TurnExistence

/-! Two supporting inequalities at a turning point give a strict
certificate for the area maximum and independent coordinates. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Wang.Perimeter

lemma cramer (x y z : Plane) (L : Form) :
    cross x y * L z = cross x z * L y + cross z y * L x := by
  have he : cross x y • z = cross x z • y + cross z y • x := by
    funext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,cross] <;> ring
  simpa only [map_smul,map_add,smul_eq_mul] using congrArg L he

def coords (a b c : Form) : Plane →ₗ[ℝ] Plane :=
  LinearMap.pi ![(b-a).toLinearMap,(c-a).toLinearMap]

lemma coords_zero (a b c : Form) (x : Plane) : coords a b c x 0 = b x - a x := rfl
lemma coords_one (a b c : Form) (x : Plane) : coords a b c x 1 = c x - a x := rfl

namespace Fan

variable {F : Fan} {x y z : Plane} {a b c : Form} {u : ℝ}

lemma turn_forms (hr : F.Regular x u) (ht : F.Turn x u y)
    (ha : F.Face x a) (hb : F.Face y b) (hc : F.Face (-x-y) c) :
    0 < (a-b) x ∧ (a-b) x < 2 ∧ 0 < (a-c) x ∧ (a-c) x < 2 ∧
      (b-a) y = u ∧ (c-a) y = (a-c) x + u - 2 := by
  have hu := ht.first hr ha
  have hv := ht.second hr ha
  rw [gap,hb.2] at hu
  rw [gap,hc.2,map_sub,map_neg,map_sub,map_neg] at hv
  have bound {f : Form} (hf : f ∈ F.forms) (hfa : f ≠ a) :
      0 < (a-f) x ∧ (a-f) x < 2 := by
    have hlt := (F.lower hf x).lt_of_ne fun he => hfa (hr.single f a ⟨hf,he.symm⟩ ha)
    have hlow := F.lower hf (-x)
    rw [map_neg] at hlow
    have h := hr.inside
    rw [width,ha.2] at h
    rw [sub_apply]
    exact ⟨sub_pos.mpr (hlt.trans_eq ha.2),by linarith⟩
  have hba : b ≠ a := by
    intro he
    rw [he,sub_self] at hu
    exact hr.pos.ne hu
  have hca : c ≠ a := by
    intro he
    rw [he] at hv
    linarith [hr.upper]
  refine ⟨(bound hb.1 hba).1,(bound hb.1 hba).2,(bound hc.1 hca).1,
    (bound hc.1 hca).2,hu,?_⟩
  simp only [sub_apply]
  linarith

def certificate (x : Plane) (a b c : Form) : Form :=
  ((a-c) x) • (b-a) - ((a-b) x) • (c-a)

lemma certificate_zero (x : Plane) (a b c : Form) : certificate x a b c x = 0 := by
  simp only [certificate,sub_apply,smul_apply,smul_eq_mul]
  ring

lemma certificate_pos (hr : F.Regular x u) (ht : F.Turn x u y)
    (ha : F.Face x a) (hb : F.Face y b) (hc : F.Face (-x-y) c) :
    0 < certificate x a b c y := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := turn_forms hr ht ha hb hc
  rw [certificate,sub_apply,smul_apply,
    smul_apply,smul_eq_mul,smul_eq_mul,h5,h6]
  let A := (a-b) x
  let B := (a-c) x
  have hlt : A*B*2 < B*u*2 + A*(2-u)*2 := by
    have hv := sub_pos.mpr hr.upper
    have ha' : A*B < B*2 := by nlinarith
    have hb' : A*B < A*2 := by nlinarith
    linarith [mul_lt_mul_of_pos_right ha' hr.pos,mul_lt_mul_of_pos_right hb' hv]
  change 0 < B*u - A*(B+u-2)
  linarith

lemma certificate_max (hr : F.Regular x u) (ht : F.Turn x u y)
    (ha : F.Face x a) (hb : F.Face y b) (hc : F.Face (-x-y) c)
    (hz : z ∈ F.feasible x a u) :
    certificate x a b c z ≤ certificate x a b c y := by
  obtain ⟨h1,_,h3,_,h5,h6⟩ := turn_forms hr ht ha hb hc
  have hz1 : F.p z - a z ≤ u := hz.1
  have hz2 : F.p (-x-z) - a (-x-z) ≤ 2-u := hz.2
  have hl : (b-a) z ≤ (b-a) y := by
    rw [h5,sub_apply]
    linarith [F.lower hb.1 z]
  have hh : (c-a) y ≤ (c-a) z := by
    have he := F.lower hc.1 (-x-z)
    rw [map_sub,map_neg] at he hz2
    rw [h6,sub_apply,sub_apply]
    linarith
  change (a-c) x * (b-a) z - (a-b) x * (c-a) z ≤
    (a-c) x * (b-a) y - (a-b) x * (c-a) y
  exact sub_le_sub (mul_le_mul_of_nonneg_left hl h3.le) (mul_le_mul_of_nonneg_left hh h1.le)

theorem Turn.maximal (ht : F.Turn x u y) (hr : F.Regular x u)
    (ha : F.Face x a) (hz : z ∈ F.feasible x a u) : cross x z ≤ cross x y := by
  obtain ⟨b,hb⟩ := F.support y
  obtain ⟨c,hc⟩ := F.support (-x-y)
  have he := cramer x y z (certificate x a b c)
  rw [certificate_zero,mul_zero,add_zero] at he
  apply (mul_le_mul_iff_left₀ (certificate_pos hr ht ha hb hc)).mp
  rw [← he]
  exact mul_le_mul_of_nonneg_left (certificate_max hr ht ha hb hc hz) ht.pos.le

lemma no_forward (hr : F.Regular x u) (ht : F.Turn x u y)
    (ht' : F.Turn x u z) {t : ℝ} (he : z = y+t • x) : t ≤ 0 := by
  obtain ⟨a,ha⟩ := F.support x
  by_contra! h
  have hlt := ha.shorten hr.single hr.pos h (ht.first hr ha).le
  rw [← he,ht'.first hr ha] at hlt
  exact hlt.false

theorem turn_unique (hr : F.Regular x u) (ht : F.Turn x u y)
    (ht' : F.Turn x u z) : y = z := by
  obtain ⟨a,ha⟩ := F.support x
  have he := (ht.maximal hr ha (ht'.feasible_mem hr ha)).antisymm
    (ht'.maximal hr ha (ht.feasible_mem hr ha))
  obtain ⟨t,ht0⟩ := cross_kernel (y := z-y) hr.ne (by rw [cross_sub,he,sub_self])
  have he' : z = y+t • x := by rw [← ht0]; abel
  have hle := no_forward hr ht ht' he'
  have hge := no_forward hr ht' ht (t := -t) (by rw [neg_smul,← ht0]; abel)
  simpa [show t = 0 by linarith] using he'.symm

theorem chart_bijective (hr : F.Regular x u) (ht : F.Turn x u y)
    (ha : F.Face x a) (hb : F.Face y b) (hc : F.Face (-x-y) c) :
    Function.Bijective (coords a b c) := by
  have hi : Function.Injective (coords a b c) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    have he0 : (b-a) w = 0 := congrFun hw 0
    have he1 : (c-a) w = 0 := congrFun hw 1
    have he : certificate x a b c w = 0 := by
      rw [certificate,sub_apply,smul_apply,smul_apply,
        he0,he1,smul_zero,smul_zero,sub_zero]
    have hcross := cramer x y w (certificate x a b c)
    rw [he,certificate_zero,mul_zero,mul_zero,add_zero] at hcross
    have hz := (mul_eq_zero.mp hcross.symm).resolve_right (certificate_pos hr ht ha hb hc).ne'
    obtain ⟨t,rfl⟩ := cross_kernel hr.ne hz
    rw [map_smul,smul_eq_mul] at he0
    have hn : (b-a) x ≠ 0 := by
      have h1 := (turn_forms hr ht ha hb hc).1
      rw [sub_apply] at h1 ⊢
      linarith
    rw [(mul_eq_zero.mp he0).resolve_right hn,zero_smul]
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

end Fan
end Wang.Perimeter
