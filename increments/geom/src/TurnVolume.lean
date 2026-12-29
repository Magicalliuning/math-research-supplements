import TurnUnique
import Mathlib.MeasureTheory.Constructions.Pi

/-! Local change of variables for a cyclic move. In coordinates
(X,Y)=((b-a)x,(c-a)x), the transformation is
    (X,Y,u) -> (u,u-Y-2,2+X).
The two linear factors are involutions, in any chart. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Wang.Perimeter

private instance state_haar : (volume : Measure State).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure Plane) (volume : Measure ℝ)

def exchange : State →ₗ[ℝ] State where
  toFun p := (![p.2,p.1 1],p.1 0)
  map_add' x y := by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · rfl
  map_smul' r x := by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · rfl

def reflect : State →ₗ[ℝ] State where
  toFun p := (![p.1 0,p.1 0-p.1 1],p.2)
  map_add' x y := by
    apply Prod.ext
    · funext i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · rfl
      · change (x.1 0+y.1 0)-(x.1 1+y.1 1) = (x.1 0-x.1 1)+(y.1 0-y.1 1)
        ring
    · rfl
  map_smul' r x := by
    apply Prod.ext
    · funext i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · rfl
      · exact (mul_sub r (x.1 0) (x.1 1)).symm
    · rfl

lemma exchange_twice : Function.Involutive exchange := by
  intro p
  apply Prod.ext
  · funext i; fin_cases i <;> rfl
  · rfl

lemma reflect_twice : Function.Involutive reflect := by
  intro p
  apply Prod.ext
  · funext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rfl
    · exact sub_sub_cancel (p.1 0) (p.1 1)
  · rfl

lemma involution_volume (J : State →ₗ[ℝ] State) (hj : Function.Involutive J) :
    ∃ e : State ≃ᵐ State, MeasurePreserving e volume volume ∧ ∀ x, e x = J x := by
  let L := LinearEquiv.ofInvolutive J hj
  let e := L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hh : LinearMap.det J * LinearMap.det J = 1 := by
    rw [← LinearMap.det_comp,show J.comp J = LinearMap.id from LinearMap.ext hj,LinearMap.det_id]
  have hd : |LinearMap.det J| = 1 := by
    have he := congrArg abs hh
    rw [abs_mul,abs_one] at he
    nlinarith [abs_nonneg (LinearMap.det J)]
  refine ⟨e,⟨e.measurable,?_⟩,fun _ => rfl⟩
  ext S hs
  rw [Measure.map_apply e.measurable hs]
  have he := Measure.addHaar_image_linearMap volume J (e ⁻¹' S)
  rw [hd,ENNReal.ofReal_one,one_mul,show (⇑J) = e from rfl,
    image_preimage_eq _ e.surjective] at he
  exact he.symm

lemma change_volume (B : State ≃ₗ[ℝ] State) (J : State →ₗ[ℝ] State)
    (hj : Function.Involutive J) :
    ∃ e : State ≃ᵐ State, MeasurePreserving e volume volume ∧ ∀ x, B (e x) = J (B x) := by
  let g := B.symm.toLinearMap.comp (J.comp B.toLinearMap)
  have he (x : State) : B (g x) = J (B x) := B.apply_symm_apply _
  have hg : Function.Involutive g := by
    intro x
    apply B.injective
    rw [he,he,hj (B x)]
  obtain ⟨e,hm,ht⟩ := involution_volume g hg
  exact ⟨e,hm,fun x => by rw [ht,he]⟩

lemma chart_volume (A : Plane ≃ₗ[ℝ] Plane) :
    ∃ e : State ≃ᵐ State, MeasurePreserving e volume volume ∧
      ∀ (x y : Plane) (u v : ℝ), A y 0 = u → A y 1 = u-2-A x 1 →
        v = 2+A x 0 → e (x,u) = (y,v) := by
  let B := A.prodCongr (LinearEquiv.refl ℝ ℝ)
  let c : State := (![0,-2],2)
  obtain ⟨g,hg,h₁⟩ := change_volume B exchange exchange_twice
  obtain ⟨h,hh,h₂⟩ := change_volume B reflect reflect_twice
  let e := (g.trans h).trans (MeasurableEquiv.addLeft (B.symm c))
  refine ⟨e,(measurePreserving_add_left volume (B.symm c)).comp (hh.comp hg),?_⟩
  intro x y u v hy hz hv
  apply B.injective
  change B (B.symm c + h (g (x,u))) = _
  rw [map_add,B.apply_symm_apply,h₂,h₁]
  apply Prod.ext
  · funext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · change 0+u = A y 0
      linarith
    · change -2+(u-A x 1) = A y 1
      linarith
  · exact hv.symm

abbrev Patch := {e : State ≃ᵐ State // MeasurePreserving e volume volume}

namespace Fan

theorem turn_patch (a b c : Form) :
    ∃ e : Patch, ∀ {F : Fan} {x y : Plane} {u : ℝ}, F.Regular x u → F.Turn x u y →
      F.Face x a → F.Face y b → F.Face (-x-y) c →
      e.val (x,u) = (y,F.gap b (-x-y)) := by
  by_cases h : Function.Bijective (coords a b c)
  · let A := LinearEquiv.ofBijective (coords a b c) h
    obtain ⟨e,hv,he⟩ := chart_volume A
    refine ⟨⟨e,hv⟩,?_⟩
    intro F x y u hr ht ha hb hc
    obtain ⟨_,_,_,_,hy,hz⟩ := turn_forms hr ht ha hb hc
    apply he
    · exact hy
    · change (c-a) y = u-2-(c-a) x
      rw [hz,sub_apply,sub_apply]
      ring
    · change F.gap b (-x-y) = 2 + (b-a) x
      rw [gap,hc.2,map_sub,map_neg,map_sub,map_neg,sub_apply]
      simp only [sub_apply] at hy hz
      linarith
  · refine ⟨⟨MeasurableEquiv.refl _,MeasurePreserving.id _⟩,?_⟩
    intro F x y u hr ht ha hb hc
    exact (h (chart_bijective hr ht ha hb hc)).elim

end Fan
end Wang.Perimeter
