import YangMillsStarReflection

namespace YangMillsNativeReflection
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsStarSource YangMillsStarCover MeasureTheory
noncomputable section
variable {l : ℕ+} {g : GaugeGroup}

def site (a : Axis) (x : Site l) : Site l := Function.update x a (-x a)

def edge (a : Axis) (e : Edge l) : Edge l :=
  (if e.2 = a then site a e.1 - Pi.single a 1 else site a e.1, e.2)

theorem parity_site (a : Axis) (hl : 2 ∣ l.val) (x : Site l) : parity hl (site a x) = parity hl x := by
  have negTwo : ∀ a : ZMod 2, -a = a := by decide
  funext i
  by_cases h : i=a
  · subst i
    simp only [site, parity, Function.update_self,map_neg,negTwo]
  · simp [site,parity,Function.update_of_ne h]

/-- Time links rebase by minus one when their orientation is reversed. -/
theorem reflection_chosen (a : Axis) (hl : 2 ∣ l.val) (e : Edge l) : chosen hl (edge a e) ↔ chosen hl e := by
  obtain ⟨x,i⟩ := e
  by_cases hi : i=a
  · subst i
    let y : Site l := site a x - Pi.single a 1
    have h := parity_step hl y a
    have hy : y + Pi.single a 1 = site a x := sub_add_cancel .. 
    rw [hy,parity_site] at h
    have s := straight (parity hl y) a
    rw [← h] at s
    simpa [edge,chosen,y,eq_comm] using s.symm
  · simp [chosen,edge,hi,parity_site]

def retained (hl : 2 ∣ l.val) (U : Configuration g l) (e : Retained hl) := U e.val

def reflect (a : Axis) (U : Configuration g l) (e : Edge l) :=
  if e.2 = a then (U (edge a e))⁻¹ else U (edge a e)

def reflectRetained (a : Axis) (hl : 2 ∣ l.val) (v : Retained hl → g.image) (e : Retained hl) :=
  let j : Retained hl := ⟨edge a e.val, fun h => e.property ((reflection_chosen a hl e.val).mp h)⟩
  if e.val.2 = a then (v j)⁻¹ else v j

theorem reflection_equivariant (a : Axis) (hl : 2 ∣ l.val) (U : Configuration g l) :
    retained hl (reflect a U) = reflectRetained a hl (retained hl U) := rfl

/-- The actual OS pairing of any retained observable equals its original-law
pairing after pullback. A positive-half observable remains on that half. -/
theorem pairing_preserved (a : Axis) (hl : 2 ∣ l.val) (μ : Measure (Configuration g l))
    (F : (Retained hl → g.image) → ℂ)
    (hm : AEStronglyMeasurable (fun v => ((starRingEnd ℂ) (F (reflectRetained a hl v)) * F v).re)
      (μ.map (retained hl))) :
    (∫ v, ((starRingEnd ℂ) (F (reflectRetained a hl v)) * F v).re ∂μ.map (retained hl)) =
      ∫ U, ((starRingEnd ℂ) (F (retained hl (reflect a U))) * F (retained hl U)).re ∂μ := by
  have m : Measurable (retained (g := g) hl) := measurable_pi_lambda _ (fun e => measurable_pi_apply e.val)
  rw [integral_map m.aemeasurable hm]
  rfl

theorem native_time_pairing (hl : 2 ∣ l.val) (μ : Measure (Configuration g l))
    (F : (Retained hl → g.image) → ℂ)
    (hm : AEStronglyMeasurable (fun v => ((starRingEnd ℂ) (F (reflectRetained timeAxis hl v)) * F v).re)
      (μ.map (retained hl))) :
    (∫ v, ((starRingEnd ℂ) (F (reflectRetained timeAxis hl v)) * F v).re ∂μ.map (retained hl)) =
      ∫ U, ((starRingEnd ℂ) (F (retained hl (reflect timeAxis U))) * F (retained hl U)).re ∂μ :=
  pairing_preserved timeAxis hl μ F hm

end
end YangMillsNativeReflection
