import YangMillsStarSource

namespace YangMillsStarReflection
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsStarSource YangMillsStarCover MeasureTheory
noncomputable section
variable {l : ℕ+} {g : GaugeGroup}

def site (x : Site l) : Site l := Function.update x 0 (-x 0)

def edge (e : Edge l) : Edge l :=
  (if e.2 = 0 then site e.1 - Pi.single (0 : Axis) 1 else site e.1, e.2)

theorem parity_site (hl : 2 ∣ l.val) (x : Site l) : parity hl (site x) = parity hl x := by
  have negTwo : ∀ a : ZMod 2, -a = a := by decide
  funext i
  by_cases h : i=0
  · subst i
    simp only [site, parity, Function.update_self,map_neg,negTwo]
  · simp [site,parity,Function.update_of_ne h]

/-- Time links rebase by minus one when their orientation is reversed. -/
theorem reflection_chosen (hl : 2 ∣ l.val) (e : Edge l) : chosen hl (edge e) ↔ chosen hl e := by
  obtain ⟨x,i⟩ := e
  by_cases hi : i=0
  · subst i
    let y : Site l := site x - Pi.single (0 : Axis) 1
    have h := parity_step hl y 0
    have hy : y + Pi.single 0 1 = site x := sub_add_cancel .. 
    rw [hy,parity_site] at h
    have s := straight (parity hl y) 0
    rw [← h] at s
    simpa [edge,chosen,y,eq_comm] using s.symm
  · simp [chosen,edge,hi,parity_site]

theorem two_translation (hl : 2 ∣ l.val) (x : Site l) (i j : Axis) :
    chosen hl (x+Pi.single i 1+Pi.single i 1,j) ↔ chosen hl (x,j) := by
  have cube : ∀ (a : Parity) (k : Axis), a+Pi.single k 1+Pi.single k 1 = a := by decide
  simp only [chosen,parity_step,cube]

def retained (hl : 2 ∣ l.val) (U : Configuration g l) (e : Retained hl) := U e.val

def reflect (U : Configuration g l) (e : Edge l) :=
  if e.2 = 0 then (U (edge e))⁻¹ else U (edge e)

def reflectRetained (hl : 2 ∣ l.val) (v : Retained hl → g.image) (e : Retained hl) :=
  let j : Retained hl := ⟨edge e.val, fun h => e.property ((reflection_chosen hl e.val).mp h)⟩
  if e.val.2 = 0 then (v j)⁻¹ else v j

theorem reflection_equivariant (hl : 2 ∣ l.val) (U : Configuration g l) :
    retained hl (reflect U) = reflectRetained hl (retained hl U) := rfl

/-- The actual OS pairing of any retained observable equals its original-law
pairing after pullback. A positive-half observable remains on that half. -/
theorem pairing_preserved (hl : 2 ∣ l.val) (μ : Measure (Configuration g l))
    (F : (Retained hl → g.image) → ℂ)
    (hm : AEStronglyMeasurable (fun v => ((starRingEnd ℂ) (F (reflectRetained hl v)) * F v).re)
      (μ.map (retained hl))) :
    (∫ v, ((starRingEnd ℂ) (F (reflectRetained hl v)) * F v).re ∂μ.map (retained hl)) =
      ∫ U, ((starRingEnd ℂ) (F (retained hl (reflect U))) * F (retained hl U)).re ∂μ := by
  have m : Measurable (retained (g := g) hl) := measurable_pi_lambda _ (fun e => measurable_pi_apply e.val)
  rw [integral_map m.aemeasurable hm]
  rfl

end
end YangMillsStarReflection
