import RowFormula

/-!
# A finite same-data test in the small joint window
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
Inspired by the same-information test in SevenProbe, an application
experiment prompted by OpenAI's Synthetic Arithmetic Cohomology I.
No protocol entropy is substituted for stabilizer purity.
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit
namespace QuquintCoarse

def values (a : ℤ) (x : F2) : ℤ :=
  let y : Fin 5 → Fin 5 → ℤ :=
    ![![a,0,0,0,0], ![0,2,6,5,4], ![0,5,5,3,4], ![0,4,2,5,4], ![0,3,3,2,6]]
  y (x 0) (x 1)

def normI (z : F2 → ℤ) := ∑ x, z x ^ 2
def colI (z : F2 → ℤ) (u : F2) := ∑ x, z (x+u) ^ 2 * z x ^ 2
def rectI (z : F2 → ℤ) (u w : F2) :=
  ∑ x, z (x+w+u) * z (x+w) * (z (x+u) * z x)
def energyI (z : F2 → ℤ) := ∑ u ∈ S, ∑ w ∈ S, rectI z u w ^ 2
def windowI (z : F2 → ℤ) :=
  (26*colI z 0 - 2*291^2)^2 + ∑ u ∈ S, (26*colI z u - 291^2)^2
def axes := S.filter (fun x => x 0 = 0 ∨ x 1 = 0)
lemma sizeAxes : axes.card = 8 := by decide
lemma sameSite : ∀ x, values 4 x ^ 2 = values (-4) x ^ 2 := by decide +kernel
lemma sameEdge : ∀ u ∈ axes, ∀ x, values 4 (x+u) * values 4 x =
    values (-4) (x+u) * values (-4) x := by decide +kernel
lemma normA : normI (values 4) = 291 := by decide +kernel
lemma normB : normI (values (-4)) = 291 := by decide +kernel
lemma windowA : windowI (values 4) = 165040280 := by decide +kernel
lemma colA : colI (values 4) 0 = 6663 := by decide +kernel
lemma energyA : energyI (values 4) = 855145484 := by decide +kernel
lemma energyB : energyI (values (-4)) = 583869772 := by decide +kernel

end QuquintCoarse
