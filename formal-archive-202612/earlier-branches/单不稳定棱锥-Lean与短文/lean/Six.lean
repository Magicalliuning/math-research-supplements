import Finish
import Cert

namespace Pyramid.Kernel
open Real
def nullLine : Line := ⟨0,0,le_rfl⟩

/-- A normalized real chain. Step hypotheses impose only ordered angles,
the half-turn limit and the one-third cosine cutoff. -/
inductive Prefix : ℕ → ℝ → Line → Prop
| start : Prefix 0 0 nullLine
| add {n : ℕ} {x y : ℝ} {F : Line} (h : Prefix n x F)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π)
    (hc : 1/3 ≤ cos (y-x)) :
    Prefix (n+1) y (nextLine F (cos (y-x)) (sin (y-x)/cos (y-x)) (cos x) (cos y)
      (by linarith) (div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith)) (by linarith)))

def Covered (bs : List Ray) (n : ℕ) (rows : List Row) : Prop :=
  ∀ t F, Prefix n t F → Tracked bs rows t F

theorem start_covered (a : Ray) (bs : List Ray) (mesh : Mesh a bs) :
    Covered bs 0 [some (0,0)] := by
  intro t F h
  cases h
  have hb : 0 < bs.length := by
    by_contra! hl
    have he : bs.length=0 := by omega
    have := mesh.span
    rw [he,Nat.cast_zero,zero_mul] at this
    linarith [pi_pos]
  refine ⟨0,some (0,0),hb,⟨by simp,by simpa using delta_pos.le⟩,rfl,?_⟩
  simp [Bounds,nullLine,Line.atZ]

theorem advance (a : Ray) (bs : List Ray) (mesh : Mesh a bs)
    (old out : List Row) (first : Bool) (n : ℕ)
    (hf : first = true → n = 0)
    (hv : layerOK first (a::bs) old out = true)
    (h : Covered bs n old) : Covered bs (n+1) out := by
  intro t G hg
  cases hg with
  | @add _ x y F pref hx hxy hy hc =>
    have hfirst : first = true → x = 0 := by
      intro hh
      have hz := hf hh
      subst n
      cases pref
      rfl
    exact layer_sound a bs mesh old out first hv x t F (h _ _ pref) hfirst
      hx hxy hy hc _ _

private theorem six_general (g : List Ray) (l1 l2 l3 l4 l5 l6 : List Row)
    (hg : raysOK g 1 0 1 = true)
    (h1 : layerOK true g [some (0,0)] l1 = true)
    (h2 : layerOK false g l1 l2 = true) (h3 : layerOK false g l2 l3 = true)
    (h4 : layerOK false g l3 l4 = true) (h5 : layerOK false g l4 l5 = true)
    (h6 : layerOK false g l5 l6 = true) (ht : terminalOK g l6 = true)
    (t : ℝ) (F : Line) (hp : Prefix 6 t F) (hz : 1/3 ≤ -cos t) :
    F.atZ (-cos t) + 3*(-cos t)^2*sin t ≤ -(1/20) := by
  cases g with
  | nil => simp [raysOK] at hg
  | cons a bs =>
    have hm := mesh_of_check a bs hg
    have s0 := start_covered a bs hm
    have s1 := advance a bs hm _ _ _ 0 (by simp) h1 s0
    have s2 := advance a bs hm _ _ _ 1 (by simp) h2 s1
    have s3 := advance a bs hm _ _ _ 2 (by simp) h3 s2
    have s4 := advance a bs hm _ _ _ 3 (by simp) h4 s3
    have s5 := advance a bs hm _ _ _ 4 (by simp) h5 s4
    have s6 := advance a bs hm _ _ _ 5 (by simp) h6 s5
    have ht' : 0 ≤ t ∧ t ≤ π := by
      cases hp with
      | add _ hx hxy hy _ => exact ⟨hx.trans hxy,hy⟩
    exact finish a bs hm _ ht _ _ (s6 _ _ hp) ht'.1 ht'.2 hz

/-- Unconditional six-step bound. The finite certificates are discharged here. -/
theorem six_real (t : ℝ) (F : Line) (hp : Prefix 6 t F) (hz : 1/3 ≤ -cos t) :
    F.atZ (-cos t) + 3*(-cos t)^2*sin t ≤ -(1/20) :=
  six_general angles layer1 layer2 layer3 layer4 layer5 layer6
    all_rays first_row row2 row3 row4 row5 row6 last_test t F hp hz

#print axioms start_covered
#print axioms advance
#print axioms six_real
end Pyramid.Kernel
