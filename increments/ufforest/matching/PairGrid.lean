import QuarticTest
import Triangle
/-!
Nine weighted evaluations for unrestricted variation of two distinct
nonloop edges, with a fixed background and two fixed marks.
Liuning Peng, with OpenAI Codex (GPT-6). See also I. O. Bado's
half-line discriminant and the earlier 19 labelled probe comparison.
-/
namespace ForestStability
open SimpleGraph ForestStability.Interval
variable {W : Type} [Fintype W] [DecidableEq W]

lemma gapLine (w : Sym2 W → ℝ) (e f g : Sym2 W) (ng : ¬ g.IsDiag) :
    ∃ a b c : ℝ, ∀ x : ℝ, gap (Function.update w g x) e f = a*x^2+b*x+c := by
  let z := fun Q => wZ (Function.update w g 0) Q
  let r := fun Q => wZ (Function.update w g 1) Q - z Q
  refine ⟨r {e}*r {f}-r ∅*r {e,f},
    r {e}*z {f}+z {e}*r {f}-r ∅*z {e,f}-z ∅*r {e,f},z {e}*z {f}-z ∅*z {e,f},?_⟩
  intro x
  unfold gap
  rw [affine w g ng {e},affine w g ng {f},affine w g ng ∅,affine w g ng {e,f}]
  dsimp only [r,z]
  ring

theorem gridComparison (w : Sym2 W → ℝ) (e f g h : Sym2 W)
    (ng : ¬g.IsDiag) (nh : ¬h.IsDiag) (ne : g ≠ h) :
    GridTest (fun x y => gap (two w g h x y) e f) ↔
    ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → 0 ≤ gap (two w g h x y) e f := by
  apply grid_iff
  constructor
  · intro y
    obtain ⟨a,b,c,t⟩ := gapLine (Function.update w h y) e f g ng
    refine ⟨a,b,c,?_⟩
    intro x
    change gap (two w g h x y) e f = _
    rw [two,Function.update_comm ne]
    exact t x
  intro x
  exact gapLine (Function.update w g x) e f h nh

end ForestStability
