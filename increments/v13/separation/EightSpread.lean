import Spread0
import Spread1
import Spread2
import Spread3
import Spread4
import Spread5

/-! Ordered separation for a true solid with an arbitrary number of vertices. -/
open V13.Orbit
noncomputable section
namespace V13.Separation

theorem noSevenSample (Y : Fin 7 → E) : ¬Sample Y (1/1000) := by
  intro s
  obtain ⟨k,f,_,q⟩ := encodes (D:=1000) (by decide) (by norm_num) s
  fin_cases k
  · exact Spread0.reject _ q
  · exact Spread1.reject _ q
  · exact Spread2.reject _ q
  · exact Spread3.reject _ q
  · exact Spread4.reject _ q
  · exact Spread5.reject _ q

theorem eight {ι : Type} [Fintype ι] {v : ι → E} {r : ι}
    (h : Shape v) (mono : monoAt (hull v) (v r)) :
    ∃ f : Fin 8 → ι, f 0 = r ∧ follows (spoke v) f (1/1000*‖spoke v r‖) ∧
      grows (spoke v) f (1/1000*‖spoke v r‖) ∧
      ∀ i j, i ≠ j → 1/1000*‖spoke v r‖ < ‖v (f i)-v (f j)‖ :=
  separated (m:=6) h mono (by norm_num) noSevenSample

end V13.Separation
#check V13.Separation.eight
#print axioms V13.Separation.noSevenSample
#print axioms V13.Separation.eight
