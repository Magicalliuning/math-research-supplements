import RootCube
import AtSite

namespace HalfRuns
namespace Tune
open Grow

def cubeRoot : ℕ := 573*(1+3^6+(3^6)^2)

theorem edge18 : AtSite 18 ((cubeRoot+3^18)^2) := by
  refine ⟨mirror_iff.mpr ?_,by decide⟩
  intro i hi
  interval_cases i <;> decide

theorem edge17 : MirrorDigits 19 ((cubeRoot+3^17)^2) := by
  apply mirror_iff.mpr
  intro i hi
  interval_cases i <;> decide

/-- An exact three-block suffix of the root (18 trits) can wait until
the very next square trit for the first 2. Losing one of those root trits
allows all 19 square trits to be legal. Both are actual windows. -/
theorem cube_sharp (N : ℕ) :
    (∃ h x y : ℕ, N≤h ∧ Strong h x y ∧
      x ≡ cubeRoot [MOD 3^18] ∧ ¬x ≡ cubeRoot [MOD 3^19] ∧ AtSite 18 (x^2)) ∧
    (∃ h x y : ℕ, N≤h ∧ Strong h x y ∧
      x ≡ cubeRoot [MOD 3^17] ∧ ¬x ≡ cubeRoot [MOD 3^18] ∧ MirrorDigits 19 (x^2)) := by
  have hi : Interior 30 (3^4) := in_1010 (by decide : 0<3^0)
  constructor
  · obtain ⟨h,x,y,hn,_,g,hx,_⟩ := strong_ends (by decide : 3 ∣ cubeRoot+3^18)
      (by decide) hi 19 N
    refine ⟨h,x,y,hn,g,?_,?_,edge18.pull (hx.pow 2)⟩
    · exact (hx.of_dvd (pow_dvd_pow 3 (by decide : 18≤19))).trans (by decide)
    · exact fun he => (by decide : ¬cubeRoot+3^18 ≡ cubeRoot [MOD 3^19]) (hx.symm.trans he)
  · obtain ⟨h,x,y,hn,_,g,hx,_⟩ := strong_ends (by decide : 3 ∣ cubeRoot+3^17)
      (by decide) hi 19 N
    refine ⟨h,x,y,hn,g,?_,?_,mirror_mod (hx.pow 2) edge17⟩
    · exact (hx.of_dvd (pow_dvd_pow 3 (by decide : 17≤19))).trans (by decide)
    · intro he
      exact (by decide : ¬cubeRoot+3^17 ≡ cubeRoot [MOD 3^18])
        ((hx.of_dvd (pow_dvd_pow 3 (by decide : 18≤19))).symm.trans he)

end Tune
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tune.edge18
#print axioms HalfRuns.Tune.edge17
#print axioms HalfRuns.Tune.cube_sharp
