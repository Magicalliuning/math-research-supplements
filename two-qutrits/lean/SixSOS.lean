import CheckCaps6
import CheckInner6
import RigidSix
open Zeta2
namespace Wave
open Edge SOS

theorem complete6 : Complete 3 sectors6 := by
  refine ⟨?_, sites6,guide6,passed6⟩
  intro B h
  simp [sectors6] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨rows61,hints61,tested61,valid61⟩
  · exact ⟨rows62,hints62,tested62,valid62⟩
  · exact ⟨rows63,hints63,tested63,valid63⟩
  · exact ⟨rows64,hints64,tested64,valid64⟩

theorem sos_endpoint6 : AllSep 6 2 := sos_sound6 complete6

end Wave
#print axioms Wave.complete6
#print axioms Wave.sos_endpoint6
