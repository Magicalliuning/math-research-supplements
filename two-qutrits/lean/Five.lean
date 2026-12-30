import Glue
import Soundness
import CheckCaps5
import CheckInner5
open Zeta2
namespace Wave
open Edge SOS

theorem complete5 : Complete 4 sectors5 := by
  refine ⟨?_, sites5,guide5,passed5⟩
  intro B h
  simp [sectors5] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨rows50,hints50,tested50,valid50⟩
  · exact ⟨rows51,hints51,tested51,valid51⟩
  · exact ⟨rows52,hints52,tested52,valid52⟩
  · exact ⟨rows53,hints53,tested53,valid53⟩
  · exact ⟨rows54,hints54,tested54,valid54⟩
  · exact ⟨rows55,hints55,tested55,valid55⟩
  · exact ⟨rows56,hints56,tested56,valid56⟩
  · exact ⟨rows57,hints57,tested57,valid57⟩
  · exact ⟨rows58,hints58,tested58,valid58⟩

theorem sep5_endpoint : AllSep 5 t5 := sound5 complete5
theorem sep5 {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ t5) : AllSep 5 t :=
  sep_reduce ht hb (by linarith [t5_pos]) sep5_endpoint
theorem sep_iff5 (t : ℝ) (ht : 0 ≤ t) : AllSep 5 t ↔ t ≤ t5 :=
  ⟨fun H => (ppt_iff5 t ht).mp (allSep_ppt H), sep5 ht⟩
theorem appt_asep5 (t : ℝ) (ht : 0 ≤ t) : AllPPT 5 t ↔ AllSep 5 t :=
  (ppt_iff5 t ht).trans (sep_iff5 t ht).symm
theorem direct5 (P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) (hp : P.IsHermitian)
    (he : P * P = P) (hr : P.rank = 5) : Zeta2.Sep (1 + t5 • P) :=
  sep5_endpoint P hp he hr
end Wave
#print Wave.direct5
#print axioms Wave.direct5
#print axioms Wave.sep5_endpoint
#print axioms Wave.sep_iff5
#print axioms Wave.appt_asep5
