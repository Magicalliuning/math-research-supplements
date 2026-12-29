import Glue
import Soundness
import CheckCaps4
import CheckInner4
open Zeta2
namespace Wave
open Edge SOS

theorem complete4 : Complete 5 sectors4 := by
  refine ⟨?_, sites4,guide4,passed4⟩
  intro B h
  simp [sectors4] at h
  rcases h with rfl|rfl
  · exact ⟨rows41,hints41,tested41,valid41⟩
  · exact ⟨rows42,hints42,tested42,valid42⟩

theorem sep4_endpoint : AllSep 4 t4 := sound4 complete4
theorem sep4 {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ t4) : AllSep 4 t :=
  sep_reduce ht hb (by linarith [t4_pos]) sep4_endpoint
theorem sep_iff4 (t : ℝ) (ht : 0 ≤ t) : AllSep 4 t ↔ t ≤ t4 :=
  ⟨fun H => (ppt_iff4 t ht).mp (allSep_ppt H), sep4 ht⟩
theorem appt_asep4 (t : ℝ) (ht : 0 ≤ t) : AllPPT 4 t ↔ AllSep 4 t :=
  (ppt_iff4 t ht).trans (sep_iff4 t ht).symm
theorem direct4 (P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) (hp : P.IsHermitian)
    (he : P * P = P) (hr : P.rank = 4) : Zeta2.Sep (1 + t4 • P) :=
  sep4_endpoint P hp he hr
end Wave
#print Wave.direct4
#print axioms Wave.direct4
#print axioms Wave.sep4_endpoint
#print axioms Wave.sep_iff4
#print axioms Wave.appt_asep4
