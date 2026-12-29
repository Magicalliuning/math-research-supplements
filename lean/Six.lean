import Glue
import Identify

/-! Sharp separability threshold for the rank-six high eigenspace.
    The integer table was checked with 'decide +kernel' in Identify. -/
open Zeta2
namespace Wave
open Cube
theorem sep6_endpoint : AllSep 6 2 := end_six target_sep
theorem sep6 {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ 2) : AllSep 6 t :=
  sep_reduce ht hb (by norm_num) sep6_endpoint
theorem sep_iff6 (t : ℝ) (ht : 0 ≤ t) : AllSep 6 t ↔ t ≤ 2 :=
  ⟨fun H => (ppt_iff6 t ht).mp (allSep_ppt H), sep6 ht⟩
theorem appt_asep6 (t : ℝ) (ht : 0 ≤ t) : AllPPT 6 t ↔ AllSep 6 t :=
  (ppt_iff6 t ht).trans (sep_iff6 t ht).symm
theorem direct6 (P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) (hp : P.IsHermitian)
    (he : P * P = P) (hr : P.rank = 6) : Zeta2.Sep (1 + (2:ℝ) • P) :=
  sep6_endpoint P hp he hr
end Wave
#print Wave.AllSep
#print Wave.AllPPT
#print axioms Wave.direct6
#print axioms Wave.sep6_endpoint
#print axioms Wave.sep_iff6
#print axioms Wave.appt_asep6

