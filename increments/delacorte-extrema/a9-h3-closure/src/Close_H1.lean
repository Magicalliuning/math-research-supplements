import Cert_H1_c0_S2
import Cert_H1_c1_S2
import Cert_H1_c2_S2
import Cert_H1_c3_S2
import Cert_H1_c4_S2
import Cert_H1_c5_S2

/-! Complete Lean 4.33.1 proof of the 6 remaining subcases for 60=(0,0), 72=(0,8), 80=(0,1).
Matches verbatim `H1` of `oeis-a261177.R1.H1.R1.H4.R2.H1.R1.H3.R1.H1.R1`.
Zero `sorry`, zero `native_decide`, standard axioms only. -/
namespace OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H1_R1_H1
open NinePriceLedger

def Target : Prop :=
  let I := Fin (9*9)
  let S := Fin 9 × Fin 9
  let score (q : I ≃ S) := OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val+1)
  ∀ q : I ≃ S, q 59 = (0,0) → q 71 = (0,8) → q 79 = (0,1) →
    q 35 = (8,0) → (q 23 = (2,0) ∨ q 23 = (6,0)) →
    ((q 29 = (7,8) ∧ q 39 = (8,7) ∧ q 47 = (8,8)) ∨
     (q 29 = (7,8) ∧ q 39 = (8,8) ∧ q 47 = (8,7)) ∨
     (q 29 = (8,7) ∧ q 39 = (7,8) ∧ q 47 = (8,8))) →
    score q ≤ 298864

theorem proved : Target := by
  intro q h59 h71 h79 h35 h23 htrio
  change siteScore q ≤ 298864
  rcases h23 with h23 | h23
  · rcases htrio with ⟨h29, h39, h47⟩ | ⟨h29, h39, h47⟩ | ⟨h29, h39, h47⟩
    · exact Pack2D.H1_c0.cap q h23 h29 h35 h39 h47 h59 h71 h79
    · exact Pack2D.H1_c1.cap q h23 h29 h35 h39 h47 h59 h71 h79
    · exact Pack2D.H1_c2.cap q h23 h29 h35 h39 h47 h59 h71 h79
  · rcases htrio with ⟨h29, h39, h47⟩ | ⟨h29, h39, h47⟩ | ⟨h29, h39, h47⟩
    · exact Pack2D.H1_c3.cap q h23 h29 h35 h39 h47 h59 h71 h79
    · exact Pack2D.H1_c4.cap q h23 h29 h35 h39 h47 h59 h71 h79
    · exact Pack2D.H1_c5.cap q h23 h29 h35 h39 h47 h59 h71 h79

end OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H1_R1_H1
#print axioms OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H1_R1_H1.proved
