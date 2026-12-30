import BernsteinBridgeCore
import BernsteinEntriesEq
import ConditionalBlocks
import Norm402All
import Norm368All

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-! Unconditional discharge of `Qutrit.ConditionalBlocks.NormCertHyp` (`a22886` Lemma
`lem:norm-cert`, `eq:norm-cert`) from our pure-kernel verified `Norm402All` (63 squares)
and `Norm368All` (115 squares) Bernstein-SDD certificates via `BernsteinBridgeCore` and
`BernsteinEntriesEq`.

Zero `sorry`, zero `native_decide`, standard 3 axioms `[propext, Classical.choice, Quot.sound]`. -/

namespace Qutrit.BernsteinBridge
open Qutrit Qutrit.Wick Qutrit.Fourth Qutrit.Six Qutrit.BernsteinCore Qutrit.BernsteinSoundness
  Qutrit.BernsteinPoly Qutrit.BernsteinEntriesEq
  Qutrit.ConditionalBlocks

private theorem deg402_s0 : entriesDegOK 0 2 Qutrit.Norm402.entries_s0 = true := Eq.refl _
private theorem deg402_s1 : entriesDegOK 2 0 Qutrit.Norm402.entries_s1 = true := Eq.refl _
private theorem deg402_s2 : entriesDegOK 2 2 Qutrit.Norm402.entries_s2 = true := Eq.refl _
private theorem deg402_s3 : entriesDegOK 4 4 Qutrit.Norm402.entries_s3 = true := Eq.refl _
private theorem deg402_s4 : entriesDegOK 4 5 Qutrit.Norm402.entries_s4 = true := Eq.refl _
private theorem deg402_s5 : entriesDegOK 5 4 Qutrit.Norm402.entries_s5 = true := Eq.refl _
private theorem deg402_s6 : entriesDegOK 8 8 Qutrit.Norm402.entries_s6 = true := Eq.refl _

private theorem deg368_s0 : entriesDegOK 0 2 Qutrit.Norm368.entries_s0 = true := Eq.refl _
private theorem deg368_s1 : entriesDegOK 2 0 Qutrit.Norm368.entries_s1 = true := Eq.refl _
private theorem deg368_s2 : entriesDegOK 2 2 Qutrit.Norm368.entries_s2 = true := Eq.refl _
private theorem deg368_s3 : entriesDegOK 4 4 Qutrit.Norm368.entries_s3 = true := Eq.refl _
private theorem deg368_s4 : entriesDegOK 4 5 Qutrit.Norm368.entries_s4 = true := Eq.refl _
private theorem deg368_s5 : entriesDegOK 5 4 Qutrit.Norm368.entries_s5 = true := Eq.refl _
private theorem deg368_s6 : entriesDegOK 8 8 Qutrit.Norm368.entries_s6 = true := Eq.refl _

/-- Unconditional `Norm402` bound: for `0.51 ≤ v^2 + w^2 ≤ 0.71`, `frobSq K ≤ 4.02 * (tr K)^2`. -/
theorem lem_norm402 {s : T → ℝ} {K : Big}
    (hs0 : s 0 = 1) (hw0 : 0 ≤ s 2) (hwv : s 2 ≤ s 1) (hv1 : s 1 ≤ 1)
    (hlo : 0.51 ≤ s 1 ^ 2 + s 2 ^ 2) (hhi : s 1 ^ 2 + s 2 ^ 2 ≤ 0.71)
    (hK : ConditionalAt s K) :
    frobSq K ≤ 4.02 * (K.trace.re) ^ 2 := by
  have hraw := cert_implies_norm_bound 402 51 71 Qutrit.Norm402.cells
    Qutrit.Norm402.entries_s0 Qutrit.Norm402.entries_s1 Qutrit.Norm402.entries_s2
    Qutrit.Norm402.entries_s3 Qutrit.Norm402.entries_s4 Qutrit.Norm402.entries_s5
    Qutrit.Norm402.entries_s6
    norm402_s0_eq deg402_s0 norm402_s1_eq deg402_s1 norm402_s2_eq deg402_s2
    norm402_s3_eq deg402_s3 norm402_s4_eq deg402_s4 norm402_s5_eq deg402_s5
    norm402_s6_eq deg402_s6
    Qutrit.Norm402.covers_grid Qutrit.Norm402.all_squares_ok
    hs0 hw0 hwv hv1 (by linarith) (by linarith) hK
  norm_num at hraw
  linarith

/-- Unconditional `Norm368` bound: for `0.71 ≤ v^2 + w^2 ≤ 2`, `frobSq K ≤ 3.68 * (tr K)^2`. -/
theorem lem_norm368 {s : T → ℝ} {K : Big}
    (hs0 : s 0 = 1) (hw0 : 0 ≤ s 2) (hwv : s 2 ≤ s 1) (hv1 : s 1 ≤ 1)
    (hlo : 0.71 ≤ s 1 ^ 2 + s 2 ^ 2)
    (hK : ConditionalAt s K) :
    frobSq K ≤ 3.68 * (K.trace.re) ^ 2 := by
  have hhi : s 1 ^ 2 + s 2 ^ 2 ≤ (200 : ℝ) / 100 := by
    have hv0 : 0 ≤ s 1 := le_trans hw0 hwv
    nlinarith
  have hraw := cert_implies_norm_bound 368 71 200 Qutrit.Norm368.cells
    Qutrit.Norm368.entries_s0 Qutrit.Norm368.entries_s1 Qutrit.Norm368.entries_s2
    Qutrit.Norm368.entries_s3 Qutrit.Norm368.entries_s4 Qutrit.Norm368.entries_s5
    Qutrit.Norm368.entries_s6
    norm368_s0_eq deg368_s0 norm368_s1_eq deg368_s1 norm368_s2_eq deg368_s2
    norm368_s3_eq deg368_s3 norm368_s4_eq deg368_s4 norm368_s5_eq deg368_s5
    norm368_s6_eq deg368_s6
    Qutrit.Norm368.covers_grid Qutrit.Norm368.all_squares_ok
    hs0 hw0 hwv hv1 (by linarith) hhi hK
  norm_num at hraw
  linarith

/-- **UNCONDITIONAL DISCHARGE OF `NormCertHyp`** (`a22886` Lemma `lem:norm-cert`)! -/
theorem lem_norm_cert : NormCertHyp := by
  intro s K hs0 hw0 hwv hv1 hK
  exact ⟨fun hlo => lem_norm368 hs0 hw0 hwv hv1 hlo hK,
         fun hlo hhi => lem_norm402 hs0 hw0 hwv hv1 hlo hhi hK⟩

#print axioms lem_norm402
#print axioms lem_norm368
#print axioms lem_norm_cert

end Qutrit.BernsteinBridge
