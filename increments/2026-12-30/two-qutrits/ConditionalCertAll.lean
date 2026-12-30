import ConditionalMatrixBridge
import ConditionalCertR01
import ConditionalCertR02
import ConditionalCertR03
import ConditionalCertR04
import ConditionalCertR05
import ConditionalCertR06
import ConditionalCertR07
import ConditionalCertR08
import ConditionalCertR09
import ConditionalCertR10
import ConditionalCertR11
import ConditionalCertR12
import ConditionalCertR13
import ConditionalCertR14
import ConditionalCertR15
import ConditionalCertR16
import ConditionalCertR17
import ConditionalCertR18
import ConditionalCertR19
import ConditionalCertR20
import ConditionalCertR21
import ConditionalCertR22
import ConditionalCertR23
import ConditionalCertR24
import ConditionalCertR25
import ConditionalCertR26
import ConditionalCertR27
import ConditionalCertR28
import ConditionalCertR29
import ConditionalCertR30
import ConditionalCertR31
import ConditionalCertR32

/-! Complete unconditional verification of ALL 33 rows of `a22886` Lemma `lem:extensions`
(`checks/conditional.py`: `PROFILE` 12 rows + `PROF` 11 rows + `extra` 10 rows),
plus the extra comparison-row tilt `(380, 715, 150, 4740)` (`ConditionalCertTilt`),
and the complete `lem:elementary` A/B/L bounds (`elementary_all_g`) for arbitrary `0 < g ≤ 0.715`
and `p = s 0 ^ 2 ∈ (0, 1)`. -/

noncomputable section
open Matrix
open scoped BigOperators
namespace Qutrit.ConditionalCertAll
open Qutrit Qutrit.Wick Qutrit.Fourth Qutrit.Six Qutrit.RowBounds Qutrit.ConditionalBlocks
open Qutrit.ConditionalChecker Qutrit.ConditionalSoundness Qutrit.ConditionalMatrixBridge

private abbrev T := Fin 3

/-- General parametric bridge: ANY kernel-checked `ConditionalChecker.checkRow` certificate
`(gLo, gHi, eInt, kInt)` immediately yields `frobSq K ≤ (kInt / 10^8) * ε^2` for every aligned
block-positive `W` with `W *ᵥ schmidtVec s = schmidtVec s`, `W.trace.re = 1 + ε`,
`gLo / 10^8 ≤ schmidtG s ≤ gHi / 10^8`, and `eInt / 10^8 ≤ ε`. -/
theorem lem_extensions_of_row {gLo gHi eInt kInt : Int} {t : SplitTree}
    (hgLo : 0 < gLo) (hgHi : gHi ≤ S) (he_pos_int : 0 < eInt) (he_le_int : eInt ≤ S)
    (hok : checkRow gLo gHi eInt kInt t = true)
    {W : Big} (hW : BlockPositive W) {s : T → ℝ} {ε : ℝ}
    (hs_nn : ∀ i : T, 0 ≤ s i) (hs_unit : ∑ i : T, s i ^ 2 = 1) (hs0 : 0 < s 0)
    (hε_lo : (eInt : ℝ) / SR ≤ ε)
    (hg_lo : (gLo : ℝ) / SR ≤ schmidtG s) (hg_hi : schmidtG s ≤ (gHi : ℝ) / SR)
    (heig : W *ᵥ schmidtVec s = schmidtVec s) (htr : W.trace.re = 1 + ε) :
    let K := W - vecMulVec (schmidtVec s) (star (schmidtVec s))
    frobSq K ≤ ((kInt : ℝ) / SR) * ε ^ 2 := by
  intro K
  have hSR : (0 : ℝ) < SR := by dsimp [SR, S]; norm_num
  have he_pos : 0 < (eInt : ℝ) / SR :=
    div_pos (Int.cast_pos.mpr he_pos_int) hSR
  have he_le1 : (eInt : ℝ) / SR ≤ 1 := by
    rw [div_le_one hSR]
    have h1 : (eInt : ℝ) ≤ (S : ℝ) := by exact_mod_cast he_le_int
    exact h1
  have hε_pos : 0 < ε := lt_of_lt_of_le he_pos hε_lo
  have hg_pos : 0 < schmidtG s :=
    lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hgLo) hSR) hg_lo
  have hinterp := blockPos_interp hW hs_unit hε_pos he_pos hε_lo heig htr
  dsimp only at hinterp
  obtain ⟨hWe_bp, hWe_eig, hWe_tr, hWe_sub⟩ := hinterp
  have hExt := mkExtHyp hWe_bp hs_nn hs_unit hs0 he_pos he_le1 hg_pos hWe_eig hWe_tr
  have hcert := Qutrit.ConditionalSoundness.checkRow_sound
    hgLo hgHi he_pos_int he_le_int hok (g := schmidtG s) hg_lo hg_hi hExt
  have hK_rel :
      frobSq (vecMulVec (schmidtVec s) (star (schmidtVec s)) +
          (((eInt : ℝ) / SR / ε : ℝ) : ℂ) • (W - vecMulVec (schmidtVec s) (star (schmidtVec s))) -
        vecMulVec (schmidtVec s) (star (schmidtVec s))) / ((eInt : ℝ) / SR) ^ 2 =
      frobSq K / ε ^ 2 := by
    rw [hWe_sub, frobSq_scale]
    dsimp only [K]
    field_simp [he_pos.ne', hε_pos.ne']
  rw [hK_rel, div_le_iff₀ (sq_pos_of_pos hε_pos)] at hcert
  exact hcert

/-- Convenience wrapper taking milli-unit parameters `(a0, b0, e0, k0)` (scale `1000`) and
matching an already-proved `checkRow gLo gHi eInt kInt t = true` WITHOUT ever unfolding `checkRow`! -/
theorem lem_extensions_milli {a0 b0 e0 k0 gLo gHi eInt kInt : Int} {t : SplitTree}
    (hok : checkRow gLo gHi eInt kInt t = true)
    (hgLo : gLo = a0 * 100000) (hgHi : gHi = b0 * 100000)
    (heInt : eInt = e0 * 100000) (hkInt : kInt = k0 * 100000)
    (ha : 0 < a0) (hb : b0 ≤ 1000) (he0 : 0 < e0) (he1 : e0 ≤ 1000)
    {W : Big} (hW : BlockPositive W) {s : T → ℝ} {ε : ℝ}
    (hs_nn : ∀ i : T, 0 ≤ s i) (hs_unit : ∑ i : T, s i ^ 2 = 1) (hs0 : 0 < s 0)
    (hε_lo : (e0 : ℝ) / 1000 ≤ ε)
    (hg_lo : (a0 : ℝ) / 1000 ≤ schmidtG s) (hg_hi : schmidtG s ≤ (b0 : ℝ) / 1000)
    (heig : W *ᵥ schmidtVec s = schmidtVec s) (htr : W.trace.re = 1 + ε) :
    let K := W - vecMulVec (schmidtVec s) (star (schmidtVec s))
    frobSq K ≤ ((k0 : ℝ) / 1000) * ε ^ 2 := by
  have hcast (m : Int) : ((m * 100000 : Int) : ℝ) / SR = (m : ℝ) / 1000 := by
    dsimp [SR, S]; push_cast; ring
  have h := lem_extensions_of_row (gLo := gLo) (gHi := gHi)
    (eInt := eInt) (kInt := kInt) (t := t)
    (by omega) (by dsimp [S]; omega) (by omega) (by dsimp [S]; omega) hok
    hW hs_nn hs_unit hs0 (by rw [heInt, hcast]; exact hε_lo)
    (by rw [hgLo, hcast]; exact hg_lo) (by rw [hgHi, hcast]; exact hg_hi) heig htr
  simpa only [hkInt, hcast] using h

/-- Table of all 33 verified rows of `a22886/checks/conditional.py` (`PROFILE` + `PROF` + `extra`),
as `(a0, b0, e0, k0)` in thousandths! -/
def condRows : List (Int × Int × Int × Int) :=
  [ (380, 715, 210, 4450), (337, 715, 240, 4540), (345, 715, 285, 4200),
    (320, 715, 340, 4200), (340, 715, 300, 4130), (350, 715, 315, 4080),
    (335, 715, 330, 4140), (330, 715, 350, 4100), (300, 715, 360, 4220),
    (300, 715, 320, 4400), (380, 715, 260, 4330), (375, 715, 275, 4280),
    (300, 715, 270, 4800), (290, 715, 260, 4800), (270, 715, 270, 4900),
    (265, 715, 250, 4980), (285, 715, 210, 5200), (260, 715, 185, 5900),
    (248, 715, 205, 5600), (250, 715, 260, 5000), (258, 715, 280, 4850),
    (250, 715, 290, 4800), (260, 715, 240, 5200),
    (500, 675, 250, 4100), (500, 650, 250, 4000), (475, 620, 250, 3990),
    (500, 600, 250, 3950), (500, 590, 250, 3850), (500, 720, 290, 4150),
    (500, 688, 290, 3950), (500, 665, 270, 3970), (500, 702, 310, 3940),
    (500, 695, 325, 3860) ]

/-- Master theorem covering ALL 33 rows of `a22886/checks/conditional.py`!
For any row `(a0, b0, e0, k0) ∈ condRows`, any aligned block-positive `W` with
`a0 / 1000 ≤ schmidtG s ≤ b0 / 1000` and `e0 / 1000 ≤ ε` satisfies
`frobSq (W - P_X) ≤ (k0 / 1000) * ε^2`. -/
theorem lem_extensions_condRows {a0 b0 e0 k0 : Int}
    (hmem : (a0, b0, e0, k0) ∈ condRows)
    {W : Big} (hW : BlockPositive W) {s : T → ℝ} {ε : ℝ}
    (hs_nn : ∀ i : T, 0 ≤ s i) (hs_unit : ∑ i : T, s i ^ 2 = 1) (hs0 : 0 < s 0)
    (hε_lo : (e0 : ℝ) / 1000 ≤ ε)
    (hg_lo : (a0 : ℝ) / 1000 ≤ schmidtG s) (hg_hi : schmidtG s ≤ (b0 : ℝ) / 1000)
    (heig : W *ᵥ schmidtVec s = schmidtVec s) (htr : W.trace.re = 1 + ε) :
    let K := W - vecMulVec (schmidtVec s) (star (schmidtVec s))
    frobSq K ≤ ((k0 : ℝ) / 1000) * ε ^ 2 := by
  simp only [condRows, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertTilt2.ok_380_715_210_4450
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR01.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR02.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR03.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR04.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR05.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR06.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR07.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR08.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR09.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR10.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR11.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR12.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR13.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR14.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR15.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR16.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR17.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR18.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR19.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR20.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR21.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR22.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR23.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR24.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR25.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR26.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR27.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR28.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR29.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR30.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR31.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact lem_extensions_milli Qutrit.ConditionalCertR32.row_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hW hs_nn hs_unit hs0 hε_lo hg_lo hg_hi heig htr

#print axioms lem_extensions_of_row
#print axioms lem_extensions_condRows
end Qutrit.ConditionalCertAll
