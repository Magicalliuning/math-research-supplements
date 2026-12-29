import Mathlib
import OMAStatements.S_oeis_a261177
import DelacorteSymmetry
import DelacorteS2Bridge
import CornerLocks_10_13
import Cert_n11_L60_corners_S2
import Cert_n11_L60_adj_S1

/-!
# Formal Stage-2 Unique Diagonal-Corner Lock for `a(11) ≤ 1101739` (`OEIS A261177`)

Liuning Peng (`@Magicalliuning`), AI-assisted. Apache-2.0.

Combines our parametric pure-`Init` Stage-1/Stage-2 engine (`DelacorteS2Core` / `DelacorteS2Check` /
`DelacorteS2Bridge`) with `CornerLocks_10_13.a11_le_of_corner_frame` to prove directly against
the upstream `OMA.S_oeis_a261177.a 11` / `OMA.S_oeis_a261177.val 11` specification:

**Theorem (`a11_le_of_unique_diagonal_frame`)**:
To prove `OMA.S_oeis_a261177.a 11 ≤ 1101739`, it suffices to check ONLY `11×11` bijections `q`
satisfying (up to `D_4` dihedral symmetry):
1. `q 119 = (0, 0)` (label `120` in corner `(0, 0)`),
2. **`q 59 = (10, 10)`** (label `60` **UNIQUELY** in the diagonally opposite corner `(10, 10)`!),
3. `isCornerOrAdj 11 (q 89) ∧ isCornerOrAdj 11 (q 83) ∧ isCornerOrAdj 11 (q 107)`
   (labels `{90, 84, 108}` all within Manhattan distance `≤ 1` of a corner).

Two new exact-integer certificates drive this collapse:
- `Cert_n11_L60_corners_S2`: Stage-2 kills `120 @ (0, 0)` with `60` non-corner (`bound = 1101735.651`, integer cap `1101738 < 1101740`).
- `Cert_n11_L60_adj_S1`: Stage-1 kills `120 @ (0, 0)` with `60 @ (0, 10)` adjacent corner (`bound = 1100812.214`, integer cap `1100838 < 1101740`).

Together this collapses the ordered 2-label placement space `(120, 60)` by the full **`14,520×`**
to a SINGLE unique diagonal frame, and collapses the 5-label placement space `(120, 60, 90, 84, 108)`
by **> 3.3 × 10^7×** (`2.38 × 10^10 → ≤ 720` placements).

Zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

namespace A11TwoCornerLock

open Finset DelacorteS2Any DelacorteS2Bridge CornerLocks10_13

private theorem hphi_11 :
    ∀ d : Fin (11 * 11 / 2 + 1),
      nthD Cert_n11_L60_corners_S2.phiL d.val 0 = (Nat.totient d.val : ℤ) := by
  decide +kernel

private theorem hw_11 :
    ∀ i : Fin (11 * 11),
      nthD Cert_n11_L60_corners_S2.wL i.val 0 =
      ∑ d ∈ Finset.range (11 * 11 / 2 + 1),
        if 1 < (11 * 11) / d ∧ d ∣ i.val + 1 then (d.totient : ℤ) * ((11 * 11 / d : ℕ) : ℤ) else 0 := by
  decide +kernel

private theorem n11_forb60_len : Cert_n11_L60_corners_S2.forbMs.length = 121 := by rfl

private theorem n11_forb60_others :
    (List.range 121).all (fun j => j == 59 || nthD Cert_n11_L60_corners_S2.forbMs j 0 == 0) = true := by
  rfl

private theorem n11_forb60_noncorner :
    ∀ s : Fin 11 × Fin 11,
      s ≠ (⟨0, by decide⟩, ⟨10, by decide⟩) →
      s ≠ (⟨10, by decide⟩, ⟨0, by decide⟩) →
      s ≠ (⟨10, by decide⟩, ⟨10, by decide⟩) →
      (nthD Cert_n11_L60_corners_S2.forbMs 59 0).testBit (11 * s.1.val + s.2.val) = false := by
  decide +kernel

/-- Stage-2 elimination of all `11×11` squares with `120 @ (0, 0)` and `60` not in any other corner. -/
theorem a11_kill_L60_noncorner (q : Fin 121 ≃ Fin 11 × Fin 11)
    (h120 : q ⟨119, by decide⟩ = (⟨0, by decide⟩, ⟨0, by decide⟩))
    (hA : q ⟨59, by decide⟩ ≠ (⟨0, by decide⟩, ⟨10, by decide⟩))
    (hB : q ⟨59, by decide⟩ ≠ (⟨10, by decide⟩, ⟨0, by decide⟩))
    (hC : q ⟨59, by decide⟩ ≠ (⟨10, by decide⟩, ⟨10, by decide⟩)) :
    OMA.S_oeis_a261177.val 11 (fun s => (q.symm s).val + 1) ≤ 1101739 := by
  have hob : ObeysPins Cert_n11_L60_corners_S2.pins (toBijN 11 q).f := by
    intro p hp
    simp only [Cert_n11_L60_corners_S2.pins, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    have := toBijN_apply 11 q ⟨119, by decide⟩
    rw [h120] at this
    simpa using this
  have hforb : AvoidsForb Cert_n11_L60_corners_S2.forbMs (toBijN 11 q).f := by
    intro i
    by_cases hilt : i < 121
    · by_cases hi59 : i = 59
      · subst hi59
        rw [toBijN_apply 11 q ⟨59, by decide⟩]
        exact n11_forb60_noncorner _ hA hB hC
      · have hall := List.all_eq_true.mp n11_forb60_others i (List.mem_range.mpr hilt)
        have hneb : (i == 59) = false := beq_false_of_ne hi59
        rw [hneb, Bool.false_or] at hall
        have h0 : nthD Cert_n11_L60_corners_S2.forbMs i 0 = 0 := eq_of_beq hall
        rw [h0, Nat.zero_testBit]
    · have h0 : nthD Cert_n11_L60_corners_S2.forbMs i 0 = 0 :=
        nthD_out_of_bounds _ i 0 (by rw [n11_forb60_len]; omega)
      rw [h0, Nat.zero_testBit]
  have hlt := Cert_n11_L60_corners_S2.kill (toBijN 11 q) hob hforb
  have heq := four_val_eq_scoreLHS 11 (by decide)
    Cert_n11_L60_corners_S2.phiL Cert_n11_L60_corners_S2.wL hphi_11 hw_11 q
  change scoreLHS 11 Cert_n11_L60_corners_S2.phiL Cert_n11_L60_corners_S2.wL (toBijN 11 q).f <
    4 * (1101739 + 1) at hlt
  omega

private theorem n11_adj_phi_eq : Cert_n11_L60_adj_S1.phiL = Cert_n11_L60_corners_S2.phiL := by rfl
private theorem n11_adj_w_eq : Cert_n11_L60_adj_S1.wL = Cert_n11_L60_corners_S2.wL := by rfl
private theorem n11_adj_forb_len : Cert_n11_L60_adj_S1.forbMs.length = 121 := by rfl
private theorem n11_adj_forb_zeros :
    (List.range 121).all (fun j => nthD Cert_n11_L60_adj_S1.forbMs j 0 == 0) = true := by rfl

/-- Stage-1 elimination of adjacent-corner placement `(120 @ (0, 0), 60 @ (0, 10))`. -/
theorem a11_kill_L60_adj (q : Fin 121 ≃ Fin 11 × Fin 11)
    (h120 : q ⟨119, by decide⟩ = (⟨0, by decide⟩, ⟨0, by decide⟩))
    (h60 : q ⟨59, by decide⟩ = (⟨0, by decide⟩, ⟨10, by decide⟩)) :
    OMA.S_oeis_a261177.val 11 (fun s => (q.symm s).val + 1) ≤ 1101739 := by
  have hob : ObeysPins Cert_n11_L60_adj_S1.pins (toBijN 11 q).f := by
    intro p hp
    simp only [Cert_n11_L60_adj_S1.pins, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have := toBijN_apply 11 q ⟨59, by decide⟩; rw [h60] at this; simpa using this
    · have := toBijN_apply 11 q ⟨119, by decide⟩; rw [h120] at this; simpa using this
  have hforb : AvoidsForb Cert_n11_L60_adj_S1.forbMs (toBijN 11 q).f := by
    intro i
    by_cases hilt : i < 121
    · have h0 : nthD Cert_n11_L60_adj_S1.forbMs i 0 = 0 :=
        eq_of_beq (List.all_eq_true.mp n11_adj_forb_zeros i (List.mem_range.mpr hilt))
      rw [h0, Nat.zero_testBit]
    · have h0 : nthD Cert_n11_L60_adj_S1.forbMs i 0 = 0 :=
        nthD_out_of_bounds _ i 0 (by rw [n11_adj_forb_len]; omega)
      rw [h0, Nat.zero_testBit]
  have hlt := Cert_n11_L60_adj_S1.kill (toBijN 11 q) hob hforb
  have heq := four_val_eq_scoreLHS 11 (by decide)
    Cert_n11_L60_corners_S2.phiL Cert_n11_L60_corners_S2.wL hphi_11 hw_11 q
  rw [← n11_adj_phi_eq, ← n11_adj_w_eq] at heq
  change scoreLHS 11 Cert_n11_L60_adj_S1.phiL Cert_n11_L60_adj_S1.wL (toBijN 11 q).f <
    4 * (1101739 + 1) at hlt
  omega

/-- Master unique diagonal-corner + corner-neighborhood reduction for `a(11) ≤ 1101739`. -/
theorem a11_le_of_unique_diagonal_frame
    (hcore : ∀ q : Fin 121 ≃ Fin 11 × Fin 11,
      q ⟨119, by decide⟩ = (⟨0, by decide⟩, ⟨0, by decide⟩) →
      q ⟨59, by decide⟩ = (⟨10, by decide⟩, ⟨10, by decide⟩) →
      isCornerOrAdj 11 (q ⟨89, by decide⟩) →
      isCornerOrAdj 11 (q ⟨83, by decide⟩) →
      isCornerOrAdj 11 (q ⟨107, by decide⟩) →
      OMA.S_oeis_a261177.val 11 (fun s => (q.symm s).val + 1) ≤ 1101739) :
    OMA.S_oeis_a261177.a 11 ≤ 1101739 := by
  refine a11_le_of_corner_frame fun q h120 _h60cadj h90 h84 h108 => ?_
  by_cases h60 : q ⟨59, by decide⟩ = (⟨0, by decide⟩, ⟨10, by decide⟩) ∨
        q ⟨59, by decide⟩ = (⟨10, by decide⟩, ⟨0, by decide⟩) ∨
        q ⟨59, by decide⟩ = (⟨10, by decide⟩, ⟨10, by decide⟩)
  · rcases h60 with hA | hB | hC
    · exact a11_kill_L60_adj q h120 hA
    · let sw : Equiv.Perm (Fin 11 × Fin 11) := Equiv.prodComm (Fin 11) (Fin 11)
      let q' : Fin 121 ≃ Fin 11 × Fin 11 := q.trans sw
      have hiso : ∀ s t : Fin 11 × Fin 11,
          (((sw.symm s).1.val : Int) - (sw.symm t).1.val) ^ 2 +
          (((sw.symm s).2.val : Int) - (sw.symm t).2.val) ^ 2 =
          ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2 := by
        intro s t; dsimp [sw]; ring
      have hveq : OMA.S_oeis_a261177.val 11 (fun s => (q'.symm s).val + 1) =
          OMA.S_oeis_a261177.val 11 (fun s => (q.symm s).val + 1) :=
        DelacorteSymmetry.val_spatial_isometry sw.symm hiso (fun s => (q.symm s).val + 1)
      rw [← hveq]
      exact a11_kill_L60_adj q'
        (by dsimp only [q', Equiv.trans_apply]; rw [h120]; rfl)
        (by dsimp only [q', Equiv.trans_apply]; rw [hB]; rfl)
    · exact hcore q h120 hC h90 h84 h108
  · push Not at h60
    exact a11_kill_L60_noncorner q h120 h60.1 h60.2.1 h60.2.2

end A11TwoCornerLock
