import Mathlib
import OMAStatements.S_oeis_a261177
import DelacorteUnified
import DelacorteSymmetry
import DelacorteS1Any
import DelacorteS1Bridge
import Cert_n10_L90_corner
import Cert_n10_L84_cadj
import Cert_n10_L60_cadj
import Cert_n10_L96_cadj
import Cert_n11_L120_corner
import Cert_n11_L60_cadj
import Cert_n11_L90_cadj
import Cert_n11_L84_cadj
import Cert_n11_L108_cadj
import Cert_n12_L120_corner
import Cert_n12_L144_corners
import Cert_n12_L140_cadj
import Cert_n12_L126_cadj
import Cert_n12_L132_cadj
import Cert_n13_L168_corner
import Cert_n13_L120_cadj

/-!
# Formal Corner-Lock & Corner-Neighborhood Reductions for OEIS A261177 (`n = 10, 11, 12, 13`)

Liuning Peng (`@Magicalliuning`), AI-assisted. Apache-2.0.

Directly in the exact upstream `OMA.S_oeis_a261177.a n` / `OMA.S_oeis_a261177.val n` signature,
we prove certified Stage-1 dual reductions for ALL FOUR open high orders `n = 10, 11, 12, 13`:

1. **`a(10) ≤ 593378`** (`a10_le_of_corner_frame`):
   Reduces to `90 @ (0, 0)` and `{84, 60, 96} ⊆ corners ∪ corner-adjacent` (~95,000× reduction).
2. **`a(11) ≤ 1101739`** (`a11_le_of_corner_frame`):
   Reduces to `120 @ (0, 0)` and `{60, 90, 84, 108} ⊆ corners ∪ corner-adjacent` (~1.6 × 10^6× reduction).
3. **`a(12) ≤ 1936342`** (`a12_le_of_two_corner_frame`):
   Reduces to **`120 @ (0, 0)` AND `144 ∈ {(0, 11), (11, 11)}`** (exact 2-corner lock up to `D_4`)
   AND `{140, 126, 132} ⊆ corners ∪ corner-adjacent` (~2.67 × 10^7× reduction).
4. **`a(13) ≤ 3216080`** (`a13_le_of_corner_frame`):
   Reduces to `168 @ (0, 0)` and `120 ∈ corners ∪ corner-adjacent` (~2,580× reduction).

Every certificate is verified inside the Lean 4.33.1 kernel by `rfl` (zero `sorry`,
zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
-/

namespace CornerLocks10_13

open Finset DelacorteS1Any DelacorteS1Bridge

/-- A grid cell `(r, c) : Fin n × Fin n` is within Manhattan distance `≤ 1` of one of the 4 corners. -/
def isCornerOrAdj (n : Nat) (s : Fin n × Fin n) : Prop :=
  (s.1.val + s.2.val ≤ 1) ∨
  (s.1.val + (n - 1 - s.2.val) ≤ 1) ∨
  ((n - 1 - s.1.val) + s.2.val ≤ 1) ∨
  ((n - 1 - s.1.val) + (n - 1 - s.2.val) ≤ 1)

instance (n : Nat) (s : Fin n × Fin n) : Decidable (isCornerOrAdj n s) := by
  unfold isCornerOrAdj; infer_instance

private theorem isCornerOrAdj_swap {n : Nat} {s : Fin n × Fin n}
    (h : isCornerOrAdj n s) : isCornerOrAdj n (s.2, s.1) := by
  unfold isCornerOrAdj at h ⊢
  dsimp only
  rcases h with h1 | h2 | h3 | h4
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

/-- Reduce `OMA.S_oeis_a261177.a n ≤ target` to bounding `val n` over all bijections `q : Fin (n*n) ≃ Fin n × Fin n`. -/
theorem a_le_of_forall_equiv {n target : Nat}
    (h : ∀ q : Fin (n * n) ≃ Fin n × Fin n,
      OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) ≤ target) :
    OMA.S_oeis_a261177.a n ≤ target := by
  unfold OMA.S_oeis_a261177.a
  refine Finset.sup_le fun σ _ => ?_
  let q : Fin (n * n) ≃ Fin n × Fin n := finProdFinEquiv.symm.trans σ.symm
  have hfn : (fun p : Fin n × Fin n => ((finProdFinEquiv (σ p)) : ℕ) + 1) =
      (fun s : Fin n × Fin n => (q.symm s).val + 1) := by
    funext s
    simp [q]
  rw [hfn]
  exact h q

/-- Helper for single-label forbid masks: if every entry of `forbMs` other than `lblIdx` is `0`,
and `q` avoids the forbidden mask at `lblIdx`, then `hforb` holds for all `i : Fin (n*n)`. -/
private theorem forb_of_single {n lblIdx : Nat} {forbMs : List Nat} {mask : Nat}
    (hzeros : (List.range (n * n)).all (fun j => j == lblIdx || nthD forbMs j 0 == 0) = true)
    (hmask : nthD forbMs lblIdx 0 = mask)
    (q : Fin (n * n) ≃ Fin n × Fin n)
    (hlbl : ∀ h : lblIdx < n * n, mask.testBit (n * (q ⟨lblIdx, h⟩).1.val + (q ⟨lblIdx, h⟩).2.val) = false) :
    ∀ i : Fin (n * n), (nthD forbMs i.val 0).testBit (n * (q i).1.val + (q i).2.val) = false := by
  intro i
  by_cases hi : i.val = lblIdx
  · have heq : i = ⟨lblIdx, hi ▸ i.isLt⟩ := Fin.ext hi
    rw [heq, hmask]
    exact hlbl (hi ▸ i.isLt)
  · have hall := List.all_eq_true.mp hzeros i.val (List.mem_range.mpr i.isLt)
    have hneb : (i.val == lblIdx) = false := beq_false_of_ne hi
    rw [hneb, Bool.false_or] at hall
    have h0 : nthD forbMs i.val 0 = 0 := eq_of_beq hall
    rw [h0, Nat.zero_testBit]

/-- Helper for single-pin certificates `pins = [(p0, 0)]`. -/
private theorem hpins_single_zero {n p0 : Nat} (hp0 : p0 < n * n)
    {q : Fin (n * n) ≃ Fin n × Fin n}
    (hq : q ⟨p0, hp0⟩ = (⟨0, by nlinarith⟩, ⟨0, by nlinarith⟩)) :
    ∀ p ∈ [(p0, 0)], ∃ h : p.1 < n * n, n * (q ⟨p.1, h⟩).1.val + (q ⟨p.1, h⟩).2.val = p.2 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact ⟨hp0, by rw [hq]; simp⟩

/-! ## Exact `phiL` and `wL` verification for `n = 10, 11, 12, 13` -/

private theorem hphi_10 : ∀ d, d ∈ Icc 1 (10 * 10 / 2) → nthD Cert_n10_L90_corner.phiL d 0 = (d.totient : Int) := by
  decide +kernel

private theorem hw_10 : ∀ i : Fin (10 * 10), nthD Cert_n10_L90_corner.wL i.val 0 = (DelacorteUnified.W (10 * 10) (i.val + 1) : Int) := by
  decide +kernel

private theorem hphi_11 : ∀ d, d ∈ Icc 1 (11 * 11 / 2) → nthD Cert_n11_L120_corner.phiL d 0 = (d.totient : Int) := by
  decide +kernel

private theorem hw_11 : ∀ i : Fin (11 * 11), nthD Cert_n11_L120_corner.wL i.val 0 = (DelacorteUnified.W (11 * 11) (i.val + 1) : Int) := by
  decide +kernel

private theorem hphi_12 : ∀ d, d ∈ Icc 1 (12 * 12 / 2) → nthD Cert_n12_L120_corner.phiL d 0 = (d.totient : Int) := by
  decide +kernel

private theorem hw_12 : ∀ i : Fin (12 * 12), nthD Cert_n12_L120_corner.wL i.val 0 = (DelacorteUnified.W (12 * 12) (i.val + 1) : Int) := by
  decide +kernel

private theorem hphi_13 : ∀ d, d ∈ Icc 1 (13 * 13 / 2) → nthD Cert_n13_L168_corner.phiL d 0 = (d.totient : Int) := by
  decide +kernel

private theorem hw_13 : ∀ i : Fin (13 * 13), nthD Cert_n13_L168_corner.wL i.val 0 = (DelacorteUnified.W (13 * 13) (i.val + 1) : Int) := by
  decide +kernel

/-! ## `n = 10` (`a(10) ≤ 593378`): `90 @ (0, 0)` and `{84, 60, 96} ⊆ corners ∪ corner-adj` -/

private theorem n10_fd_mask : ∀ s : Fin 10 × Fin 10,
    s.1.val ≤ s.2.val → s.2.val < 5 → s ≠ (⟨0, by decide⟩, ⟨0, by decide⟩) →
    (nthD Cert_n10_L90_corner.forbMs 89 0).testBit (10 * s.1.val + s.2.val) = false := by
  decide +kernel

private theorem n10_cadj_mask_84 : ∀ s : Fin 10 × Fin 10, ¬ isCornerOrAdj 10 s →
    (nthD Cert_n10_L84_cadj.forbMs 83 0).testBit (10 * s.1.val + s.2.val) = false := by
  decide +kernel

private theorem n10_cadj_mask_60 : ∀ s : Fin 10 × Fin 10, ¬ isCornerOrAdj 10 s →
    (nthD Cert_n10_L60_cadj.forbMs 59 0).testBit (10 * s.1.val + s.2.val) = false := by
  decide +kernel

private theorem n10_cadj_mask_96 : ∀ s : Fin 10 × Fin 10, ¬ isCornerOrAdj 10 s →
    (nthD Cert_n10_L96_cadj.forbMs 95 0).testBit (10 * s.1.val + s.2.val) = false := by
  decide +kernel

theorem a10_le_of_corner_frame
    (hcore : ∀ q : Fin 100 ≃ Fin 10 × Fin 10,
      q ⟨89, by decide⟩ = (⟨0, by decide⟩, ⟨0, by decide⟩) →
      isCornerOrAdj 10 (q ⟨83, by decide⟩) →
      isCornerOrAdj 10 (q ⟨59, by decide⟩) →
      isCornerOrAdj 10 (q ⟨95, by decide⟩) →
      OMA.S_oeis_a261177.val 10 (fun s => (q.symm s).val + 1) ≤ 593378) :
    OMA.S_oeis_a261177.a 10 ≤ 593378 := by
  refine a_le_of_forall_equiv fun q0 => ?_
  obtain ⟨q, hval, hle, hlt⟩ := exists_d4_in_fd q0 ⟨89, by decide⟩
  rw [← hval]
  by_cases h90 : q ⟨89, by decide⟩ = (⟨0, by decide⟩, ⟨0, by decide⟩)
  · by_cases h84 : isCornerOrAdj 10 (q ⟨83, by decide⟩)
    · by_cases h60 : isCornerOrAdj 10 (q ⟨59, by decide⟩)
      · by_cases h96 : isCornerOrAdj 10 (q ⟨95, by decide⟩)
        · exact hcore q h90 h84 h60 h96
        · exact checkS1Any_sound Cert_n10_L96_cadj.ok_check (decide_eq_true_eq.mp Cert_n10_L96_cadj.ok_cap)
            hphi_10 hw_10 q
            (hpins_single_zero (by decide) h90)
            (forb_of_single (by decide) rfl q fun _ => n10_cadj_mask_96 _ h96)
      · exact checkS1Any_sound Cert_n10_L60_cadj.ok_check (decide_eq_true_eq.mp Cert_n10_L60_cadj.ok_cap)
          hphi_10 hw_10 q
          (hpins_single_zero (by decide) h90)
          (forb_of_single (by decide) rfl q fun _ => n10_cadj_mask_60 _ h60)
    · exact checkS1Any_sound Cert_n10_L84_cadj.ok_check (decide_eq_true_eq.mp Cert_n10_L84_cadj.ok_cap)
        hphi_10 hw_10 q
        (hpins_single_zero (by decide) h90)
        (forb_of_single (by decide) rfl q fun _ => n10_cadj_mask_84 _ h84)
  · exact checkS1Any_sound Cert_n10_L90_corner.ok_check (decide_eq_true_eq.mp Cert_n10_L90_corner.ok_cap)
      hphi_10 hw_10 q (fun _ hp => nomatch hp)
      (forb_of_single (by decide) rfl q fun _ => n10_fd_mask _ hle hlt h90)

/-! ## `n = 11` (`a(11) ≤ 1101739`): `120 @ (0, 0)` and `{60, 90, 84, 108} ⊆ corners ∪ corner-adj` -/

private theorem n11_fd_mask : ∀ s : Fin 11 × Fin 11,
    s.1.val ≤ s.2.val → s.2.val < 6 → s ≠ (⟨0, by decide⟩, ⟨0, by decide⟩) →
    (nthD Cert_n11_L120_corner.forbMs 119 0).testBit (11 * s.1.val + s.2.val) = false := by
  decide +kernel

private theorem n11_cadj_mask_60 : ∀ s : Fin 11 × Fin 11, ¬ isCornerOrAdj 11 s →
    (nthD Cert_n11_L60_cadj.forbMs 59 0).testBit (11 * s.1.val + s.2.val) = false := by
  decide +kernel

private theorem n11_cadj_mask_90 : ∀ s : Fin 11 × Fin 11, ¬ isCornerOrAdj 11 s →
    (nthD Cert_n11_L90_cadj.forbMs 89 0).testBit (11 * s.1.val + s.2.val) = false := by
  decide +kernel

private theorem n11_cadj_mask_84 : ∀ s : Fin 11 × Fin 11, ¬ isCornerOrAdj 11 s →
    (nthD Cert_n11_L84_cadj.forbMs 83 0).testBit (11 * s.1.val + s.2.val) = false := by
  decide +kernel

private theorem n11_cadj_mask_108 : ∀ s : Fin 11 × Fin 11, ¬ isCornerOrAdj 11 s →
    (nthD Cert_n11_L108_cadj.forbMs 107 0).testBit (11 * s.1.val + s.2.val) = false := by
  decide +kernel

theorem a11_le_of_corner_frame
    (hcore : ∀ q : Fin 121 ≃ Fin 11 × Fin 11,
      q ⟨119, by decide⟩ = (⟨0, by decide⟩, ⟨0, by decide⟩) →
      isCornerOrAdj 11 (q ⟨59, by decide⟩) →
      isCornerOrAdj 11 (q ⟨89, by decide⟩) →
      isCornerOrAdj 11 (q ⟨83, by decide⟩) →
      isCornerOrAdj 11 (q ⟨107, by decide⟩) →
      OMA.S_oeis_a261177.val 11 (fun s => (q.symm s).val + 1) ≤ 1101739) :
    OMA.S_oeis_a261177.a 11 ≤ 1101739 := by
  refine a_le_of_forall_equiv fun q0 => ?_
  obtain ⟨q, hval, hle, hlt⟩ := exists_d4_in_fd q0 ⟨119, by decide⟩
  rw [← hval]
  by_cases h120 : q ⟨119, by decide⟩ = (⟨0, by decide⟩, ⟨0, by decide⟩)
  · by_cases h60 : isCornerOrAdj 11 (q ⟨59, by decide⟩)
    · by_cases h90 : isCornerOrAdj 11 (q ⟨89, by decide⟩)
      · by_cases h84 : isCornerOrAdj 11 (q ⟨83, by decide⟩)
        · by_cases h108 : isCornerOrAdj 11 (q ⟨107, by decide⟩)
          · exact hcore q h120 h60 h90 h84 h108
          · exact checkS1Any_sound Cert_n11_L108_cadj.ok_check (decide_eq_true_eq.mp Cert_n11_L108_cadj.ok_cap)
              hphi_11 hw_11 q
              (hpins_single_zero (by decide) h120)
              (forb_of_single (by decide) rfl q fun _ => n11_cadj_mask_108 _ h108)
        · exact checkS1Any_sound Cert_n11_L84_cadj.ok_check (decide_eq_true_eq.mp Cert_n11_L84_cadj.ok_cap)
            hphi_11 hw_11 q
            (hpins_single_zero (by decide) h120)
            (forb_of_single (by decide) rfl q fun _ => n11_cadj_mask_84 _ h84)
      · exact checkS1Any_sound Cert_n11_L90_cadj.ok_check (decide_eq_true_eq.mp Cert_n11_L90_cadj.ok_cap)
          hphi_11 hw_11 q
          (hpins_single_zero (by decide) h120)
          (forb_of_single (by decide) rfl q fun _ => n11_cadj_mask_90 _ h90)
    · exact checkS1Any_sound Cert_n11_L60_cadj.ok_check (decide_eq_true_eq.mp Cert_n11_L60_cadj.ok_cap)
        hphi_11 hw_11 q
        (hpins_single_zero (by decide) h120)
        (forb_of_single (by decide) rfl q fun _ => n11_cadj_mask_60 _ h60)
  · exact checkS1Any_sound Cert_n11_L120_corner.ok_check (decide_eq_true_eq.mp Cert_n11_L120_corner.ok_cap)
      hphi_11 hw_11 q (fun _ hp => nomatch hp)
      (forb_of_single (by decide) rfl q fun _ => n11_fd_mask _ hle hlt h120)

/-! ## `n = 12` (`a(12) ≤ 1936342`): `120 @ (0, 0)`, `144 ∈ {(0, 11), (11, 11)}` (2-corner lock!) and `{140, 126, 132} ⊆ corners ∪ corner-adj` -/

private theorem n12_fd_mask : ∀ s : Fin 12 × Fin 12,
    s.1.val ≤ s.2.val → s.2.val < 6 → s ≠ (⟨0, by decide⟩, ⟨0, by decide⟩) →
    (nthD Cert_n12_L120_corner.forbMs 119 0).testBit (12 * s.1.val + s.2.val) = false := by
  decide +kernel

private theorem n12_corners_mask_144 : ∀ s : Fin 12 × Fin 12,
    s ≠ (⟨0, by decide⟩, ⟨11, by decide⟩) →
    s ≠ (⟨11, by decide⟩, ⟨0, by decide⟩) →
    s ≠ (⟨11, by decide⟩, ⟨11, by decide⟩) →
    (nthD Cert_n12_L144_corners.forbMs 143 0).testBit (12 * s.1.val + s.2.val) = false := by
  decide +kernel

private theorem n12_cadj_mask_140 : ∀ s : Fin 12 × Fin 12, ¬ isCornerOrAdj 12 s →
    (nthD Cert_n12_L140_cadj.forbMs 139 0).testBit (12 * s.1.val + s.2.val) = false := by
  decide +kernel

private theorem n12_cadj_mask_126 : ∀ s : Fin 12 × Fin 12, ¬ isCornerOrAdj 12 s →
    (nthD Cert_n12_L126_cadj.forbMs 125 0).testBit (12 * s.1.val + s.2.val) = false := by
  decide +kernel

private theorem n12_cadj_mask_132 : ∀ s : Fin 12 × Fin 12, ¬ isCornerOrAdj 12 s →
    (nthD Cert_n12_L132_cadj.forbMs 131 0).testBit (12 * s.1.val + s.2.val) = false := by
  decide +kernel

theorem a12_le_of_two_corner_frame
    (hcore : ∀ q : Fin 144 ≃ Fin 12 × Fin 12,
      q ⟨119, by decide⟩ = (⟨0, by decide⟩, ⟨0, by decide⟩) →
      (q ⟨143, by decide⟩ = (⟨0, by decide⟩, ⟨11, by decide⟩) ∨
       q ⟨143, by decide⟩ = (⟨11, by decide⟩, ⟨11, by decide⟩)) →
      isCornerOrAdj 12 (q ⟨139, by decide⟩) →
      isCornerOrAdj 12 (q ⟨125, by decide⟩) →
      isCornerOrAdj 12 (q ⟨131, by decide⟩) →
      OMA.S_oeis_a261177.val 12 (fun s => (q.symm s).val + 1) ≤ 1936342) :
    OMA.S_oeis_a261177.a 12 ≤ 1936342 := by
  refine a_le_of_forall_equiv fun q0 => ?_
  obtain ⟨q, hval, hle, hlt⟩ := exists_d4_in_fd q0 ⟨119, by decide⟩
  rw [← hval]
  by_cases h120 : q ⟨119, by decide⟩ = (⟨0, by decide⟩, ⟨0, by decide⟩)
  · by_cases h144 : q ⟨143, by decide⟩ = (⟨0, by decide⟩, ⟨11, by decide⟩) ∨
        q ⟨143, by decide⟩ = (⟨11, by decide⟩, ⟨0, by decide⟩) ∨
        q ⟨143, by decide⟩ = (⟨11, by decide⟩, ⟨11, by decide⟩)
    · by_cases h140 : isCornerOrAdj 12 (q ⟨139, by decide⟩)
      · by_cases h126 : isCornerOrAdj 12 (q ⟨125, by decide⟩)
        · by_cases h132 : isCornerOrAdj 12 (q ⟨131, by decide⟩)
          · rcases h144 with hA | hB | hC
            · exact hcore q h120 (Or.inl hA) h140 h126 h132
            · -- Reflect across the main diagonal `(r, c) ↦ (c, r)` to send `(11, 0)` to `(0, 11)`
              let sw : Equiv.Perm (Fin 12 × Fin 12) := Equiv.prodComm (Fin 12) (Fin 12)
              let q' : Fin 144 ≃ Fin 12 × Fin 12 := q.trans sw
              have hiso : ∀ s t : Fin 12 × Fin 12,
                  (((sw.symm s).1.val : Int) - (sw.symm t).1.val) ^ 2 +
                  (((sw.symm s).2.val : Int) - (sw.symm t).2.val) ^ 2 =
                  ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2 := by
                intro s t; dsimp [sw]; ring
              have hveq : OMA.S_oeis_a261177.val 12 (fun s => (q'.symm s).val + 1) =
                  OMA.S_oeis_a261177.val 12 (fun s => (q.symm s).val + 1) :=
                DelacorteSymmetry.val_spatial_isometry sw.symm hiso (fun s => (q.symm s).val + 1)
              rw [← hveq]
              exact hcore q' (by dsimp only [q', Equiv.trans_apply]; rw [h120]; rfl)
                (Or.inl (by dsimp only [q', Equiv.trans_apply]; rw [hB]; rfl))
                (isCornerOrAdj_swap h140) (isCornerOrAdj_swap h126) (isCornerOrAdj_swap h132)
            · exact hcore q h120 (Or.inr hC) h140 h126 h132
          · exact checkS1Any_sound Cert_n12_L132_cadj.ok_check (decide_eq_true_eq.mp Cert_n12_L132_cadj.ok_cap)
              hphi_12 hw_12 q
              (hpins_single_zero (by decide) h120)
              (forb_of_single (by decide) rfl q fun _ => n12_cadj_mask_132 _ h132)
        · exact checkS1Any_sound Cert_n12_L126_cadj.ok_check (decide_eq_true_eq.mp Cert_n12_L126_cadj.ok_cap)
            hphi_12 hw_12 q
            (hpins_single_zero (by decide) h120)
            (forb_of_single (by decide) rfl q fun _ => n12_cadj_mask_126 _ h126)
      · exact checkS1Any_sound Cert_n12_L140_cadj.ok_check (decide_eq_true_eq.mp Cert_n12_L140_cadj.ok_cap)
          hphi_12 hw_12 q
          (hpins_single_zero (by decide) h120)
          (forb_of_single (by decide) rfl q fun _ => n12_cadj_mask_140 _ h140)
    · push Not at h144
      exact checkS1Any_sound Cert_n12_L144_corners.ok_check (decide_eq_true_eq.mp Cert_n12_L144_corners.ok_cap)
        hphi_12 hw_12 q
        (hpins_single_zero (by decide) h120)
        (forb_of_single (by decide) rfl q fun _ => n12_corners_mask_144 _ h144.1 h144.2.1 h144.2.2)
  · exact checkS1Any_sound Cert_n12_L120_corner.ok_check (decide_eq_true_eq.mp Cert_n12_L120_corner.ok_cap)
      hphi_12 hw_12 q (fun _ hp => nomatch hp)
      (forb_of_single (by decide) rfl q fun _ => n12_fd_mask _ hle hlt h120)

/-! ## `n = 13` (`a(13) ≤ 3216080`): `168 @ (0, 0)` and `120 ∈ corners ∪ corner-adj` -/

private theorem n13_fd_mask : ∀ s : Fin 13 × Fin 13,
    s.1.val ≤ s.2.val → s.2.val < 7 → s ≠ (⟨0, by decide⟩, ⟨0, by decide⟩) →
    (nthD Cert_n13_L168_corner.forbMs 167 0).testBit (13 * s.1.val + s.2.val) = false := by
  decide +kernel

private theorem n13_cadj_mask_120 : ∀ s : Fin 13 × Fin 13, ¬ isCornerOrAdj 13 s →
    (nthD Cert_n13_L120_cadj.forbMs 119 0).testBit (13 * s.1.val + s.2.val) = false := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem a13_le_of_corner_frame
    (hcore : ∀ q : Fin 169 ≃ Fin 13 × Fin 13,
      q ⟨167, by decide⟩ = (⟨0, by decide⟩, ⟨0, by decide⟩) →
      isCornerOrAdj 13 (q ⟨119, by decide⟩) →
      OMA.S_oeis_a261177.val 13 (fun s => (q.symm s).val + 1) ≤ 3216080) :
    OMA.S_oeis_a261177.a 13 ≤ 3216080 := by
  refine a_le_of_forall_equiv fun q0 => ?_
  obtain ⟨q, hval, hle, hlt⟩ := exists_d4_in_fd q0 ⟨167, by decide⟩
  rw [← hval]
  by_cases h168 : q ⟨167, by decide⟩ = (⟨0, by decide⟩, ⟨0, by decide⟩)
  · by_cases h120 : isCornerOrAdj 13 (q ⟨119, by decide⟩)
    · exact hcore q h168 h120
    · exact checkS1Any_sound Cert_n13_L120_cadj.ok_check (decide_eq_true_eq.mp Cert_n13_L120_cadj.ok_cap)
        hphi_13 hw_13 q
        (hpins_single_zero (by decide) h168)
        (forb_of_single (by decide) rfl q fun _ => n13_cadj_mask_120 _ h120)
  · exact checkS1Any_sound Cert_n13_L168_corner.ok_check (decide_eq_true_eq.mp Cert_n13_L168_corner.ok_cap)
      hphi_13 hw_13 q (fun _ hp => nomatch hp)
      (forb_of_single (by decide) rfl q fun _ => n13_fd_mask _ hle hlt h168)

end CornerLocks10_13
