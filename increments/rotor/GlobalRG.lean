import RefinedGradient
import EdgeCut
import InverseSix

/-!
Energy comparison under arbitrary square dilation. Based on a draft
of Liuning Peng (@Magicalliuning) with Antigravity (Gemini), repaired
with OpenAI Codex (GPT-6). Apache-2.0.
-/
noncomputable section
namespace RotorLog
open Finset Real OMA.S_oeis_a402155
set_option maxHeartbeats 6400000
set_option maxRecDepth 4096

/-- **Main renormalization-group inequality** for Ho2ru's energy deficit:
for every `n ≥ 1`, `m ≥ 1`, and cutoff `K ≥ 4`,
  `deficit (m² n) / (m² n) ≤ deficit n / n + C_RG * (K² / n + n / K⁴ + √n / K²)`. -/
theorem deficit_renorm_le {n m K : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hK : 4 ≤ K) :
    deficit (m ^ 2 * n) / ((m ^ 2 * n : ℕ) : ℝ) ≤
      deficit n / (n : ℝ) +
      (10 ^ 16 : ℝ) * ((K : ℝ) ^ 2 / (n : ℝ) + (n : ℝ) / (K : ℝ) ^ 4 + Real.sqrt (n : ℝ) / (K : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hm2n_pos : (0 : ℝ) < (m : ℝ) ^ 2 * (n : ℝ) := by positivity
  -- Pick an optimal potential `u` for `n`
  obtain ⟨u, hbest⟩ := RotorDual.exists_best n
  obtain ⟨Ru0, hRu0⟩ := hbest.1
  let Ru : ℕ := max Ru0.toNat 2
  have hRu : RotorDual.InBox (Ru : ℤ) u := RotorDual.in_larger hRu0 (by dsimp [Ru]; omega)
  let Tc : ℕ := max (Ru + 4) (4 * K + 1000 * m * n + 10)
  let T : ℕ := m * (Tc + 1)
  have hT_big : 20480 * ((m ^ 2 * n : ℕ) : ℝ) ^ 2 / ((T : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 * (K : ℝ) ^ 2 := by
    have h1 : (1000 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ≤ (T : ℝ) + 1 := by
      have hZ : 1000 * m ^ 2 * n ≤ T + 1 := by
        dsimp [T, Tc]
        have : 1000 * m * n ≤ max (Ru + 4) (4 * K + 1000 * m * n + 10) + 1 := by omega
        nlinarith
      exact_mod_cast hZ
    have hsq : (1000000 : ℝ) * (m : ℝ) ^ 4 * (n : ℝ) ^ 2 ≤ ((T : ℝ) + 1) ^ 2 := by
      calc (1000000 : ℝ) * (m : ℝ) ^ 4 * (n : ℝ) ^ 2
          = ((1000 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ)) * ((1000 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ)) := by ring
        _ ≤ ((T : ℝ) + 1) * ((T : ℝ) + 1) := mul_le_mul h1 h1 (by positivity) (by positivity)
        _ = ((T : ℝ) + 1) ^ 2 := by ring
    have hnum : ((m ^ 2 * n : ℕ) : ℝ) ^ 2 = (m : ℝ) ^ 4 * (n : ℝ) ^ 2 := by push_cast; ring
    rw [hnum]
    calc 20480 * ((m : ℝ) ^ 4 * (n : ℝ) ^ 2) / ((T : ℝ) + 1) ^ 2
        ≤ 20480 * ((m : ℝ) ^ 4 * (n : ℝ) ^ 2) / (1000000 * (m : ℝ) ^ 4 * (n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = 20480 / 1000000 := by field_simp [hm_pos.ne', hn_pos.ne']
      _ ≤ (m : ℝ) ^ 2 * (K : ℝ) ^ 2 := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have hK4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
          have hmul := mul_le_mul hm1 (show (1:ℝ) ≤ K by linarith) zero_le_one hm_pos.le
          have hn : (1:ℝ) ≤ (m:ℝ)*K := by simpa using hmul
          nlinarith only [pow_le_pow_left₀ zero_le_one hn 2]
  let M : ℕ := m * K
  have hM1 : 1 ≤ M := by dsimp [M]; nlinarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let gdiff : Pt → ℝ := fun p => (m : ℝ) ^ 2 * Ginf p - refineR m Ginf p
  let w : Pt → ℝ := fun p => refineR m (fun q => (u q : ℝ)) p + (n : ℝ) * cutChi M p * gdiff p
  let r : Pt → ℝ := fun p => (u p : ℝ) - (n : ℝ) * Ginf p
  let errF : Pt → ℝ := fun p => (n : ℝ) * (1 - cutChi M p) * gdiff p
  have hw_decomp : ∀ p : Pt, w p - ((m ^ 2 * n : ℕ) : ℝ) * Ginf p = refineR m r p - errF p := by
    intro p; dsimp only [w, r, errF, gdiff]
    rw [refineR_sub, refineR_smul]; push_cast; ring
  have hw_off : ∀ p : Pt, p ∉ box T → w p = 0 := by
    intro p hp
    have hnotin_ref : p ∉ RotorDual.verts ((m : ℤ) * ((Ru : ℤ) + 1)) := by
      intro hm'; apply hp
      simp only [RotorDual.verts, box, mem_product, mem_Icc] at hm' ⊢
      have hRuTc : Ru + 1 ≤ Tc + 1 := by dsimp [Tc]; omega
      have hle : (m : ℤ) * ((Ru : ℤ) + 1) ≤ (T : ℤ) := by dsimp [T]; push_cast; nlinarith
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have href0 : refineR m (fun q => (u q : ℝ)) p = 0 := by
      rw [refineR_int]; exact refine_inBox hm (by dsimp [Ru]; omega) hRu p hnotin_ref
    have hcg0 : cutChi M p * gdiff p = 0 := by
      by_cases hpy : p.2 ≤ 0
      · have hG0 : Ginf p = 0 := Ginf_zero hpy
        have hrefG0 : refineR m Ginf p = 0 := by
          unfold refineR; dsimp only
          by_cases h0 : p.2 = 0
          · rw [h0, Int.zero_ediv, Int.zero_emod]
            simp [Ginf_zero (p := (p.1 / (m : ℤ), 0)) le_rfl, Ginf_zero (p := (p.1 / (m : ℤ) + 1, 0)) le_rfl]
          · have hy1 : p.2 / (m : ℤ) + 1 ≤ 0 := by
              have hdiv := Int.mul_ediv_add_emod p.2 (m : ℤ)
              have hj0 : 0 ≤ p.2 % (m : ℤ) := Int.emod_nonneg p.2 hmZ.ne'
              by_contra! hpos
              have hj := mul_nonneg hmZ.le (show 0 ≤ p.2 / (m:ℤ) by omega)
              omega
            simp [Ginf_zero (p := (p.1 / (m : ℤ), p.2 / (m : ℤ))) (by omega),
              Ginf_zero (p := (p.1 / (m : ℤ) + 1, p.2 / (m : ℤ))) (by omega),
              Ginf_zero (p := (p.1 / (m : ℤ), p.2 / (m : ℤ) + 1)) hy1,
              Ginf_zero (p := (p.1 / (m : ℤ) + 1, p.2 / (m : ℤ) + 1)) hy1]
        simp [gdiff, hG0, hrefG0]
      · have hbig : 2 * M ≤ rho p := by
          simp only [box, mem_product, mem_Icc] at hp
          have hT2M : 2 * M < T := by
            have htk : 2*K < Tc+1 := by unfold Tc;omega
            unfold M T
            rw [← mul_assoc,mul_comm 2 m,mul_assoc]
            exact Nat.mul_lt_mul_of_pos_left htk hm
          unfold rho
          by_contra hlt; apply hp
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        have hchi0 : cutChi M p = 0 := by unfold cutChi; rw [if_neg (by omega), if_pos hbig]
        rw [hchi0, zero_mul]
    dsimp only [w]; rw [href0, zero_add, mul_assoc, hcg0, mul_zero]
  have hup := deficit_upper_finite_box (N := m ^ 2 * n) (Rw := T) (T := T)
    (show 0 < m^2*n by positivity) (show 0 < T by unfold T; positivity) le_rfl hw_off
  have hcoarse_L2 : ∑ e ∈ edges (((Tc + 4 : ℕ) : ℤ) + 1), (rgrad r e) ^ 2 ≤ deficit n :=
    deficit_lower_coarse_box hbest hRu (by omega) (by dsimp [Tc]; omega)
  have hdef_up : deficit n ≤ 400 * (n : ℝ) := energyDeficit_sharp_upper hn
  have hdef_nn : 0 ≤ deficit n := (energyDeficit_two_sided hn).1
  -- Split `edges (T + 1)` into vertical (`hedges`) and horizontal (`vedges`)
  have hdisjT : Disjoint (hedges ((T : ℤ) + 1)) (vedges ((T : ℤ) + 1)) := by
    rw [Finset.disjoint_left]; intro ⟨b, x, y⟩ h1 h2
    have hb1 : b = true := (mem_singleton.mp (mem_product.mp h1).1)
    have hb2 : b = false := (mem_singleton.mp (mem_product.mp h2).1)
    rw [hb1] at hb2; exact Bool.noConfusion hb2
  have hdisjC : Disjoint (hedges (((Tc + 4 : ℕ) : ℤ) + 1)) (vedges (((Tc + 4 : ℕ) : ℤ) + 1)) := by
    rw [Finset.disjoint_left]; intro ⟨b, x, y⟩ h1 h2
    have hb1 : b = true := (mem_singleton.mp (mem_product.mp h1).1)
    have hb2 : b = false := (mem_singleton.mp (mem_product.mp h2).1)
    rw [hb1] at hb2; exact Bool.noConfusion hb2
  -- Common coarse cell quantities `Acell` and `Icell`
  let Acell : ℤ → ℤ → ℝ := fun x y =>
    if (K : ℤ) ≤ max |x| y then 4000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 else 0
  let Icell : ℤ → ℤ → ℝ := fun x y =>
    if max |x| y ≤ 2 * (K : ℤ) + 2 then 1 / 4 else 0
  have hAcell_nn : ∀ x y : ℤ, 0 ≤ Acell x y := fun x y => by
    dsimp [Acell]; split_ifs <;> positivity
  have hIcell_nn : ∀ x y : ℤ, 0 ≤ Icell x y := fun x y => by
    dsimp [Icell]; split_ifs <;> positivity
  -- Common coarse box `Bc := Ico (-(Tc + 2)) (Tc + 3) ×ˢ Ico 0 (Tc + 3)`
  let Ix : Finset ℤ := Ico (-((Tc : ℤ) + 2)) ((Tc : ℤ) + 3)
  let Iy : Finset ℤ := Ico (0 : ℤ) ((Tc : ℤ) + 3)
  have hIcell_sum : ∑ x ∈ Ix, ∑ y ∈ Iy, Icell x y ≤ 10 * (K : ℝ) ^ 2 := by
    let Bsmall : Finset Pt := Icc (-(2 * (K : ℤ) + 2)) (2 * (K : ℤ) + 2) ×ˢ Icc (0 : ℤ) (2 * (K : ℤ) + 2)
    rw [← Finset.sum_product']
    calc ∑ p ∈ Ix ×ˢ Iy, Icell p.1 p.2
        = ∑ p ∈ (Ix ×ˢ Iy).filter (fun p : Pt => max |p.1| p.2 ≤ 2 * (K : ℤ) + 2), (1 / 4 : ℝ) := by
          rw [Finset.sum_filter]
      _ ≤ ∑ _p ∈ Bsmall, (1 / 4 : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by norm_num
          intro ⟨x, y⟩ hp
          simp only [mem_filter, mem_product, mem_Ico, mem_Icc, Ix, Iy, Bsmall] at hp ⊢
          have hx : |x| ≤ 2 * (K : ℤ) + 2 := le_trans (le_max_left _ _) hp.2
          have hy : y ≤ 2 * (K : ℤ) + 2 := le_trans (le_max_right _ _) hp.2
          exact ⟨abs_le.mp hx, ⟨hp.1.2.1, hy⟩⟩
      _ = (Bsmall.card : ℝ) * (1 / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 10 * (K : ℝ) ^ 2 := by
          have hc : Bsmall.card = (4 * K + 5) * (2 * K + 3) := by
            simp only [Bsmall, Finset.card_product, Int.card_Icc]; congr 1 <;> omega
          rw [hc]; push_cast
          have hK4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
          nlinarith
  have hAcell_sq_sum : ∑ x ∈ Ix, ∑ y ∈ Iy, Acell x y ^ 2 ≤
      (16 * 10 ^ 14 : ℝ) * (n : ℝ) ^ 2 / (K : ℝ) ^ 4 := by
    have hpt : ∀ x ∈ Ix, ∀ y ∈ Iy, Acell x y ^ 2 =
        (16 * 10 ^ 12 : ℝ) * (n : ℝ) ^ 2 *
          (if (K : ℤ) ≤ max |x| y then (1 : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 6 else 0) := by
      intro x _ y _; dsimp only [Acell]; split_ifs <;> ring
    have hrew : ∑ x ∈ Ix, ∑ y ∈ Iy, Acell x y ^ 2 =
        (16 * 10 ^ 12 : ℝ) * (n : ℝ) ^ 2 *
          ∑ x ∈ Ix, ∑ y ∈ Iy, (if (K : ℤ) ≤ max |x| y then (1 : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 6 else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y hy => hpt x hx y hy
    rw [hrew]
    have htail := tail_inv6_sum hK ((Tc : ℤ) + 2) ((Tc : ℤ) + 3) ((Tc : ℤ) + 3)
    calc _ ≤ (16 * 10 ^ 12 : ℝ) * (n : ℝ) ^ 2 * (100 / (K : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (16 * 10 ^ 14 : ℝ) * (n : ℝ) ^ 2 / (K : ℝ) ^ 4 := by ring
  -- Helper: `rho` bounds from coarse cell `(x, y)`
  have hrho_inner : ∀ {x y i j : ℤ}, 0 ≤ y → 0 ≤ i → i ≤ (m : ℤ) → 0 ≤ j → j ≤ (m : ℤ) →
      max |x| y < (K : ℤ) → rho ((m : ℤ) * x + i, (m : ℤ) * y + j) ≤ M := by
    intro x y i j hy hi0 him hj0 hjm hlt
    have hx : |x| ≤ (K : ℤ) - 1 := by have := le_max_left |x| y; omega
    have hy' : y ≤ (K : ℤ) - 1 := by have := le_max_right |x| y; omega
    have h1 : |(m : ℤ) * x + i| ≤ (M : ℤ) := by
      have hxlo := (abs_le.mp hx).1
      have hxhi := (abs_le.mp hx).2
      rw [abs_le]; dsimp [M]; push_cast; exact ⟨by nlinarith, by nlinarith⟩
    have h2 : (m : ℤ) * y + j ≤ (M : ℤ) := by dsimp [M]; push_cast; nlinarith
    rw [← Int.natCast_natAbs] at h1
    unfold rho; apply max_le <;> omega
  have hrho_outer : ∀ {x y i j : ℤ}, 0 ≤ y → 0 ≤ i → i ≤ (m : ℤ) → 0 ≤ j → j ≤ (m : ℤ) →
      2 * (K : ℤ) + 3 ≤ max |x| y → 2 * M ≤ rho ((m : ℤ) * x + i, (m : ℤ) * y + j) := by
    intro x y i j hy hi0 him hj0 hjm hge
    unfold rho
    rcases le_total |x| y with h | h
    · rw [max_eq_right h] at hge
      have h2 : 2 * (M : ℤ) ≤ (m : ℤ) * y + j := by dsimp [M]; push_cast; nlinarith
      exact le_trans (by omega) (le_max_right _ _)
    · rw [max_eq_left h] at hge
      have h1 : 2 * (M : ℤ) ≤ |(m : ℤ) * x + i| := by
        dsimp [M]; push_cast
        rcases le_or_gt 0 x with hx | hx
        · rw [abs_of_nonneg hx] at hge
          rw [abs_of_nonneg (by nlinarith)]; nlinarith
        · rw [abs_of_neg hx] at hge
          rw [abs_of_nonpos (by nlinarith)]; nlinarith
      rw [← Int.natCast_natAbs] at h1
      exact le_trans (by omega) (le_max_left _ _)
  -- Coarse vertical and horizontal `r` energy sums
  have hcoarse_split : (∑ e ∈ hedges (((Tc + 4 : ℕ) : ℤ) + 1), (rgrad r e) ^ 2) +
      (∑ e ∈ vedges (((Tc + 4 : ℕ) : ℤ) + 1), (rgrad r e) ^ 2) ≤ deficit n := by
    rw [← Finset.sum_union hdisjC]; exact hcoarse_L2
  -- PART 1: Vertical fine edges `hedges (T + 1)`
  have hPartV : ∑ e ∈ hedges ((T : ℤ) + 1),
      ((phi (rgrad w e) - (rgrad w e) ^ 2) + (rgrad (fun p => w p - ((m ^ 2 * n : ℕ) : ℝ) * Ginf p) e) ^ 2) ≤
      (m : ℝ) ^ 2 * (∑ e ∈ hedges (((Tc + 4 : ℕ) : ℤ) + 1), (rgrad r e) ^ 2) +
      10 * (m : ℝ) ^ 2 * (K : ℝ) ^ 2 +
      (4 * 10 ^ 15 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (K : ℝ) ^ 4 +
      (10 ^ 10 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) / (K : ℝ) ^ 2 := by
    let Fv : ℤ → ℤ → ℝ := fun X Y =>
      (phi (w (X, Y + 1) - w (X, Y)) - (w (X, Y + 1) - w (X, Y)) ^ 2) +
      ((w (X, Y + 1) - ((m ^ 2 * n : ℕ) : ℝ) * Ginf (X, Y + 1)) -
       (w (X, Y) - ((m ^ 2 * n : ℕ) : ℝ) * Ginf (X, Y))) ^ 2
    have hFv_nn : ∀ X Y : ℤ, 0 ≤ Fv X Y := fun X Y =>
      add_nonneg (sub_nonneg.mpr (sq_le_phi _)) (sq_nonneg _)
    -- Embed `hedges (T + 1)` into `Ico (m * (-(Tc+2))) (m * (Tc+3)) × Ico (m * 0) (m * (Tc+3))`
    have hle_box : ∑ e ∈ hedges ((T : ℤ) + 1),
        ((phi (rgrad w e) - (rgrad w e) ^ 2) + (rgrad (fun p => w p - ((m ^ 2 * n : ℕ) : ℝ) * Ginf p) e) ^ 2) ≤
        ∑ X ∈ Ico ((m : ℤ) * (-((Tc : ℤ) + 2))) ((m : ℤ) * ((Tc : ℤ) + 3)),
          ∑ Y ∈ Ico ((m : ℤ) * 0) ((m : ℤ) * ((Tc : ℤ) + 3)), Fv X Y := by
      have hprod : ∑ e ∈ hedges ((T : ℤ) + 1),
          ((phi (rgrad w e) - (rgrad w e) ^ 2) + (rgrad (fun p => w p - ((m ^ 2 * n : ℕ) : ℝ) * Ginf p) e) ^ 2) =
          ∑ x ∈ Icc (-((T : ℤ) + 1)) ((T : ℤ)), ∑ y ∈ Icc (0 : ℤ) ((T : ℤ) + 1), Fv (x + 1) y := by
        simp only [hedges, Finset.sum_product, Finset.sum_singleton, rgrad, ↓reduceIte, Fv]
        congr 1; ext z; simp
      rw [hprod]
      have hshift : ∑ x ∈ Icc (-((T : ℤ) + 1)) (T : ℤ), ∑ y ∈ Icc (0 : ℤ) ((T : ℤ) + 1), Fv (x + 1) y =
          ∑ X ∈ Icc (-(T : ℤ)) ((T : ℤ) + 1), ∑ Y ∈ Icc (0 : ℤ) ((T : ℤ) + 1), Fv X Y := by
        refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
        · intro x hx; simp only [mem_Icc] at hx ⊢; omega
        · intro x₁ _ x₂ _ h; omega
        · intro X hX; refine ⟨X - 1, ?_, by omega⟩; simp only [mem_Icc] at hX ⊢; omega
        · intro x _; rfl
      rw [hshift]
      have hsubX : Icc (-(T : ℤ)) ((T : ℤ) + 1) ⊆ Ico ((m : ℤ) * (-((Tc : ℤ) + 2))) ((m : ℤ) * ((Tc : ℤ) + 3)) := by
        intro X hX; simp only [mem_Icc, mem_Ico] at hX ⊢; dsimp [T] at hX; push_cast at hX; exact ⟨by nlinarith, by nlinarith⟩
      have hsubY : Icc (0 : ℤ) ((T : ℤ) + 1) ⊆ Ico ((m : ℤ) * 0) ((m : ℤ) * ((Tc : ℤ) + 3)) := by
        intro Y hY; simp only [mem_Icc, mem_Ico] at hY ⊢; dsimp [T] at hY; push_cast at hY; exact ⟨by omega, by nlinarith⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsubX fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => hFv_nn _ _).trans ?_
      exact Finset.sum_le_sum fun X _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hsubY fun _ _ _ => hFv_nn _ _
    -- Pointwise unified bound on each `(x, i, y, j)`
    let drV : ℤ → ℤ → ℝ := fun x y => r (x, y + 1) - r (x, y)
    have hptV : ∀ x ∈ Ix, ∀ i ∈ range m, ∀ y ∈ Iy, ∀ j ∈ range m,
        Fv ((m : ℤ) * x + (i : ℤ)) ((m : ℤ) * y + (j : ℤ)) ≤
          Icell x y +
          ((((m : ℤ) - (i : ℤ) : ℤ) : ℝ) / (m : ℝ) * drV x y ^ 2 + ((i : ℤ) : ℝ) / (m : ℝ) * drV (x + 1) y ^ 2) +
          2 * Acell x y ^ 2 + 3 * Acell x y * (|drV x y| + |drV (x + 1) y|) := by
      intro x _ i hi y hy j hj
      have hi_lt : i < m := mem_range.mp hi
      have hj_lt : j < m := mem_range.mp hj
      have hy0 : 0 ≤ y := (mem_Ico.mp hy).1
      set X : ℤ := (m : ℤ) * x + (i : ℤ)
      set Y : ℤ := (m : ℤ) * y + (j : ℤ)
      have hY0 : 0 ≤ Y := by dsimp [Y]; nlinarith
      have hXd : X / (m : ℤ) = x := by
        dsimp [X]; rw [Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
      have hXm : X % (m : ℤ) = (i : ℤ) := by
        dsimp [X]; rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      have hYd : Y / (m : ℤ) = y := by
        dsimp [Y]; rw [Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
      set α : ℝ := ((i : ℤ) : ℝ) / (m : ℝ)
      have hα0 : 0 ≤ α := by positivity
      have hα1 : α ≤ 1 := by dsimp [α]; rw [div_le_one hm_pos]; exact_mod_cast hi_lt.le
      have h1mα : 1 - α = (((m : ℤ) - (i : ℤ) : ℤ) : ℝ) / (m : ℝ) := by
        dsimp [α]; push_cast; field_simp [hm_pos.ne']
      have href_r : refineR m r (X, Y + 1) - refineR m r (X, Y) = (1 - α) * drV x y + α * drV (x + 1) y := by
        rw [refineR_vdiff hm r X Y, hXd, hXm, hYd, ← h1mα]
      have hFv_rew : Fv X Y = (phi (w (X, Y + 1) - w (X, Y)) - (w (X, Y + 1) - w (X, Y)) ^ 2) +
          (((1 - α) * drV x y + α * drV (x + 1) y) - (errF (X, Y + 1) - errF (X, Y))) ^ 2 := by
        dsimp only [Fv]; rw [hw_decomp (X, Y + 1), hw_decomp (X, Y)]; congr 2; linarith [href_r]
      rw [hFv_rew, ← h1mα]
      -- Bound `|errF (X, Y + 1) - errF (X, Y)| ≤ Acell x y`
      have herr_bd : |errF (X, Y + 1) - errF (X, Y)| ≤ Acell x y := by
        by_cases hsmall : max |x| y < (K : ℤ)
        · have hr1 := hrho_inner hy0 (by omega : (0 : ℤ) ≤ (i : ℤ)) (by omega) (by omega : (0 : ℤ) ≤ (j : ℤ) + 1) (by omega) hsmall
          have hr0 := hrho_inner hy0 (by omega : (0 : ℤ) ≤ (i : ℤ)) (by omega) (by omega : (0 : ℤ) ≤ (j : ℤ)) (by omega) hsmall
          have hY1eq : Y + 1 = (m : ℤ) * y + ((j : ℤ) + 1) := by dsimp [Y]; ring
          have hc1 : cutChi M (X, Y + 1) = 1 := by unfold cutChi; rw [hY1eq, if_pos hr1]
          have hc0 : cutChi M (X, Y) = 1 := by unfold cutChi; rw [if_pos hr0]
          dsimp only [errF]; rw [hc1, hc0]; simp [hAcell_nn x y]
        · have hrcK : (K : ℤ) ≤ max |x| y := not_lt.mp hsmall
          have hrc4 : 4 ≤ max |x| y := by omega
          have hrc4' : 4 ≤ max |(X / (m : ℤ))| (Y / (m : ℤ)) := by rw [hXd, hYd]; exact hrc4
          have hvg := (Ginf_vgrad_bounds hm hY0 hrc4').2
          have hval := Ginf_refine_val_err hm hY0 hrc4'
          rw [hXd, hYd] at hvg hval
          have hprod_id : errF (X, Y + 1) - errF (X, Y) =
              (n : ℝ) * (1 - cutChi M (X, Y + 1)) * (gdiff (X, Y + 1) - gdiff (X, Y)) +
              (n : ℝ) * (cutChi M (X, Y) - cutChi M (X, Y + 1)) * gdiff (X, Y) := by
            dsimp only [errF]; ring
          rw [hprod_id]
          have hcb := cutChi_bounds hM1 (X, Y + 1)
          have hstep_rho : |(rho (X, Y) : ℤ) - (rho (X, Y + 1) : ℤ)| ≤ 1 := by
            have := rho_step_le_one (true, X - 1, Y) hY0
            simp only [etail, ehead, sub_add_cancel] at this
            have heq : (rho (X, Y) : ℤ) - (rho (X, Y + 1) : ℤ) = -((rho (X, Y + 1) : ℤ) - (rho (X, Y) : ℤ)) := by ring
            rw [heq, abs_neg]; exact_mod_cast this
          have hlip := cutChi_lip hM1 hstep_rho
          have hgd_diff : |gdiff (X, Y + 1) - gdiff (X, Y)| ≤ 2000000 / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by
            dsimp only [gdiff]
            have heq : ((m : ℝ) ^ 2 * Ginf (X, Y + 1) - refineR m Ginf (X, Y + 1)) -
                ((m : ℝ) ^ 2 * Ginf (X, Y) - refineR m Ginf (X, Y)) =
                (m : ℝ) ^ 2 * (Ginf (X, Y + 1) - Ginf (X, Y)) -
                (refineR m Ginf (X, Y + 1) - refineR m Ginf (X, Y)) := by ring
            rw [heq]; exact hvg
          have hAeq : Acell x y = 4000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by
            dsimp only [Acell]; rw [if_pos hrcK]
          rw [hAeq]
          have ht1 : |(n : ℝ) * (1 - cutChi M (X, Y + 1)) * (gdiff (X, Y + 1) - gdiff (X, Y))| ≤
              2000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by
            rw [abs_mul, abs_mul, abs_of_pos hn_pos, abs_of_nonneg (by linarith : 0 ≤ 1 - cutChi M (X, Y + 1))]
            calc (n : ℝ) * (1 - cutChi M (X, Y + 1)) * |gdiff (X, Y + 1) - gdiff (X, Y)|
                ≤ (n : ℝ) * 1 * (2000000 / (max |(x : ℝ)| (y : ℝ)) ^ 3) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le) hgd_diff (abs_nonneg _) (by positivity)
              _ = 2000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by ring
          have ht2 : |(n : ℝ) * (cutChi M (X, Y) - cutChi M (X, Y + 1)) * gdiff (X, Y)| ≤
              1000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by
            rw [abs_mul, abs_mul, abs_of_pos hn_pos]
            calc (n : ℝ) * |cutChi M (X, Y) - cutChi M (X, Y + 1)| * |gdiff (X, Y)|
                ≤ (n : ℝ) * (1 / (M : ℝ)) * (1000000 * (m : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hlip hn_pos.le) hval (abs_nonneg _) (by positivity)
              _ = (1000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3) / (K : ℝ) := by
                  dsimp only [M]; push_cast; field_simp [hm_pos.ne', hK_pos.ne']
              _ ≤ 1000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by
                  apply div_le_self (by positivity)
                  exact_mod_cast (by omega : 1 ≤ K)
          have htri := abs_add_le
            ((n : ℝ) * (1 - cutChi M (X, Y + 1)) * (gdiff (X, Y + 1) - gdiff (X, Y)))
            ((n : ℝ) * (cutChi M (X, Y) - cutChi M (X, Y + 1)) * gdiff (X, Y))
          have hr_pos : 0 < max |(x : ℝ)| (y : ℝ) := by
            have h1 : (4 : ℝ) ≤ ((max |x| y : ℤ) : ℝ) := by exact_mod_cast hrc4
            have h2 : (4 : ℝ) ≤ max |(x : ℝ)| (y : ℝ) := by simpa [Int.cast_max, Int.cast_abs] using h1
            linarith
          have hsum : 2000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 +
              1000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 ≤
              4000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith
      by_cases hband : max |x| y ≤ 2 * (K : ℤ) + 2
      · have hIeq : Icell x y = 1 / 4 := by dsimp only [Icell]; rw [if_pos hband]
        rw [hIeq]
        exact edge_inner_bound hα0 hα1 (hAcell_nn x y) herr_bd
      · have hbig : 2 * (K : ℤ) + 3 ≤ max |x| y := by omega
        have hIeq : Icell x y = 0 := by dsimp only [Icell]; rw [if_neg hband]
        rw [hIeq, zero_add]
        have hr1 := hrho_outer hy0 (by omega : (0 : ℤ) ≤ (i : ℤ)) (by omega) (by omega : (0 : ℤ) ≤ (j : ℤ) + 1) (by omega) hbig
        have hr0 := hrho_outer hy0 (by omega : (0 : ℤ) ≤ (i : ℤ)) (by omega) (by omega : (0 : ℤ) ≤ (j : ℤ)) (by omega) hbig
        have hY1eq : Y + 1 = (m : ℤ) * y + ((j : ℤ) + 1) := by dsimp [Y]; ring
        have hc1 : cutChi M (X, Y + 1) = 0 := by unfold cutChi; rw [hY1eq, if_neg (not_le.mpr ((show M < 2*M by omega).trans_le hr1)), if_pos hr1]
        have hc0 : cutChi M (X, Y) = 0 := by unfold cutChi; rw [if_neg (not_le.mpr ((show M < 2*M by omega).trans_le hr0)), if_pos hr0]
        have hw_diff : w (X, Y + 1) - w (X, Y) =
            (1 - α) * ((u (x, y + 1) - u (x, y) : ℤ) : ℝ) + α * ((u (x + 1, y + 1) - u (x + 1, y) : ℤ) : ℝ) := by
          dsimp only [w]; rw [hc1, hc0]
          simp only [mul_zero, zero_mul, add_zero]
          rw [refineR_vdiff hm (fun q => (u q : ℝ)) X Y, hXd, hXm, hYd, ← h1mα]
          unfold α;push_cast;ring
        rw [hw_diff]
        have hrcK : (K : ℤ) ≤ max |x| y := by omega
        have hrc4' : 4 ≤ max |(X / (m : ℤ))| (Y / (m : ℤ)) := by rw [hXd, hYd]; omega
        have hsd := (Ginf_vgrad_bounds hm hY0 hrc4').1
        rw [hXd, hYd] at hsd
        have hg_bd : |(n : ℝ) * (Ginf (x, y + 1) - Ginf (x, y)) - (n : ℝ) * (Ginf (x + 1, y + 1) - Ginf (x + 1, y))| ≤ Acell x y := by
          have hAeq : Acell x y = 4000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by
            dsimp only [Acell]; rw [if_pos hrcK]
          rw [hAeq, ← mul_sub, abs_mul, abs_of_pos hn_pos, abs_sub_comm]
          calc (n : ℝ) * |(Ginf (x + 1, y + 1) - Ginf (x + 1, y)) - (Ginf (x, y + 1) - Ginf (x, y))|
              ≤ (n : ℝ) * (2000000 / (max |(x : ℝ)| (y : ℝ)) ^ 3) := mul_le_mul_of_nonneg_left hsd hn_pos.le
            _ = 2000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by ring
            _ ≤ 4000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
        exact edge_outer_bound hα0 hα1 (a := u (x, y + 1) - u (x, y)) (b := u (x + 1, y + 1) - u (x + 1, y))
          (by dsimp [drV, r]; push_cast; ring) (by dsimp [drV, r]; push_cast; ring)
          (hAcell_nn x y) herr_bd hg_bd
    -- Now sum `hptV` over `Ix, range m, Iy, range m`!
    have hsplit_sum : ∑ X ∈ Ico ((m : ℤ) * (-((Tc : ℤ) + 2))) ((m : ℤ) * ((Tc : ℤ) + 3)),
          ∑ Y ∈ Ico ((m : ℤ) * 0) ((m : ℤ) * ((Tc : ℤ) + 3)), Fv X Y ≤
        (m : ℝ) ^ 2 * ∑ x ∈ Ix, ∑ y ∈ Iy, Icell x y +
        (m : ℝ) ^ 2 * ∑ x ∈ Ico (-((Tc : ℤ) + 2)) ((Tc : ℤ) + 4), ∑ y ∈ Iy, drV x y ^ 2 +
        2 * (m : ℝ) ^ 2 * ∑ x ∈ Ix, ∑ y ∈ Iy, Acell x y ^ 2 +
        3 * (m : ℝ) ^ 2 * ∑ x ∈ Ix, ∑ y ∈ Iy, Acell x y * (|drV x y| + |drV (x + 1) y|) := by
      rw [sum_Ico_mul_split' hm (-((Tc : ℤ) + 2)) ((Tc : ℤ) + 3) (by omega)]
      simp_rw [sum_Ico_mul_split' hm 0 ((Tc : ℤ) + 3) (by omega)]
      have h1 : ∑ x ∈ Ix, ∑ i ∈ range m, ∑ y ∈ Iy, ∑ j ∈ range m,
            Fv ((m : ℤ) * x + (i : ℤ)) ((m : ℤ) * y + (j : ℤ)) ≤
          ∑ x ∈ Ix, ∑ i ∈ range m, ∑ y ∈ Iy, ∑ _j ∈ range m,
            (Icell x y +
             ((((m : ℤ) - (i : ℤ) : ℤ) : ℝ) / (m : ℝ) * drV x y ^ 2 + ((i : ℤ) : ℝ) / (m : ℝ) * drV (x + 1) y ^ 2) +
             2 * Acell x y ^ 2 + 3 * Acell x y * (|drV x y| + |drV (x + 1) y|)) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun i hi =>
          Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun j hj => hptV x hx i hi y hy j hj
      refine h1.trans ?_
      -- Evaluate inner sums over `j` (constant, factor `m`) and `i`
      have hsum_i_eq : (∑ i ∈ range m, (((m : ℤ) - (i : ℤ) : ℤ) : ℝ)) + (∑ i ∈ range m, ((i : ℤ) : ℝ)) = (m : ℝ) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        have ht : ∀ i ∈ range m, (((m : ℤ) - (i : ℤ) : ℤ) : ℝ) + ((i : ℤ) : ℝ) = (m : ℝ) := fun i _ => by push_cast; ring
        rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
      have hinner : ∀ x ∈ Ix,
          ∑ i ∈ range m, ∑ y ∈ Iy, ∑ _j ∈ range m,
            (Icell x y +
             ((((m : ℤ) - (i : ℤ) : ℤ) : ℝ) / (m : ℝ) * drV x y ^ 2 + ((i : ℤ) : ℝ) / (m : ℝ) * drV (x + 1) y ^ 2) +
             2 * Acell x y ^ 2 + 3 * Acell x y * (|drV x y| + |drV (x + 1) y|)) =
          (m : ℝ) ^ 2 * (∑ y ∈ Iy, Icell x y) +
          ((∑ i ∈ range m, (((m : ℤ) - (i : ℤ) : ℤ) : ℝ)) * (∑ y ∈ Iy, drV x y ^ 2) +
           (∑ i ∈ range m, ((i : ℤ) : ℝ)) * (∑ y ∈ Iy, drV (x + 1) y ^ 2)) +
          2 * (m : ℝ) ^ 2 * (∑ y ∈ Iy, Acell x y ^ 2) +
          3 * (m : ℝ) ^ 2 * (∑ y ∈ Iy, Acell x y * (|drV x y| + |drV (x + 1) y|)) := by
        intro x _
        have hstep : ∀ i ∈ range m,
            ∑ y ∈ Iy, ∑ _j ∈ range m,
              (Icell x y +
               ((((m : ℤ) - (i : ℤ) : ℤ) : ℝ) / (m : ℝ) * drV x y ^ 2 + ((i : ℤ) : ℝ) / (m : ℝ) * drV (x + 1) y ^ 2) +
               2 * Acell x y ^ 2 + 3 * Acell x y * (|drV x y| + |drV (x + 1) y|)) =
            (m : ℝ) * (∑ y ∈ Iy, Icell x y) +
            ((((m : ℤ) - (i : ℤ) : ℤ) : ℝ) * (∑ y ∈ Iy, drV x y ^ 2) +
             ((i : ℤ) : ℝ) * (∑ y ∈ Iy, drV (x + 1) y ^ 2)) +
            2 * (m : ℝ) * (∑ y ∈ Iy, Acell x y ^ 2) +
            3 * (m : ℝ) * (∑ y ∈ Iy, Acell x y * (|drV x y| + |drV (x + 1) y|)) := by
          intro i _
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hdist : ∀ y : ℤ, (m : ℝ) *
              (Icell x y +
               ((((m : ℤ) - (i : ℤ) : ℤ) : ℝ) / (m : ℝ) * drV x y ^ 2 + ((i : ℤ) : ℝ) / (m : ℝ) * drV (x + 1) y ^ 2) +
               2 * Acell x y ^ 2 + 3 * Acell x y * (|drV x y| + |drV (x + 1) y|)) =
              (m : ℝ) * Icell x y +
              ((((m : ℤ) - (i : ℤ) : ℤ) : ℝ) * drV x y ^ 2 + ((i : ℤ) : ℝ) * drV (x + 1) y ^ 2) +
              (2 * (m : ℝ)) * Acell x y ^ 2 +
              (3 * (m : ℝ)) * (Acell x y * (|drV x y| + |drV (x + 1) y|)) := fun y => by
            field_simp [hm_pos.ne']
          rw [Finset.sum_congr rfl fun y _ => hdist y, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.sum_mul, ← Finset.sum_mul]
        ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      -- Bound the two `drV` sums by enlarging both `Ix` and `Ix + 1` to `Ico (-(Tc+2)) (Tc+4)`
      have hsub1 : Ix ⊆ Ico (-((Tc : ℤ) + 2)) ((Tc : ℤ) + 4) := by
        intro z hz; simp only [Ix, mem_Ico] at hz ⊢; omega
      have hle_a : ∑ x ∈ Ix, ∑ y ∈ Iy, drV x y ^ 2 ≤
          ∑ x ∈ Ico (-((Tc : ℤ) + 2)) ((Tc : ℤ) + 4), ∑ y ∈ Iy, drV x y ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hle_b : ∑ x ∈ Ix, ∑ y ∈ Iy, drV (x + 1) y ^ 2 ≤
          ∑ x ∈ Ico (-((Tc : ℤ) + 2)) ((Tc : ℤ) + 4), ∑ y ∈ Iy, drV x y ^ 2 := by
        have hsh : ∑ x ∈ Ix, ∑ y ∈ Iy, drV (x + 1) y ^ 2 =
            ∑ x ∈ Ico (-((Tc : ℤ) + 1)) ((Tc : ℤ) + 4), ∑ y ∈ Iy, drV x y ^ 2 := by
          refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
          · intro x hx; simp only [Ix, mem_Ico] at hx ⊢; omega
          · intro x₁ _ x₂ _ h; omega
          · intro x hx; refine ⟨x - 1, ?_, by omega⟩; simp only [Ix, mem_Ico] at hx ⊢; omega
          · intro x _; rfl
        rw [hsh]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        intro z hz; simp only [mem_Ico] at hz ⊢; omega
      have hw1_nn : 0 ≤ ∑ i ∈ range m, (((m : ℤ) - (i : ℤ) : ℤ) : ℝ) :=
        Finset.sum_nonneg fun i hi => by exact_mod_cast (by have := mem_range.mp hi; omega : (0 : ℤ) ≤ (m : ℤ) - (i : ℤ))
      have hw2_nn : 0 ≤ ∑ i ∈ range m, ((i : ℤ) : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      have hcomb : (∑ i ∈ range m, (((m : ℤ) - (i : ℤ) : ℤ) : ℝ)) * (∑ x ∈ Ix, ∑ y ∈ Iy, drV x y ^ 2) +
          (∑ i ∈ range m, ((i : ℤ) : ℝ)) * (∑ x ∈ Ix, ∑ y ∈ Iy, drV (x + 1) y ^ 2) ≤
          (m : ℝ) ^ 2 * ∑ x ∈ Ico (-((Tc : ℤ) + 2)) ((Tc : ℤ) + 4), ∑ y ∈ Iy, drV x y ^ 2 := by
        calc _ ≤ (∑ i ∈ range m, (((m : ℤ) - (i : ℤ) : ℤ) : ℝ)) *
              (∑ x ∈ Ico (-((Tc : ℤ) + 2)) ((Tc : ℤ) + 4), ∑ y ∈ Iy, drV x y ^ 2) +
            (∑ i ∈ range m, ((i : ℤ) : ℝ)) *
              (∑ x ∈ Ico (-((Tc : ℤ) + 2)) ((Tc : ℤ) + 4), ∑ y ∈ Iy, drV x y ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hle_a hw1_nn) (mul_le_mul_of_nonneg_left hle_b hw2_nn)
          _ = ((∑ i ∈ range m, (((m : ℤ) - (i : ℤ) : ℤ) : ℝ)) + (∑ i ∈ range m, ((i : ℤ) : ℝ))) * (∑ x ∈ Ico (-((Tc : ℤ) + 2)) ((Tc : ℤ) + 4), ∑ y ∈ Iy, drV x y ^ 2) := by ring
          _ = _ := by rw [hsum_i_eq]
      linarith
    -- Relate coarse vertical `drV` sum to `hedges (Tc + 5)`
    have hV_coarse : ∑ x ∈ Ico (-((Tc : ℤ) + 2)) ((Tc : ℤ) + 4), ∑ y ∈ Iy, drV x y ^ 2 ≤
        ∑ e ∈ hedges (((Tc + 4 : ℕ) : ℤ) + 1), (rgrad r e) ^ 2 := by
      have hprod : ∑ e ∈ hedges (((Tc + 4 : ℕ) : ℤ) + 1), (rgrad r e) ^ 2 =
          ∑ x ∈ Icc (-(((Tc + 4 : ℕ) : ℤ) + 1)) ((Tc + 4 : ℕ) : ℤ),
            ∑ y ∈ Icc (0 : ℤ) (((Tc + 4 : ℕ) : ℤ) + 1), drV (x + 1) y ^ 2 := by
        simp only [hedges, Finset.sum_product, Finset.sum_singleton, rgrad, ↓reduceIte, drV]
        congr 1; ext z; simp
      rw [hprod]
      have hsh : ∑ x ∈ Icc (-(((Tc + 4 : ℕ) : ℤ) + 1)) ((Tc + 4 : ℕ) : ℤ),
            ∑ y ∈ Icc (0 : ℤ) (((Tc + 4 : ℕ) : ℤ) + 1), drV (x + 1) y ^ 2 =
          ∑ x ∈ Icc (-((Tc : ℤ) + 4)) ((Tc : ℤ) + 5), ∑ y ∈ Icc (0 : ℤ) ((Tc : ℤ) + 5), drV x y ^ 2 := by
        refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
        · intro x hx; simp only [mem_Icc] at hx ⊢; push_cast at hx; omega
        · intro x₁ _ x₂ _ h; omega
        · intro x hx; refine ⟨x - 1, ?_, by omega⟩; simp only [mem_Icc] at hx ⊢; push_cast; omega
        · intro x _; rfl
      rw [hsh]
      have hsubX : Ico (-((Tc : ℤ) + 2)) ((Tc : ℤ) + 4) ⊆ Icc (-((Tc : ℤ) + 4)) ((Tc : ℤ) + 5) := by
        intro z hz; simp only [mem_Ico, mem_Icc] at hz ⊢; omega
      have hsubY : Iy ⊆ Icc (0 : ℤ) ((Tc : ℤ) + 5) := by
        intro z hz; simp only [Iy, mem_Ico, mem_Icc] at hz ⊢; omega
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsubX fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).trans ?_
      exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hsubY fun _ _ _ => sq_nonneg _
    -- Cauchy-Schwarz for cross term `3 m² ∑ Acell * (|drV x y| + |drV (x+1) y|)`
    have hV_cross : ∑ x ∈ Ix, ∑ y ∈ Iy, Acell x y * (|drV x y| + |drV (x + 1) y|) ≤
        (2 * 10 ^ 9 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) / (K : ℝ) ^ 2 := by
      rw [← Finset.sum_product']
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Ix ×ˢ Iy) (fun p : Pt => Acell p.1 p.2)
        (fun p : Pt => |drV p.1 p.2| + |drV (p.1 + 1) p.2|)
      have hA2 : ∑ p ∈ Ix ×ˢ Iy, Acell p.1 p.2 ^ 2 ≤ (16 * 10 ^ 14 : ℝ) * (n : ℝ) ^ 2 / (K : ℝ) ^ 4 := by
        rw [Finset.sum_product]; exact hAcell_sq_sum
      have hR2 : ∑ p ∈ Ix ×ˢ Iy, (|drV p.1 p.2| + |drV (p.1 + 1) p.2|) ^ 2 ≤ 1600 * (n : ℝ) := by
        have hpt : ∀ p ∈ Ix ×ˢ Iy, (|drV p.1 p.2| + |drV (p.1 + 1) p.2|) ^ 2 ≤
            2 * drV p.1 p.2 ^ 2 + 2 * drV (p.1 + 1) p.2 ^ 2 := fun p _ => by
          have h1 : |drV p.1 p.2| ^ 2 = drV p.1 p.2 ^ 2 := sq_abs _
          have h2 : |drV (p.1 + 1) p.2| ^ 2 = drV (p.1 + 1) p.2 ^ 2 := sq_abs _
          nlinarith [sq_nonneg (|drV p.1 p.2| - |drV (p.1 + 1) p.2|)]
        have h1 : ∑ p ∈ Ix ×ˢ Iy, (|drV p.1 p.2| + |drV (p.1 + 1) p.2|) ^ 2 ≤
            2 * (∑ x ∈ Ix, ∑ y ∈ Iy, drV x y ^ 2) + 2 * (∑ x ∈ Ix, ∑ y ∈ Iy, drV (x + 1) y ^ 2) := by
          calc _ ≤ ∑ p ∈ Ix ×ˢ Iy, (2 * drV p.1 p.2 ^ 2 + 2 * drV (p.1 + 1) p.2 ^ 2) := Finset.sum_le_sum hpt
            _ = 2 * (∑ p ∈ Ix ×ˢ Iy, drV p.1 p.2 ^ 2) + 2 * (∑ p ∈ Ix ×ˢ Iy, drV (p.1 + 1) p.2 ^ 2) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ = _ := by rw [Finset.sum_product, Finset.sum_product]
        have hsub1 : Ix ⊆ Ico (-((Tc : ℤ) + 2)) ((Tc : ℤ) + 4) := fun z hz => by simp only [Ix, mem_Ico] at hz ⊢; omega
        have ha : ∑ x ∈ Ix, ∑ y ∈ Iy, drV x y ^ 2 ≤ deficit n := by
          have h1' := Finset.sum_le_sum_of_subset_of_nonneg hsub1 (f := fun x => ∑ y ∈ Iy, drV x y ^ 2)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          have h2' : 0 ≤ ∑ e ∈ vedges (((Tc + 4 : ℕ) : ℤ) + 1), (rgrad r e) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith [hV_coarse, hcoarse_split]
        have hb : ∑ x ∈ Ix, ∑ y ∈ Iy, drV (x + 1) y ^ 2 ≤ deficit n := by
          have hsh : ∑ x ∈ Ix, ∑ y ∈ Iy, drV (x + 1) y ^ 2 =
              ∑ x ∈ Ico (-((Tc : ℤ) + 1)) ((Tc : ℤ) + 4), ∑ y ∈ Iy, drV x y ^ 2 := by
            refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
            · intro x hx; simp only [Ix, mem_Ico] at hx ⊢; omega
            · intro x₁ _ x₂ _ h; omega
            · intro x hx; refine ⟨x - 1, ?_, by omega⟩; simp only [Ix, mem_Ico] at hx ⊢; omega
            · intro x _; rfl
          rw [hsh]
          have h1' : ∑ x ∈ Ico (-((Tc : ℤ) + 1)) ((Tc : ℤ) + 4), ∑ y ∈ Iy, drV x y ^ 2 ≤
              ∑ x ∈ Ico (-((Tc : ℤ) + 2)) ((Tc : ℤ) + 4), ∑ y ∈ Iy, drV x y ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => by simp only [mem_Ico] at hz ⊢; omega)
              fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          have h2' : 0 ≤ ∑ e ∈ vedges (((Tc + 4 : ℕ) : ℤ) + 1), (rgrad r e) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith [hV_coarse, hcoarse_split]
        linarith
      have hsq_bd : (∑ p ∈ Ix ×ˢ Iy, Acell p.1 p.2 * (|drV p.1 p.2| + |drV (p.1 + 1) p.2|)) ^ 2 ≤
          ((2 * 10 ^ 9 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) / (K : ℝ) ^ 2) ^ 2 := by
        have hnn1 : 0 ≤ ∑ p ∈ Ix ×ˢ Iy, (|drV p.1 p.2| + |drV (p.1 + 1) p.2|) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hprod_le : (∑ p ∈ Ix ×ˢ Iy, Acell p.1 p.2 ^ 2) *
            (∑ p ∈ Ix ×ˢ Iy, (|drV p.1 p.2| + |drV (p.1 + 1) p.2|) ^ 2) ≤
            ((16 * 10 ^ 14 : ℝ) * (n : ℝ) ^ 2 / (K : ℝ) ^ 4) * (1600 * (n : ℝ)) :=
          mul_le_mul hA2 hR2 hnn1 (by positivity)
        have hsq_rhs : ((2 * 10 ^ 9 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) / (K : ℝ) ^ 2) ^ 2 =
            (4 * 10 ^ 18 : ℝ) * (n : ℝ) ^ 3 / (K : ℝ) ^ 4 := by
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
        rw [hsq_rhs]
        have hnum : ((16 * 10 ^ 14 : ℝ) * (n : ℝ) ^ 2 / (K : ℝ) ^ 4) * (1600 * (n : ℝ)) =
            (256 * 10 ^ 16 : ℝ) * (n : ℝ) ^ 3 / (K : ℝ) ^ 4 := by ring
        have hle_c : (256 * 10 ^ 16 : ℝ) * (n : ℝ) ^ 3 / (K : ℝ) ^ 4 ≤
            (4 * 10 ^ 18 : ℝ) * (n : ℝ) ^ 3 / (K : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right (by nlinarith [pow_pos hn_pos 3]) (by positivity)
        linarith
      exact le_of_sq_le_sq hsq_bd (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hIcell_sum (sq_nonneg (m : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hV_coarse (sq_nonneg (m : ℝ))
    have h3 := mul_le_mul_of_nonneg_left hAcell_sq_sum (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) ^ 2)
    have h4 := mul_le_mul_of_nonneg_left hV_cross (by positivity : (0 : ℝ) ≤ 3 * (m : ℝ) ^ 2)
    have h3' : 2 * (m : ℝ) ^ 2 * ((16 * 10 ^ 14 : ℝ) * (n : ℝ) ^ 2 / (K : ℝ) ^ 4) ≤
        (4 * 10 ^ 15 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (K : ℝ) ^ 4 := by
      have heq : 2 * (m : ℝ) ^ 2 * ((16 * 10 ^ 14 : ℝ) * (n : ℝ) ^ 2 / (K : ℝ) ^ 4) =
          (32 * 10 ^ 14 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (K : ℝ) ^ 4 := by ring
      rw [heq]; exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (m : ℝ), sq_nonneg (n : ℝ)]) (by positivity)
    have h4' : 3 * (m : ℝ) ^ 2 * ((2 * 10 ^ 9 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) / (K : ℝ) ^ 2) ≤
        (10 ^ 10 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) / (K : ℝ) ^ 2 := by
      have heq : 3 * (m : ℝ) ^ 2 * ((2 * 10 ^ 9 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) / (K : ℝ) ^ 2) =
          (6 * 10 ^ 9 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) / (K : ℝ) ^ 2 := by ring
      rw [heq]; exact div_le_div_of_nonneg_right (by gcongr;norm_num : (6 * 10 ^ 9 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) ≤ (10 ^ 10 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ)) (by positivity)
    linarith [hle_box, hsplit_sum]
  -- PART 2: Horizontal fine edges `vedges (T + 1)`
  have hPartH : ∑ e ∈ vedges ((T : ℤ) + 1),
      ((phi (rgrad w e) - (rgrad w e) ^ 2) + (rgrad (fun p => w p - ((m ^ 2 * n : ℕ) : ℝ) * Ginf p) e) ^ 2) ≤
      (m : ℝ) ^ 2 * (∑ e ∈ vedges (((Tc + 4 : ℕ) : ℤ) + 1), (rgrad r e) ^ 2) +
      10 * (m : ℝ) ^ 2 * (K : ℝ) ^ 2 +
      (4 * 10 ^ 15 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (K : ℝ) ^ 4 +
      (10 ^ 10 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) / (K : ℝ) ^ 2 := by
    let Fh : ℤ → ℤ → ℝ := fun X Y =>
      (phi (w (X, Y) - w (X + 1, Y)) - (w (X, Y) - w (X + 1, Y)) ^ 2) +
      ((w (X, Y) - ((m ^ 2 * n : ℕ) : ℝ) * Ginf (X, Y)) -
       (w (X + 1, Y) - ((m ^ 2 * n : ℕ) : ℝ) * Ginf (X + 1, Y))) ^ 2
    have hFh_nn : ∀ X Y : ℤ, 0 ≤ Fh X Y := fun X Y =>
      add_nonneg (sub_nonneg.mpr (sq_le_phi _)) (sq_nonneg _)
    have hle_box : ∑ e ∈ vedges ((T : ℤ) + 1),
        ((phi (rgrad w e) - (rgrad w e) ^ 2) + (rgrad (fun p => w p - ((m ^ 2 * n : ℕ) : ℝ) * Ginf p) e) ^ 2) ≤
        ∑ Y ∈ Ico ((m : ℤ) * 0) ((m : ℤ) * ((Tc : ℤ) + 3)),
          ∑ X ∈ Ico ((m : ℤ) * (-((Tc : ℤ) + 2))) ((m : ℤ) * ((Tc : ℤ) + 3)), Fh X Y := by
      have hprod : ∑ e ∈ vedges ((T : ℤ) + 1),
          ((phi (rgrad w e) - (rgrad w e) ^ 2) + (rgrad (fun p => w p - ((m ^ 2 * n : ℕ) : ℝ) * Ginf p) e) ^ 2) =
          ∑ X ∈ Icc (-((T : ℤ) + 1)) ((T : ℤ) + 1), ∑ y ∈ Icc (0 : ℤ) (T : ℤ), Fh X (y + 1) := by
        simp only [vedges, Finset.sum_product, Finset.sum_singleton, rgrad, Bool.false_eq_true, ↓reduceIte, Fh]
        congr 1; ext z; simp
      rw [hprod, Finset.sum_comm]
      have hshift : ∑ y ∈ Icc (0 : ℤ) (T : ℤ), ∑ X ∈ Icc (-((T : ℤ) + 1)) ((T : ℤ) + 1), Fh X (y + 1) =
          ∑ Y ∈ Icc (1 : ℤ) ((T : ℤ) + 1), ∑ X ∈ Icc (-((T : ℤ) + 1)) ((T : ℤ) + 1), Fh X Y := by
        refine Finset.sum_bij (fun y _ => y + 1) ?_ ?_ ?_ ?_
        · intro y hy; simp only [mem_Icc] at hy ⊢; omega
        · intro y₁ _ y₂ _ h; omega
        · intro Y hY; refine ⟨Y - 1, ?_, by omega⟩; simp only [mem_Icc] at hY ⊢; omega
        · intro y _; rfl
      rw [hshift]
      have hsubY : Icc (1 : ℤ) ((T : ℤ) + 1) ⊆ Ico ((m : ℤ) * 0) ((m : ℤ) * ((Tc : ℤ) + 3)) := by
        intro Y hY; simp only [mem_Icc, mem_Ico] at hY ⊢; dsimp [T] at hY; push_cast at hY; exact ⟨by omega, by nlinarith⟩
      have hsubX : Icc (-((T : ℤ) + 1)) ((T : ℤ) + 1) ⊆ Ico ((m : ℤ) * (-((Tc : ℤ) + 2))) ((m : ℤ) * ((Tc : ℤ) + 3)) := by
        intro X hX; simp only [mem_Icc, mem_Ico] at hX ⊢; dsimp [T] at hX; push_cast at hX; exact ⟨by nlinarith, by nlinarith⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsubY fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => hFh_nn _ _).trans ?_
      exact Finset.sum_le_sum fun Y _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hsubX fun _ _ _ => hFh_nn _ _
    let drH : ℤ → ℤ → ℝ := fun x y => r (x, y) - r (x + 1, y)
    have hptH : ∀ y ∈ Iy, ∀ j ∈ range m, ∀ x ∈ Ix, ∀ i ∈ range m,
        Fh ((m : ℤ) * x + (i : ℤ)) ((m : ℤ) * y + (j : ℤ)) ≤
          Icell x y +
          ((((m : ℤ) - (j : ℤ) : ℤ) : ℝ) / (m : ℝ) * drH x y ^ 2 + ((j : ℤ) : ℝ) / (m : ℝ) * drH x (y + 1) ^ 2) +
          2 * Acell x y ^ 2 + 3 * Acell x y * (|drH x y| + |drH x (y + 1)|) := by
      intro y hy j hj x _ i hi
      have hi_lt : i < m := mem_range.mp hi
      have hj_lt : j < m := mem_range.mp hj
      have hy0 : 0 ≤ y := (mem_Ico.mp hy).1
      set X : ℤ := (m : ℤ) * x + (i : ℤ)
      set Y : ℤ := (m : ℤ) * y + (j : ℤ)
      have hY0 : 0 ≤ Y := by dsimp [Y]; nlinarith
      have hXd : X / (m : ℤ) = x := by
        dsimp [X]; rw [Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
      have hYd : Y / (m : ℤ) = y := by
        dsimp [Y]; rw [Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
      have hYm : Y % (m : ℤ) = (j : ℤ) := by
        dsimp [Y]; rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      set β : ℝ := ((j : ℤ) : ℝ) / (m : ℝ)
      have hβ0 : 0 ≤ β := by positivity
      have hβ1 : β ≤ 1 := by dsimp [β]; rw [div_le_one hm_pos]; exact_mod_cast hj_lt.le
      have h1mβ : 1 - β = (((m : ℤ) - (j : ℤ) : ℤ) : ℝ) / (m : ℝ) := by
        dsimp [β]; push_cast; field_simp [hm_pos.ne']
      have href_r : refineR m r (X, Y) - refineR m r (X + 1, Y) = (1 - β) * drH x y + β * drH x (y + 1) := by
        rw [refineR_hdiff hm r X Y, hXd, hYd, hYm, ← h1mβ]
      have hFh_rew : Fh X Y = (phi (w (X, Y) - w (X + 1, Y)) - (w (X, Y) - w (X + 1, Y)) ^ 2) +
          (((1 - β) * drH x y + β * drH x (y + 1)) - (errF (X, Y) - errF (X + 1, Y))) ^ 2 := by
        dsimp only [Fh]; rw [hw_decomp (X, Y), hw_decomp (X + 1, Y)]; congr 2; linarith [href_r]
      rw [hFh_rew, ← h1mβ]
      have herr_bd : |errF (X, Y) - errF (X + 1, Y)| ≤ Acell x y := by
        by_cases hsmall : max |x| y < (K : ℤ)
        · have hr0 := hrho_inner hy0 (by omega : (0 : ℤ) ≤ (i : ℤ)) (by omega) (by omega : (0 : ℤ) ≤ (j : ℤ)) (by omega) hsmall
          have hr1 := hrho_inner hy0 (by omega : (0 : ℤ) ≤ (i : ℤ) + 1) (by omega) (by omega : (0 : ℤ) ≤ (j : ℤ)) (by omega) hsmall
          have hX1eq : X + 1 = (m : ℤ) * x + ((i : ℤ) + 1) := by dsimp [X]; ring
          have hc0 : cutChi M (X, Y) = 1 := by unfold cutChi; rw [if_pos hr0]
          have hc1 : cutChi M (X + 1, Y) = 1 := by unfold cutChi; rw [hX1eq, if_pos hr1]
          dsimp only [errF]; rw [hc0, hc1]; simp [hAcell_nn x y]
        · have hrcK : (K : ℤ) ≤ max |x| y := not_lt.mp hsmall
          have hrc4 : 4 ≤ max |x| y := by omega
          have hrc4' : 4 ≤ max |(X / (m : ℤ))| (Y / (m : ℤ)) := by rw [hXd, hYd]; exact hrc4
          have hhg := (Ginf_hgrad_bounds hm hY0 hrc4').2
          have hval := Ginf_refine_val_err hm hY0 hrc4'
          rw [hXd, hYd] at hhg hval
          have hprod_id : errF (X, Y) - errF (X + 1, Y) =
              (n : ℝ) * (1 - cutChi M (X + 1, Y)) * (gdiff (X, Y) - gdiff (X + 1, Y)) +
              (n : ℝ) * (cutChi M (X + 1, Y) - cutChi M (X, Y)) * gdiff (X, Y) := by
            dsimp only [errF]; ring
          rw [hprod_id]
          have hcb := cutChi_bounds hM1 (X + 1, Y)
          have hstep_rho : |(rho (X + 1, Y) : ℤ) - (rho (X, Y) : ℤ)| ≤ 1 := by
            simp only [rho]
            rw [abs_le]
            omega








          have hlip := cutChi_lip hM1 hstep_rho
          have hgd_diff : |gdiff (X, Y) - gdiff (X + 1, Y)| ≤ 2000000 / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by
            dsimp only [gdiff]
            have heq : ((m : ℝ) ^ 2 * Ginf (X, Y) - refineR m Ginf (X, Y)) -
                ((m : ℝ) ^ 2 * Ginf (X + 1, Y) - refineR m Ginf (X + 1, Y)) =
                (m : ℝ) ^ 2 * (Ginf (X, Y) - Ginf (X + 1, Y)) -
                (refineR m Ginf (X, Y) - refineR m Ginf (X + 1, Y)) := by ring
            rw [heq]; exact hhg
          have hAeq : Acell x y = 4000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by
            dsimp only [Acell]; rw [if_pos hrcK]
          rw [hAeq]
          have ht1 : |(n : ℝ) * (1 - cutChi M (X + 1, Y)) * (gdiff (X, Y) - gdiff (X + 1, Y))| ≤
              2000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by
            rw [abs_mul, abs_mul, abs_of_pos hn_pos, abs_of_nonneg (by linarith : 0 ≤ 1 - cutChi M (X + 1, Y))]
            calc _ ≤ (n : ℝ) * 1 * (2000000 / (max |(x : ℝ)| (y : ℝ)) ^ 3) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le) hgd_diff (abs_nonneg _) (by positivity)
              _ = 2000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by ring
          have ht2 : |(n : ℝ) * (cutChi M (X + 1, Y) - cutChi M (X, Y)) * gdiff (X, Y)| ≤
              1000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by
            rw [abs_mul, abs_mul, abs_of_pos hn_pos]
            calc _ ≤ (n : ℝ) * (1 / (M : ℝ)) * (1000000 * (m : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hlip hn_pos.le) hval (abs_nonneg _) (by positivity)
              _ = (1000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3) / (K : ℝ) := by
                  dsimp only [M]; push_cast; field_simp [hm_pos.ne', hK_pos.ne']
              _ ≤ 1000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by
                  apply div_le_self (by positivity)
                  exact_mod_cast (by omega : 1 ≤ K)
          have htri := abs_add_le
            ((n : ℝ) * (1 - cutChi M (X + 1, Y)) * (gdiff (X, Y) - gdiff (X + 1, Y)))
            ((n : ℝ) * (cutChi M (X + 1, Y) - cutChi M (X, Y)) * gdiff (X, Y))
          have hsum : 2000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 +
              1000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 ≤
              4000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith
      by_cases hband : max |x| y ≤ 2 * (K : ℤ) + 2
      · have hIeq : Icell x y = 1 / 4 := by dsimp only [Icell]; rw [if_pos hband]
        rw [hIeq]
        exact edge_inner_bound hβ0 hβ1 (hAcell_nn x y) herr_bd
      · have hbig : 2 * (K : ℤ) + 3 ≤ max |x| y := by omega
        have hIeq : Icell x y = 0 := by dsimp only [Icell]; rw [if_neg hband]
        rw [hIeq, zero_add]
        have hr0 := hrho_outer hy0 (by omega : (0 : ℤ) ≤ (i : ℤ)) (by omega) (by omega : (0 : ℤ) ≤ (j : ℤ)) (by omega) hbig
        have hr1 := hrho_outer hy0 (by omega : (0 : ℤ) ≤ (i : ℤ) + 1) (by omega) (by omega : (0 : ℤ) ≤ (j : ℤ)) (by omega) hbig
        have hX1eq : X + 1 = (m : ℤ) * x + ((i : ℤ) + 1) := by dsimp [X]; ring
        have hc0 : cutChi M (X, Y) = 0 := by unfold cutChi; rw [if_neg (not_le.mpr ((show M < 2*M by omega).trans_le hr0)), if_pos hr0]
        have hc1 : cutChi M (X + 1, Y) = 0 := by unfold cutChi; rw [hX1eq, if_neg (not_le.mpr ((show M < 2*M by omega).trans_le hr1)), if_pos hr1]
        have hw_diff : w (X, Y) - w (X + 1, Y) =
            (1 - β) * ((u (x, y) - u (x + 1, y) : ℤ) : ℝ) + β * ((u (x, y + 1) - u (x + 1, y + 1) : ℤ) : ℝ) := by
          dsimp only [w]; rw [hc0, hc1]
          simp only [mul_zero, zero_mul, add_zero]
          rw [refineR_hdiff hm (fun q => (u q : ℝ)) X Y, hXd, hYd, hYm, ← h1mβ]
          unfold β;push_cast;ring
        rw [hw_diff]
        have hrcK : (K : ℤ) ≤ max |x| y := by omega
        have hrc4' : 4 ≤ max |(X / (m : ℤ))| (Y / (m : ℤ)) := by rw [hXd, hYd]; omega
        have hsd := (Ginf_hgrad_bounds hm hY0 hrc4').1
        rw [hXd, hYd] at hsd
        have hg_bd : |(n : ℝ) * (Ginf (x, y) - Ginf (x + 1, y)) - (n : ℝ) * (Ginf (x, y + 1) - Ginf (x + 1, y + 1))| ≤ Acell x y := by
          have hAeq : Acell x y = 4000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by
            dsimp only [Acell]; rw [if_pos hrcK]
          rw [hAeq, ← mul_sub, abs_mul, abs_of_pos hn_pos, abs_sub_comm]
          calc (n : ℝ) * |(Ginf (x, y + 1) - Ginf (x + 1, y + 1)) - (Ginf (x, y) - Ginf (x + 1, y))|
              ≤ (n : ℝ) * (2000000 / (max |(x : ℝ)| (y : ℝ)) ^ 3) := mul_le_mul_of_nonneg_left hsd hn_pos.le
            _ = 2000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by ring
            _ ≤ 4000000 * (n : ℝ) / (max |(x : ℝ)| (y : ℝ)) ^ 3 :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
        exact edge_outer_bound hβ0 hβ1 (a := u (x, y) - u (x + 1, y)) (b := u (x, y + 1) - u (x + 1, y + 1))
          (by dsimp [drH, r]; push_cast; ring) (by dsimp [drH, r]; push_cast; ring)
          (hAcell_nn x y) herr_bd hg_bd
    have hsplit_sum : ∑ Y ∈ Ico ((m : ℤ) * 0) ((m : ℤ) * ((Tc : ℤ) + 3)),
          ∑ X ∈ Ico ((m : ℤ) * (-((Tc : ℤ) + 2))) ((m : ℤ) * ((Tc : ℤ) + 3)), Fh X Y ≤
        (m : ℝ) ^ 2 * ∑ x ∈ Ix, ∑ y ∈ Iy, Icell x y +
        (m : ℝ) ^ 2 * ∑ y ∈ Ico (0 : ℤ) ((Tc : ℤ) + 4), ∑ x ∈ Ix, drH x y ^ 2 +
        2 * (m : ℝ) ^ 2 * ∑ x ∈ Ix, ∑ y ∈ Iy, Acell x y ^ 2 +
        3 * (m : ℝ) ^ 2 * ∑ x ∈ Ix, ∑ y ∈ Iy, Acell x y * (|drH x y| + |drH x (y + 1)|) := by
      rw [sum_Ico_mul_split' hm 0 ((Tc : ℤ) + 3) (by omega)]
      simp_rw [sum_Ico_mul_split' hm (-((Tc : ℤ) + 2)) ((Tc : ℤ) + 3) (by omega)]
      have h1 : ∑ y ∈ Iy, ∑ j ∈ range m, ∑ x ∈ Ix, ∑ i ∈ range m,
            Fh ((m : ℤ) * x + (i : ℤ)) ((m : ℤ) * y + (j : ℤ)) ≤
          ∑ y ∈ Iy, ∑ j ∈ range m, ∑ x ∈ Ix, ∑ _i ∈ range m,
            (Icell x y +
             ((((m : ℤ) - (j : ℤ) : ℤ) : ℝ) / (m : ℝ) * drH x y ^ 2 + ((j : ℤ) : ℝ) / (m : ℝ) * drH x (y + 1) ^ 2) +
             2 * Acell x y ^ 2 + 3 * Acell x y * (|drH x y| + |drH x (y + 1)|)) :=
        Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun j hj =>
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun i hi => hptH y hy j hj x hx i hi
      refine h1.trans ?_
      have hsum_j_eq : (∑ j ∈ range m, (((m : ℤ) - (j : ℤ) : ℤ) : ℝ)) + (∑ j ∈ range m, ((j : ℤ) : ℝ)) = (m : ℝ) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        have ht : ∀ j ∈ range m, (((m : ℤ) - (j : ℤ) : ℤ) : ℝ) + ((j : ℤ) : ℝ) = (m : ℝ) := fun j _ => by push_cast; ring
        rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
      have hinner : ∀ y ∈ Iy,
          ∑ j ∈ range m, ∑ x ∈ Ix, ∑ _i ∈ range m,
            (Icell x y +
             ((((m : ℤ) - (j : ℤ) : ℤ) : ℝ) / (m : ℝ) * drH x y ^ 2 + ((j : ℤ) : ℝ) / (m : ℝ) * drH x (y + 1) ^ 2) +
             2 * Acell x y ^ 2 + 3 * Acell x y * (|drH x y| + |drH x (y + 1)|)) =
          (m : ℝ) ^ 2 * (∑ x ∈ Ix, Icell x y) +
          ((∑ j ∈ range m, (((m : ℤ) - (j : ℤ) : ℤ) : ℝ)) * (∑ x ∈ Ix, drH x y ^ 2) +
           (∑ j ∈ range m, ((j : ℤ) : ℝ)) * (∑ x ∈ Ix, drH x (y + 1) ^ 2)) +
          2 * (m : ℝ) ^ 2 * (∑ x ∈ Ix, Acell x y ^ 2) +
          3 * (m : ℝ) ^ 2 * (∑ x ∈ Ix, Acell x y * (|drH x y| + |drH x (y + 1)|)) := by
        intro y _
        have hstep : ∀ j ∈ range m,
            ∑ x ∈ Ix, ∑ _i ∈ range m,
              (Icell x y +
               ((((m : ℤ) - (j : ℤ) : ℤ) : ℝ) / (m : ℝ) * drH x y ^ 2 + ((j : ℤ) : ℝ) / (m : ℝ) * drH x (y + 1) ^ 2) +
               2 * Acell x y ^ 2 + 3 * Acell x y * (|drH x y| + |drH x (y + 1)|)) =
            (m : ℝ) * (∑ x ∈ Ix, Icell x y) +
            ((((m : ℤ) - (j : ℤ) : ℤ) : ℝ) * (∑ x ∈ Ix, drH x y ^ 2) +
             ((j : ℤ) : ℝ) * (∑ x ∈ Ix, drH x (y + 1) ^ 2)) +
            2 * (m : ℝ) * (∑ x ∈ Ix, Acell x y ^ 2) +
            3 * (m : ℝ) * (∑ x ∈ Ix, Acell x y * (|drH x y| + |drH x (y + 1)|)) := by
          intro j _
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hdist : ∀ x : ℤ, (m : ℝ) *
              (Icell x y +
               ((((m : ℤ) - (j : ℤ) : ℤ) : ℝ) / (m : ℝ) * drH x y ^ 2 + ((j : ℤ) : ℝ) / (m : ℝ) * drH x (y + 1) ^ 2) +
               2 * Acell x y ^ 2 + 3 * Acell x y * (|drH x y| + |drH x (y + 1)|)) =
              (m : ℝ) * Icell x y +
              ((((m : ℤ) - (j : ℤ) : ℤ) : ℝ) * drH x y ^ 2 + ((j : ℤ) : ℝ) * drH x (y + 1) ^ 2) +
              (2 * (m : ℝ)) * Acell x y ^ 2 +
              (3 * (m : ℝ)) * (Acell x y * (|drH x y| + |drH x (y + 1)|)) := fun x => by
            field_simp [hm_pos.ne']
          rw [Finset.sum_congr rfl fun x _ => hdist x, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.sum_mul, ← Finset.sum_mul]
        ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      have hcomm1 : ∑ y ∈ Iy, ∑ x ∈ Ix, Icell x y = ∑ x ∈ Ix, ∑ y ∈ Iy, Icell x y := Finset.sum_comm
      have hcomm2 : ∑ y ∈ Iy, ∑ x ∈ Ix, Acell x y ^ 2 = ∑ x ∈ Ix, ∑ y ∈ Iy, Acell x y ^ 2 := Finset.sum_comm
      have hcomm3 : ∑ y ∈ Iy, ∑ x ∈ Ix, Acell x y * (|drH x y| + |drH x (y + 1)|) =
          ∑ x ∈ Ix, ∑ y ∈ Iy, Acell x y * (|drH x y| + |drH x (y + 1)|) := Finset.sum_comm
      rw [hcomm1, hcomm2, hcomm3]
      have hsub1 : Iy ⊆ Ico (0 : ℤ) ((Tc : ℤ) + 4) := fun z hz => by simp only [Iy, mem_Ico] at hz ⊢; omega
      have hle_a : ∑ y ∈ Iy, ∑ x ∈ Ix, drH x y ^ 2 ≤
          ∑ y ∈ Ico (0 : ℤ) ((Tc : ℤ) + 4), ∑ x ∈ Ix, drH x y ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hle_b : ∑ y ∈ Iy, ∑ x ∈ Ix, drH x (y + 1) ^ 2 ≤
          ∑ y ∈ Ico (0 : ℤ) ((Tc : ℤ) + 4), ∑ x ∈ Ix, drH x y ^ 2 := by
        have hsh : ∑ y ∈ Iy, ∑ x ∈ Ix, drH x (y + 1) ^ 2 =
            ∑ y ∈ Ico (1 : ℤ) ((Tc : ℤ) + 4), ∑ x ∈ Ix, drH x y ^ 2 := by
          refine Finset.sum_bij (fun y _ => y + 1) ?_ ?_ ?_ ?_
          · intro y hy; simp only [Iy, mem_Ico] at hy ⊢; omega
          · intro y₁ _ y₂ _ h; omega
          · intro y hy; refine ⟨y - 1, ?_, by omega⟩; simp only [Iy, mem_Ico] at hy ⊢; omega
          · intro y _; rfl
        rw [hsh]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        intro z hz; simp only [mem_Ico] at hz ⊢; omega
      have hw1_nn : 0 ≤ ∑ j ∈ range m, (((m : ℤ) - (j : ℤ) : ℤ) : ℝ) :=
        Finset.sum_nonneg fun j hj => by exact_mod_cast (by have := mem_range.mp hj; omega : (0 : ℤ) ≤ (m : ℤ) - (j : ℤ))
      have hw2_nn : 0 ≤ ∑ j ∈ range m, ((j : ℤ) : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      have hcomb : (∑ j ∈ range m, (((m : ℤ) - (j : ℤ) : ℤ) : ℝ)) * (∑ y ∈ Iy, ∑ x ∈ Ix, drH x y ^ 2) +
          (∑ j ∈ range m, ((j : ℤ) : ℝ)) * (∑ y ∈ Iy, ∑ x ∈ Ix, drH x (y + 1) ^ 2) ≤
          (m : ℝ) ^ 2 * ∑ y ∈ Ico (0 : ℤ) ((Tc : ℤ) + 4), ∑ x ∈ Ix, drH x y ^ 2 := by
        calc _ ≤ (∑ j ∈ range m, (((m : ℤ) - (j : ℤ) : ℤ) : ℝ)) *
              (∑ y ∈ Ico (0 : ℤ) ((Tc : ℤ) + 4), ∑ x ∈ Ix, drH x y ^ 2) +
            (∑ j ∈ range m, ((j : ℤ) : ℝ)) *
              (∑ y ∈ Ico (0 : ℤ) ((Tc : ℤ) + 4), ∑ x ∈ Ix, drH x y ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hle_a hw1_nn) (mul_le_mul_of_nonneg_left hle_b hw2_nn)
          _ = ((∑ j ∈ range m, (((m : ℤ) - (j : ℤ) : ℤ) : ℝ)) + (∑ j ∈ range m, ((j : ℤ) : ℝ))) * (∑ y ∈ Ico (0:ℤ) ((Tc:ℤ)+4), ∑ x ∈ Ix, drH x y ^ 2) := by ring
          _ = _ := by rw [hsum_j_eq]
      linarith
    -- Relate coarse horizontal `drH` sum to `vedges (Tc + 5)` (note row `y = 0` has `r (x, 0) = 0`)
    have hH_coarse : ∑ y ∈ Ico (0 : ℤ) ((Tc : ℤ) + 4), ∑ x ∈ Ix, drH x y ^ 2 ≤
        ∑ e ∈ vedges (((Tc + 4 : ℕ) : ℤ) + 1), (rgrad r e) ^ 2 := by
      have hrow0 : ∑ x ∈ Ix, drH x 0 ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have h1 : u (x, 0) = 0 := hRu _ (by simp [RotorDual.verts])
        have h2 : u (x + 1, 0) = 0 := hRu _ (by simp [RotorDual.verts])
        simp [drH, r, h1, h2, Ginf_zero (p := (x, 0)) le_rfl, Ginf_zero (p := (x + 1, 0)) le_rfl]
      have hsplit0 : Ico (0 : ℤ) ((Tc : ℤ) + 4) = insert 0 (Ico (1 : ℤ) ((Tc : ℤ) + 4)) := by
        ext z; simp only [mem_Ico, mem_insert]; omega
      rw [hsplit0, Finset.sum_insert (by simp only [mem_Ico]; omega), hrow0, zero_add]
      have hprod : ∑ e ∈ vedges (((Tc + 4 : ℕ) : ℤ) + 1), (rgrad r e) ^ 2 =
          ∑ x ∈ Icc (-(((Tc + 4 : ℕ) : ℤ) + 1)) (((Tc + 4 : ℕ) : ℤ) + 1),
            ∑ y ∈ Icc (0 : ℤ) ((Tc + 4 : ℕ) : ℤ), drH x (y + 1) ^ 2 := by
        simp only [vedges, Finset.sum_product, Finset.sum_singleton, rgrad, Bool.false_eq_true, ↓reduceIte, drH]
        congr 1; ext z; simp
      conv_rhs => rw [hprod, Finset.sum_comm]
      have hsh : ∑ y ∈ Icc (0 : ℤ) ((Tc + 4 : ℕ) : ℤ),
            ∑ x ∈ Icc (-(((Tc + 4 : ℕ) : ℤ) + 1)) (((Tc + 4 : ℕ) : ℤ) + 1), drH x (y + 1) ^ 2 =
          ∑ y ∈ Icc (1 : ℤ) ((Tc : ℤ) + 5), ∑ x ∈ Icc (-((Tc : ℤ) + 5)) ((Tc : ℤ) + 5), drH x y ^ 2 := by
        refine Finset.sum_bij (fun y _ => y + 1) ?_ ?_ ?_ ?_
        · intro y hy; simp only [mem_Icc] at hy ⊢; push_cast at hy; omega
        · intro y₁ _ y₂ _ h; omega
        · intro y hy; refine ⟨y - 1, ?_, by omega⟩; simp only [mem_Icc] at hy ⊢; push_cast; omega
        · intro y _
          have h1 : -(((Tc + 4 : ℕ) : ℤ) + 1) = -((Tc : ℤ) + 5) := by push_cast; omega
          have h2 : (((Tc + 4 : ℕ) : ℤ) + 1) = (Tc : ℤ) + 5 := by push_cast; omega
          rw [h1, h2]
      rw [hsh]
      have hsubY : Ico (1 : ℤ) ((Tc : ℤ) + 4) ⊆ Icc (1 : ℤ) ((Tc : ℤ) + 5) := fun z hz => by simp only [mem_Ico, mem_Icc] at hz ⊢; omega
      have hsubX : Ix ⊆ Icc (-((Tc : ℤ) + 5)) ((Tc : ℤ) + 5) := fun z hz => by simp only [Ix, mem_Ico, mem_Icc] at hz ⊢; omega
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsubY fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).trans ?_
      exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hsubX fun _ _ _ => sq_nonneg _
    have hH_cross : ∑ x ∈ Ix, ∑ y ∈ Iy, Acell x y * (|drH x y| + |drH x (y + 1)|) ≤
        (2 * 10 ^ 9 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) / (K : ℝ) ^ 2 := by
      rw [← Finset.sum_product']
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Ix ×ˢ Iy) (fun p : Pt => Acell p.1 p.2)
        (fun p : Pt => |drH p.1 p.2| + |drH p.1 (p.2 + 1)|)
      have hA2 : ∑ p ∈ Ix ×ˢ Iy, Acell p.1 p.2 ^ 2 ≤ (16 * 10 ^ 14 : ℝ) * (n : ℝ) ^ 2 / (K : ℝ) ^ 4 := by
        rw [Finset.sum_product]; exact hAcell_sq_sum
      have hR2 : ∑ p ∈ Ix ×ˢ Iy, (|drH p.1 p.2| + |drH p.1 (p.2 + 1)|) ^ 2 ≤ 1600 * (n : ℝ) := by
        have hpt : ∀ p ∈ Ix ×ˢ Iy, (|drH p.1 p.2| + |drH p.1 (p.2 + 1)|) ^ 2 ≤
            2 * drH p.1 p.2 ^ 2 + 2 * drH p.1 (p.2 + 1) ^ 2 := fun p _ => by
          have h1 : |drH p.1 p.2| ^ 2 = drH p.1 p.2 ^ 2 := sq_abs _
          have h2 : |drH p.1 (p.2 + 1)| ^ 2 = drH p.1 (p.2 + 1) ^ 2 := sq_abs _
          nlinarith [sq_nonneg (|drH p.1 p.2| - |drH p.1 (p.2 + 1)|)]
        have h1 : ∑ p ∈ Ix ×ˢ Iy, (|drH p.1 p.2| + |drH p.1 (p.2 + 1)|) ^ 2 ≤
            2 * (∑ y ∈ Iy, ∑ x ∈ Ix, drH x y ^ 2) + 2 * (∑ y ∈ Iy, ∑ x ∈ Ix, drH x (y + 1) ^ 2) := by
          calc _ ≤ ∑ p ∈ Ix ×ˢ Iy, (2 * drH p.1 p.2 ^ 2 + 2 * drH p.1 (p.2 + 1) ^ 2) := Finset.sum_le_sum hpt
            _ = 2 * (∑ p ∈ Ix ×ˢ Iy, drH p.1 p.2 ^ 2) + 2 * (∑ p ∈ Ix ×ˢ Iy, drH p.1 (p.2 + 1) ^ 2) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ = 2 * (∑ x ∈ Ix, ∑ y ∈ Iy, drH x y ^ 2) + 2 * (∑ x ∈ Ix, ∑ y ∈ Iy, drH x (y + 1) ^ 2) := by
                rw [Finset.sum_product, Finset.sum_product]
            _ = _ := by rw [Finset.sum_comm (s := Ix), Finset.sum_comm (s := Ix)]
        have hsub1 : Iy ⊆ Ico (0 : ℤ) ((Tc : ℤ) + 4) := fun z hz => by simp only [Iy, mem_Ico] at hz ⊢; omega
        have ha : ∑ y ∈ Iy, ∑ x ∈ Ix, drH x y ^ 2 ≤ deficit n := by
          have h1' := Finset.sum_le_sum_of_subset_of_nonneg hsub1 (f := fun y => ∑ x ∈ Ix, drH x y ^ 2)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          have h2' : 0 ≤ ∑ e ∈ hedges (((Tc + 4 : ℕ) : ℤ) + 1), (rgrad r e) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith [hH_coarse, hcoarse_split]
        have hb : ∑ y ∈ Iy, ∑ x ∈ Ix, drH x (y + 1) ^ 2 ≤ deficit n := by
          have hsh : ∑ y ∈ Iy, ∑ x ∈ Ix, drH x (y + 1) ^ 2 =
              ∑ y ∈ Ico (1 : ℤ) ((Tc : ℤ) + 4), ∑ x ∈ Ix, drH x y ^ 2 := by
            refine Finset.sum_bij (fun y _ => y + 1) ?_ ?_ ?_ ?_
            · intro y hy; simp only [Iy, mem_Ico] at hy ⊢; omega
            · intro y₁ _ y₂ _ h; omega
            · intro y hy; refine ⟨y - 1, ?_, by omega⟩; simp only [Iy, mem_Ico] at hy ⊢; omega
            · intro y _; rfl
          rw [hsh]
          have h1' : ∑ y ∈ Ico (1 : ℤ) ((Tc : ℤ) + 4), ∑ x ∈ Ix, drH x y ^ 2 ≤
              ∑ y ∈ Ico (0 : ℤ) ((Tc : ℤ) + 4), ∑ x ∈ Ix, drH x y ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => by simp only [mem_Ico] at hz ⊢; omega)
              fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          have h2' : 0 ≤ ∑ e ∈ hedges (((Tc + 4 : ℕ) : ℤ) + 1), (rgrad r e) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith [hH_coarse, hcoarse_split]
        linarith
      have hsq_bd : (∑ p ∈ Ix ×ˢ Iy, Acell p.1 p.2 * (|drH p.1 p.2| + |drH p.1 (p.2 + 1)|)) ^ 2 ≤
          ((2 * 10 ^ 9 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) / (K : ℝ) ^ 2) ^ 2 := by
        have hnn1 : 0 ≤ ∑ p ∈ Ix ×ˢ Iy, (|drH p.1 p.2| + |drH p.1 (p.2 + 1)|) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hprod_le : (∑ p ∈ Ix ×ˢ Iy, Acell p.1 p.2 ^ 2) *
            (∑ p ∈ Ix ×ˢ Iy, (|drH p.1 p.2| + |drH p.1 (p.2 + 1)|) ^ 2) ≤
            ((16 * 10 ^ 14 : ℝ) * (n : ℝ) ^ 2 / (K : ℝ) ^ 4) * (1600 * (n : ℝ)) :=
          mul_le_mul hA2 hR2 hnn1 (by positivity)
        have hsq_rhs : ((2 * 10 ^ 9 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) / (K : ℝ) ^ 2) ^ 2 =
            (4 * 10 ^ 18 : ℝ) * (n : ℝ) ^ 3 / (K : ℝ) ^ 4 := by
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
        rw [hsq_rhs]
        have hnum : ((16 * 10 ^ 14 : ℝ) * (n : ℝ) ^ 2 / (K : ℝ) ^ 4) * (1600 * (n : ℝ)) =
            (256 * 10 ^ 16 : ℝ) * (n : ℝ) ^ 3 / (K : ℝ) ^ 4 := by ring
        have hle_c : (256 * 10 ^ 16 : ℝ) * (n : ℝ) ^ 3 / (K : ℝ) ^ 4 ≤
            (4 * 10 ^ 18 : ℝ) * (n : ℝ) ^ 3 / (K : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right (by nlinarith [pow_pos hn_pos 3]) (by positivity)
        linarith
      exact le_of_sq_le_sq hsq_bd (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hIcell_sum (sq_nonneg (m : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hH_coarse (sq_nonneg (m : ℝ))
    have h3 := mul_le_mul_of_nonneg_left hAcell_sq_sum (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) ^ 2)
    have h4 := mul_le_mul_of_nonneg_left hH_cross (by positivity : (0 : ℝ) ≤ 3 * (m : ℝ) ^ 2)
    have h3' : 2 * (m : ℝ) ^ 2 * ((16 * 10 ^ 14 : ℝ) * (n : ℝ) ^ 2 / (K : ℝ) ^ 4) ≤
        (4 * 10 ^ 15 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (K : ℝ) ^ 4 := by
      have heq : 2 * (m : ℝ) ^ 2 * ((16 * 10 ^ 14 : ℝ) * (n : ℝ) ^ 2 / (K : ℝ) ^ 4) =
          (32 * 10 ^ 14 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (K : ℝ) ^ 4 := by ring
      rw [heq]; exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (m : ℝ), sq_nonneg (n : ℝ)]) (by positivity)
    have h4' : 3 * (m : ℝ) ^ 2 * ((2 * 10 ^ 9 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) / (K : ℝ) ^ 2) ≤
        (10 ^ 10 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) / (K : ℝ) ^ 2 := by
      have heq : 3 * (m : ℝ) ^ 2 * ((2 * 10 ^ 9 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) / (K : ℝ) ^ 2) =
          (6 * 10 ^ 9 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) / (K : ℝ) ^ 2 := by ring
      rw [heq]; exact div_le_div_of_nonneg_right (by gcongr;norm_num : (6 * 10 ^ 9 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) ≤ (10 ^ 10 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ)) (by positivity)
    linarith [hle_box, hsplit_sum]
  -- Combine Part 1 + Part 2 + Tail and divide by `m² * n`
  have hsum_all : ∑ e ∈ edges ((T : ℤ) + 1), (phi (rgrad w e) - (rgrad w e) ^ 2) +
      ∑ e ∈ edges ((T : ℤ) + 1), (rgrad (fun p => w p - ((m ^ 2 * n : ℕ) : ℝ) * Ginf p) e) ^ 2 =
      (∑ e ∈ hedges ((T : ℤ) + 1), ((phi (rgrad w e) - (rgrad w e) ^ 2) +
        (rgrad (fun p => w p - ((m ^ 2 * n : ℕ) : ℝ) * Ginf p) e) ^ 2)) +
      (∑ e ∈ vedges ((T : ℤ) + 1), ((phi (rgrad w e) - (rgrad w e) ^ 2) +
        (rgrad (fun p => w p - ((m ^ 2 * n : ℕ) : ℝ) * Ginf p) e) ^ 2)) := by
    rw [← Finset.sum_add_distrib, edges, Finset.sum_union hdisjT]
  have hmain_bound : deficit (m ^ 2 * n) ≤
      (m : ℝ) ^ 2 * deficit n +
      21 * (m : ℝ) ^ 2 * (K : ℝ) ^ 2 +
      (8 * 10 ^ 15 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (K : ℝ) ^ 4 +
      (2 * 10 ^ 10 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) / (K : ℝ) ^ 2 := by
    have hm_coarse : (m : ℝ) ^ 2 * (∑ e ∈ hedges (((Tc + 4 : ℕ) : ℤ) + 1), (rgrad r e) ^ 2) +
        (m : ℝ) ^ 2 * (∑ e ∈ vedges (((Tc + 4 : ℕ) : ℤ) + 1), (rgrad r e) ^ 2) ≤
        (m : ℝ) ^ 2 * deficit n := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hcoarse_split (sq_nonneg _)
    rw [hsum_all] at hup
    linear_combination hup + hPartV + hPartH + hT_big + hm_coarse
  have hcast_den : ((m ^ 2 * n : ℕ) : ℝ) = (m : ℝ) ^ 2 * (n : ℝ) := by push_cast; ring
  rw [hcast_den, div_le_iff₀ hm2n_pos]
  have hrhs : (deficit n / (n : ℝ) +
      (10 ^ 16 : ℝ) * ((K : ℝ) ^ 2 / (n : ℝ) + (n : ℝ) / (K : ℝ) ^ 4 + Real.sqrt (n : ℝ) / (K : ℝ) ^ 2)) *
      ((m : ℝ) ^ 2 * (n : ℝ)) =
      (m : ℝ) ^ 2 * deficit n +
      (10 ^ 16 : ℝ) * (m : ℝ) ^ 2 * (K : ℝ) ^ 2 +
      (10 ^ 16 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (K : ℝ) ^ 4 +
      (10 ^ 16 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) / (K : ℝ) ^ 2 := by
    field_simp [hn_pos.ne', hK_pos.ne']; ring
  rw [hrhs]
  have hc1 : 21 * (m : ℝ) ^ 2 * (K : ℝ) ^ 2 ≤ (10 ^ 16 : ℝ) * (m : ℝ) ^ 2 * (K : ℝ) ^ 2 := by gcongr; norm_num
  have hc2 : (8 * 10 ^ 15 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (K : ℝ) ^ 4 ≤
      (10 ^ 16 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (K : ℝ) ^ 4 :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (m : ℝ), sq_nonneg (n : ℝ)]) (by positivity)
  have hc3 : (2 * 10 ^ 10 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) / (K : ℝ) ^ 2 ≤
      (10 ^ 16 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) / (K : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by
      have hnn : 0 ≤ (m : ℝ) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by positivity
      linarith) (by positivity)
  exact hmain_bound.trans (add_le_add (add_le_add (add_le_add le_rfl hc1) hc2) hc3)

end RotorLog
end

#print axioms RotorLog.deficit_renorm_le
