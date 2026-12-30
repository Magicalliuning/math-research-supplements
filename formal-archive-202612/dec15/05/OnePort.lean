import Mathlib

/-!
Local verification for the one-port monotonicity argument.
The rank interface, elementary powerset lemmas and finite FKG below are taken
from the project's RandomClusterMatroid.lean (Round 8, sha256 f00cdbfc1083...,
lines 737–795, 1215–1276, 5935–6101). New proofs start at "Port calculus".
Only this small standalone file is needed for replay.
-/
open Finset
open scoped BigOperators
namespace OnePort

/-- A finite-rank matroid on ground type `E` specified by its rank function on finite subsets. -/
structure RankMatroid (E : Type*) [DecidableEq E] where
  r : Finset E → ℕ
  r_empty : r ∅ = 0
  r_mono : ∀ ⦃A B : Finset E⦄, A ⊆ B → r A ≤ r B
  r_unit : ∀ (A : Finset E) (e : E), r (insert e A) ≤ r A + 1
  r_submod : ∀ (A B : Finset E), r (A ∪ B) + r (A ∩ B) ≤ r A + r B

namespace RankMatroid

variable {E : Type*} [DecidableEq E] (M : RankMatroid E)

lemma r_le_card (A : Finset E) : M.r A ≤ A.card := by
  induction A using Finset.induction_on with
  | empty => simp [M.r_empty]
  | @insert e A he ih =>
    rw [Finset.card_insert_of_notMem he]
    exact (M.r_unit A e).trans (Nat.add_le_add_right ih 1)

lemma r_le_add_card (A B : Finset E) : M.r (A ∪ B) ≤ M.r A + B.card := by
  have h := M.r_submod A B
  have hB : M.r B ≤ B.card := M.r_le_card B
  omega

/-- Closure membership predicate `e ∈ cl_M(A)`. -/
def inCl (e : E) (A : Finset E) : Prop :=
  M.r (insert e A) = M.r A

instance (e : E) (A : Finset E) : Decidable (M.inCl e A) :=
  inferInstanceAs (Decidable (M.r (insert e A) = M.r A))

lemma inCl_iff (e : E) (A : Finset E) :
    M.inCl e A ↔ M.r (insert e A) = M.r A := Iff.rfl

lemma inCl_self {e : E} {A : Finset E} (he : e ∈ A) : M.inCl e A := by
  rw [inCl, Finset.insert_eq_of_mem he]

lemma inCl_mono {e : E} {A B : Finset E} (hAB : A ⊆ B) (h : M.inCl e A) : M.inCl e B := by
  have hsub := M.r_submod (insert e A) B
  have hunion : (insert e A) ∪ B = insert e B := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    have hx := @hAB x
    tauto
  have hinter : A ⊆ (insert e A) ∩ B := fun x hx =>
    Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx, hAB hx⟩
  have hr1 : M.r A ≤ M.r ((insert e A) ∩ B) := M.r_mono hinter
  have hr2 : M.r B ≤ M.r (insert e B) := M.r_mono (Finset.subset_insert e B)
  rw [hunion] at hsub
  rw [inCl] at h ⊢
  omega

lemma inCl_insert_of_inCl {e f : E} {A : Finset E}
    (hf : M.inCl f A) (he : M.inCl e (insert f A)) : M.inCl e A := by
  have h1 : M.r A ≤ M.r (insert e A) := M.r_mono (Finset.subset_insert e A)
  have h2 : M.r (insert e A) ≤ M.r (insert e (insert f A)) :=
    M.r_mono (Finset.insert_subset_insert e (Finset.subset_insert f A))
  rw [inCl] at hf he ⊢
  omega
end RankMatroid

private lemma sum_powerset_erase {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (H : Finset α) {e : α} (he : e ∈ H) (f : Finset α → M) :
    ∑ S ∈ H.powerset, f S = ∑ T ∈ (H.erase e).powerset, (f (insert e T) + f T) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not H.powerset (fun S => e ∈ S) f]
  have h1 :
      ∑ S ∈ H.powerset with e ∈ S, f S = ∑ T ∈ (H.erase e).powerset, f (insert e T) := by
    refine Finset.sum_bij (fun S hS => S.erase e) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      rw [Finset.mem_powerset]
      exact Finset.erase_subset_erase e hS.1
    · intro S₁ h₁ S₂ h₂ heq
      rw [Finset.mem_filter] at h₁ h₂
      have h1' := Finset.insert_erase h₁.2
      have h2' := Finset.insert_erase h₂.2
      rw [← h1', ← h2', heq]
    · intro T hT
      rw [Finset.mem_powerset] at hT
      refine ⟨insert e T, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset_iff.mpr ⟨he, hT.trans (Finset.erase_subset e H)⟩,
          Finset.mem_insert_self e T⟩
      · exact Finset.erase_insert fun hmem => (Finset.mem_erase.mp (hT hmem)).1 rfl
    · intro S hS
      rw [Finset.mem_filter] at hS
      rw [Finset.insert_erase hS.2]
  have h2 : ∑ S ∈ H.powerset with e ∉ S, f S = ∑ T ∈ (H.erase e).powerset, f T := by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hTH, heT⟩ x hx
      exact Finset.mem_erase.mpr ⟨fun h => heT (h ▸ hx), hTH hx⟩
    · intro hT
      exact ⟨hT.trans (Finset.erase_subset e H), fun h => (Finset.mem_erase.mp (hT h)).1 rfl⟩
  rw [h1, h2, Finset.sum_add_distrib]

private lemma sdiff_insert_erase_eq {α : Type*} [DecidableEq α] {H T : Finset α} {f : α}
    (hT : T ⊆ H.erase f) :
    H \ insert f T = (H.erase f) \ T := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨hxH, hnot⟩
    exact ⟨⟨fun h => hnot (Or.inl h), hxH⟩, fun hxT => hnot (Or.inr hxT)⟩
  · rintro ⟨⟨hne, hxH⟩, hxT⟩
    exact ⟨hxH, by rintro (rfl | hx); exact hne rfl; exact hxT hx⟩

private lemma sdiff_of_subset_erase_eq {α : Type*} [DecidableEq α] {H T : Finset α} {f : α}
    (hf : f ∈ H) (hT : T ⊆ H.erase f) :
    H \ T = insert f ((H.erase f) \ T) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨hxH, hxT⟩
    by_cases hxf : x = f
    · exact Or.inl hxf
    · exact Or.inr ⟨⟨hxf, hxH⟩, hxT⟩
  · rintro (rfl | ⟨⟨_, hxH⟩, hxT⟩)
    · exact ⟨hf, fun h => (Finset.mem_erase.mp (hT h)).1 rfl⟩
    · exact ⟨hxH, hxT⟩

open Classical

private lemma real_pow_antitone_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {a b : ℕ}
    (hab : a ≤ b) : x ^ b ≤ x ^ a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [pow_succ]
    have hpow : 0 ≤ x ^ k := pow_nonneg hx0 k
    have hmul : x ^ k * x ≤ x ^ k * 1 := mul_le_mul_of_nonneg_left hx1 hpow
    rw [mul_one] at hmul
    exact hmul.trans ih

/-- Elementary finite-lattice FKG inequality on `H.powerset` by induction on `H`
(reduces log-supermodularity along coordinate marginals via `(p - x)(p - y) ≥ 0`). -/
private theorem fkg_finset_cov {E : Type*} [DecidableEq E]
    (H : Finset E) (w X Y : Finset E → ℝ)
    (hw_pos : ∀ S ∈ H.powerset, 0 < w S)
    (hw_lsm : ∀ A ∈ H.powerset, ∀ B ∈ H.powerset, w A * w B ≤ w (A ∪ B) * w (A ∩ B))
    (hX_mono : ∀ A ∈ H.powerset, ∀ B ∈ H.powerset, A ⊆ B → X A ≤ X B)
    (hY_mono : ∀ A ∈ H.powerset, ∀ B ∈ H.powerset, A ⊆ B → Y A ≤ Y B) :
    (∑ S ∈ H.powerset, w S * X S) * (∑ S ∈ H.powerset, w S * Y S) ≤
      (∑ S ∈ H.powerset, w S) * (∑ S ∈ H.powerset, w S * X S * Y S) := by
  induction H using Finset.induction_on generalizing w X Y with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton]
    ring_nf; exact le_rfl
  | @insert a H₀ ha ih =>
    let w₀ : Finset E → ℝ := fun S => w (insert a S) + w S
    let X₀ : Finset E → ℝ := fun S => (w (insert a S) * X (insert a S) + w S * X S) / w₀ S
    let Y₀ : Finset E → ℝ := fun S => (w (insert a S) * Y (insert a S) + w S * Y S) / w₀ S
    have hmem_H : ∀ S ∈ H₀.powerset, S ∈ (insert a H₀).powerset ∧ insert a S ∈ (insert a H₀).powerset := by
      intro S hS
      simp_rw [Finset.mem_powerset] at hS ⊢
      exact ⟨hS.trans (Finset.subset_insert a H₀), Finset.insert_subset_insert a hS⟩
    have hw₀_pos : ∀ S ∈ H₀.powerset, 0 < w₀ S := fun S hS =>
      add_pos (hw_pos _ (hmem_H S hS).2) (hw_pos _ (hmem_H S hS).1)
    have hw₀_lsm : ∀ A ∈ H₀.powerset, ∀ B ∈ H₀.powerset,
        w₀ A * w₀ B ≤ w₀ (A ∪ B) * w₀ (A ∩ B) := by
      intro A hA B hB
      have hA_sub := Finset.mem_powerset.mp hA
      have hB_sub := Finset.mem_powerset.mp hB
      have hU_sub : A ∪ B ∈ H₀.powerset := Finset.mem_powerset.mpr (Finset.union_subset hA_sub hB_sub)
      have hI_sub : A ∩ B ∈ H₀.powerset :=
        Finset.mem_powerset.mpr (Finset.inter_subset_left.trans hA_sub)
      have h1 := hw_lsm A (hmem_H A hA).1 B (hmem_H B hB).1
      have h2 := hw_lsm (insert a A) (hmem_H A hA).2 (insert a B) (hmem_H B hB).2
      have h3 := hw_lsm A (hmem_H A hA).1 (insert a B) (hmem_H B hB).2
      have h4 := hw_lsm (insert a A) (hmem_H A hA).2 B (hmem_H B hB).1
      have hu2 : insert a A ∪ insert a B = insert a (A ∪ B) := by
        ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have hi2 : insert a A ∩ insert a B = insert a (A ∩ B) := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
      have hu3 : A ∪ insert a B = insert a (A ∪ B) := by
        ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have hi3 : A ∩ insert a B = A ∩ B := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hzA, rfl | hzB⟩
          · exact absurd hzA (fun h => ha (hA_sub h))
          · exact ⟨hzA, hzB⟩
        · rintro ⟨hzA, hzB⟩; exact ⟨hzA, Or.inr hzB⟩
      have hu4 : insert a A ∪ B = insert a (A ∪ B) := by
        ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have hi4 : insert a A ∩ B = A ∩ B := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hzA, hzB⟩
          · exact absurd hzB (fun h => ha (hB_sub h))
          · exact ⟨hzA, hzB⟩
        · rintro ⟨hzA, hzB⟩; exact ⟨Or.inr hzA, hzB⟩
      rw [hu2, hi2] at h2
      rw [hu3, hi3] at h3
      rw [hu4, hi4] at h4
      have hp_pos : 0 < w (insert a (A ∪ B)) * w (A ∩ B) :=
        mul_pos (hw_pos _ (hmem_H _ hU_sub).2) (hw_pos _ (hmem_H _ hI_sub).1)
      have hxy :
          w A * w (insert a B) + w (insert a A) * w B ≤
            w (insert a (A ∪ B)) * w (A ∩ B) + w (A ∪ B) * w (insert a (A ∩ B)) := by
        set x := w A * w (insert a B)
        set y := w (insert a A) * w B
        set p := w (insert a (A ∪ B)) * w (A ∩ B)
        set q := w (A ∪ B) * w (insert a (A ∩ B))
        have hsq : 0 ≤ (p - x) * (p - y) := mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
        have hprod : x * y ≤ p * q := by
          have := mul_le_mul h1 h2 (mul_nonneg (hw_pos _ (hmem_H A hA).2).le (hw_pos _ (hmem_H B hB).2).le)
            (mul_nonneg (hw_pos _ (hmem_H _ hU_sub).1).le (hw_pos _ (hmem_H _ hI_sub).1).le)
          linarith
        nlinarith
      dsimp only [w₀]
      linarith
    have hmono_marg : ∀ (Z : Finset E → ℝ),
        (∀ A ∈ (insert a H₀).powerset, ∀ B ∈ (insert a H₀).powerset, A ⊆ B → Z A ≤ Z B) →
        ∀ A ∈ H₀.powerset, ∀ B ∈ H₀.powerset, A ⊆ B →
          (w (insert a A) * Z (insert a A) + w A * Z A) / w₀ A ≤
            (w (insert a B) * Z (insert a B) + w B * Z B) / w₀ B := by
      intro Z hZm A hA B hB hAB
      have hA_sub := Finset.mem_powerset.mp hA
      have hB_sub := Finset.mem_powerset.mp hB
      have hAaB := hw_lsm (insert a A) (hmem_H A hA).2 B (hmem_H B hB).1
      have hu : insert a A ∪ B = insert a B := by
        rw [Finset.insert_union, Finset.union_eq_right.mpr hAB]
      have hi : insert a A ∩ B = A := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hzA, hzB⟩
          · exact absurd hzB (fun h => ha (hB_sub h))
          · exact hzA
        · intro hzA; exact ⟨Or.inr hzA, hAB hzA⟩
      rw [hu, hi] at hAaB
      rw [mul_comm (w (insert a B)) (w A)] at hAaB
      have hZa : Z A ≤ Z (insert a A) := hZm _ (hmem_H A hA).1 _ (hmem_H A hA).2 (Finset.subset_insert a A)
      have hZAB : Z A ≤ Z B := hZm _ (hmem_H A hA).1 _ (hmem_H B hB).1 hAB
      have hZABa : Z (insert a A) ≤ Z (insert a B) :=
        hZm _ (hmem_H A hA).2 _ (hmem_H B hB).2 (Finset.insert_subset_insert a hAB)
      have hwA_pos := hw_pos A (hmem_H A hA).1
      have hwAa_pos := hw_pos (insert a A) (hmem_H A hA).2
      have hwB_pos := hw_pos B (hmem_H B hB).1
      have hwBa_pos := hw_pos (insert a B) (hmem_H B hB).2
      rw [div_le_div_iff₀ (hw₀_pos A hA) (hw₀_pos B hB)]
      dsimp only [w₀]
      have hd1 : 0 ≤ (w A * w (insert a B) - w (insert a A) * w B) * (Z (insert a A) - Z A) :=
        mul_nonneg (sub_nonneg.mpr hAaB) (sub_nonneg.mpr hZa)
      have hd2 : 0 ≤ w A * w B * (Z B - Z A) + w (insert a A) * w B * (Z B - Z A) +
          w A * w (insert a B) * (Z (insert a B) - Z (insert a A)) +
          w (insert a A) * w (insert a B) * (Z (insert a B) - Z (insert a A)) := by
        nlinarith [mul_nonneg hwA_pos.le hwB_pos.le, mul_nonneg hwAa_pos.le hwB_pos.le,
          mul_nonneg hwA_pos.le hwBa_pos.le, mul_nonneg hwAa_pos.le hwBa_pos.le]
      linarith
    have ih_H0 := ih w₀ X₀ Y₀ hw₀_pos hw₀_lsm (hmono_marg X hX_mono) (hmono_marg Y hY_mono)
    have hsplit : ∀ (g : Finset E → ℝ),
        ∑ S ∈ (insert a H₀).powerset, g S = ∑ S ∈ H₀.powerset, (g (insert a S) + g S) := fun g => by
      rw [sum_powerset_erase (insert a H₀) (Finset.mem_insert_self a H₀) g, Finset.erase_insert ha]
    have hZ_eq : ∑ S ∈ (insert a H₀).powerset, w S = ∑ S ∈ H₀.powerset, w₀ S := hsplit w
    have hZX_eq : ∑ S ∈ (insert a H₀).powerset, w S * X S = ∑ S ∈ H₀.powerset, w₀ S * X₀ S := by
      rw [hsplit (fun S => w S * X S)]
      refine Finset.sum_congr rfl fun S hS => ?_
      dsimp only [X₀]
      rw [mul_div_cancel₀ _ (hw₀_pos S hS).ne']
    have hZY_eq : ∑ S ∈ (insert a H₀).powerset, w S * Y S = ∑ S ∈ H₀.powerset, w₀ S * Y₀ S := by
      rw [hsplit (fun S => w S * Y S)]
      refine Finset.sum_congr rfl fun S hS => ?_
      dsimp only [Y₀]
      rw [mul_div_cancel₀ _ (hw₀_pos S hS).ne']
    have hZXY_le :
        ∑ S ∈ H₀.powerset, w₀ S * X₀ S * Y₀ S ≤
          ∑ S ∈ (insert a H₀).powerset, w S * X S * Y S := by
      rw [hsplit (fun S => w S * X S * Y S)]
      refine Finset.sum_le_sum fun S hS => ?_
      have hpos := hw₀_pos S hS
      have hXm : X S ≤ X (insert a S) :=
        hX_mono _ (hmem_H S hS).1 _ (hmem_H S hS).2 (Finset.subset_insert a S)
      have hYm : Y S ≤ Y (insert a S) :=
        hY_mono _ (hmem_H S hS).1 _ (hmem_H S hS).2 (Finset.subset_insert a S)
      have h2 : 0 ≤ w S * w (insert a S) * ((X (insert a S) - X S) * (Y (insert a S) - Y S)) :=
        mul_nonneg (mul_nonneg (hw_pos S (hmem_H S hS).1).le (hw_pos _ (hmem_H S hS).2).le)
          (mul_nonneg (sub_nonneg.mpr hXm) (sub_nonneg.mpr hYm))
      dsimp only [X₀, Y₀]
      have hw₀_ne : w₀ S ≠ 0 := hpos.ne'
      rw [mul_div_cancel₀ _ hw₀_ne, mul_div_assoc', div_le_iff₀ hpos]
      dsimp only [w₀] at hpos ⊢
      nlinarith
    have hZ_nonneg : 0 ≤ ∑ S ∈ H₀.powerset, w₀ S :=
      Finset.sum_nonneg fun S hS => (hw₀_pos S hS).le
    rw [hZ_eq, hZX_eq, hZY_eq]
    exact ih_H0.trans (mul_le_mul_of_nonneg_left hZXY_le hZ_nonneg)


/-! ## Port calculus -/

variable {E : Type*} [DecidableEq E]

noncomputable def w (M : RankMatroid E) (H S : Finset E) (x : ℝ) :=
  x ^ (M.r S + M.r (H \ S))

noncomputable def bit (M : RankMatroid E) (p : E) (S : Finset E) : ℝ :=
  if M.inCl p S then 1 else 0

noncomputable def linked (M : RankMatroid E) (p f : E) (S : Finset E) : ℝ :=
  if M.inCl p (insert f S) ∧ M.inCl f (insert p S) then 1 else 0

def oddPart (H : Finset E) (F : Finset E → ℝ) (S : Finset E) := F S - F (H \ S)

theorem odd_sum (M : RankMatroid E) (H : Finset E) (F : Finset E → ℝ) (x : ℝ) :
    ∑ S ∈ H.powerset, w M H S x * oddPart H F S = 0 := by
  have hh : ∑ S ∈ H.powerset, w M H S x * F (H \ S) =
            ∑ S ∈ H.powerset, w M H S x * F S := by
    refine Finset.sum_bij (fun S _ => H \ S)
      (fun S _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun S₁ h₁ S₂ h₂ heq => by
        have := congrArg (fun Z => H \ Z) heq
        simpa [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h₁),
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h₂)] using this)
      (fun T hT => ⟨H \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩) ?_
    intro S hS
    simp only [w, Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS),
      add_comm (M.r (H \ S)) (M.r S)]
  simp only [oddPart, mul_sub, Finset.sum_sub_distrib, hh, sub_self]

lemma odd_mono (H : Finset E) (F : Finset E → ℝ)
    (hm : ∀ A B, A ⊆ B → F A ≤ F B) (A B : Finset E) (h : A ⊆ B) :
    oddPart H F A ≤ oddPart H F B :=
  sub_le_sub (hm A B h) (hm _ _ (Finset.sdiff_subset_sdiff Subset.rfl h))

theorem port_correlation (M : RankMatroid E) (H : Finset E) (p f : E)
    {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ ∑ S ∈ H.powerset, w M H S x * oddPart H (linked M p f) S *
      oddPart H (bit M p) S := by
  have hp : ∀ S ∈ H.powerset, 0 < w M H S x := fun _ _ => pow_pos hx _
  have hl : ∀ A ∈ H.powerset, ∀ B ∈ H.powerset, w M H A x * w M H B x ≤
      w M H (A ∪ B) x * w M H (A ∩ B) x := by
    intro A _ B _
    have ha := M.r_submod A B
    have hb := M.r_submod (H \ A) (H \ B)
    have hu : (H \ A) ∪ (H \ B) = H \ (A ∩ B) := by
      ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hi : (H \ A) ∩ (H \ B) = H \ (A ∪ B) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]; tauto
    rw [hu, hi] at hb
    unfold w
    rw [← pow_add, ← pow_add]
    exact real_pow_antitone_of_le_one hx.le hx1 (by omega)
  have hu : ∀ A B, A ⊆ B → linked M p f A ≤ linked M p f B := by
    intro A B h
    unfold linked
    split_ifs with ha hb hb
    · exact le_rfl
    · exact absurd ⟨M.inCl_mono (insert_subset_insert _ h) ha.1,
        M.inCl_mono (insert_subset_insert _ h) ha.2⟩ hb
    · norm_num
    · exact le_rfl
  have hv : ∀ A B, A ⊆ B → bit M p A ≤ bit M p B := by
    intro A B h
    unfold bit
    split_ifs with ha hb hb
    · exact le_rfl
    · exact absurd (M.inCl_mono h ha) hb
    · norm_num
    · exact le_rfl
  have hc := fkg_finset_cov H (fun S => w M H S x)
    (oddPart H (linked M p f)) (oddPart H (bit M p)) hp hl
    (fun A _ B _ => odd_mono H _ hu A B) (fun A _ B _ => odd_mono H _ hv A B)
  rw [odd_sum, zero_mul] at hc
  exact nonneg_of_mul_nonneg_right hc
    (Finset.sum_pos hp ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset H)⟩)

-- Five possibilities in the contraction by S, including parallel nonloops.
inductive Side | none | together | fOnly | pOnly | both

def Side.p : Side → Bool
  | .pOnly | .both => true
  | _ => false
def Side.next : Side → Bool
  | .pOnly | .both | .together => true
  | _ => false
noncomputable def Side.factor (x : ℝ) : Side → ℝ
  | .fOnly | .both => 1
  | _ => x
noncomputable def Side.flag : Side → ℝ
  | .together | .both => 1
  | _ => 0

noncomputable def cost (a b c : ℝ) : Bool → Bool → ℝ
  | false, false => a
  | true, true => c
  | _, _ => b

set_option maxHeartbeats 1200000 in
theorem charge (i j : Side) (x a b c z : ℝ) (hx : 1 ≤ 2*x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : a ≤ 2*x*b)
    (hz1 : z ≤ 1) (hzx : z ≤ x) (hz : 1 ≤ x + z) :
    z*b*(i.flag-j.flag)*((if i.p then (1:ℝ) else 0) - (if j.p then 1 else 0)) ≤
      Side.factor x i * cost a b c i.next j.p +
      Side.factor x j * cost a b c i.p j.next - cost a b c i.p j.p := by
  have xa := mul_le_mul_of_nonneg_right hx ha
  have xb := mul_le_mul_of_nonneg_right hx hb
  have xc := mul_le_mul_of_nonneg_right hx hc
  have yb := mul_le_mul_of_nonneg_right hz1 hb
  have yx := mul_le_mul_of_nonneg_right hzx hb
  have yy := mul_le_mul_of_nonneg_right hz hb
  cases i <;> cases j <;>
    norm_num [Side.p, Side.next, Side.flag, Side.factor, cost] <;> linarith


theorem side_spec (M : RankMatroid E) (p f : E) (S : Finset E) (x : ℝ) :
    ∃ i : Side, decide (M.inCl p S) = i.p ∧ decide (M.inCl p (insert f S)) = i.next ∧
      x ^ M.r (insert f S) = x ^ M.r S * Side.factor x i ∧ linked M p f S = i.flag := by
  by_cases hf : M.inCl f S
  · have he := M.inCl_mono (Finset.subset_insert p S) hf
    have hr := (M.inCl_iff f S).mp hf
    by_cases hp : M.inCl p S
    · have h := M.inCl_mono (Finset.subset_insert f S) hp
      exact ⟨.both, by simp [Side.p, Side.next, Side.factor, Side.flag, linked, hp, he, h, hr]⟩
    · have h : ¬ M.inCl p (insert f S) := fun H => hp (M.inCl_insert_of_inCl hf H)
      exact ⟨.fOnly, by simp [Side.p, Side.next, Side.factor, Side.flag, linked, hp, h, hr]⟩
  · have hr : M.r (insert f S) = M.r S + 1 := by
      have h := M.r_unit S f
      have h' := M.r_mono (Finset.subset_insert f S)
      rw [RankMatroid.inCl] at hf
      omega
    by_cases hp : M.inCl p S
    · have h := M.inCl_mono (Finset.subset_insert f S) hp
      have he : ¬ M.inCl f (insert p S) := fun H => hf (M.inCl_insert_of_inCl hp H)
      exact ⟨.pOnly, by simp [Side.p, Side.next, Side.factor, Side.flag, linked, hp, h, he, hr, pow_succ]⟩
    · by_cases h : M.inCl p (insert f S)
      · have he : M.inCl f (insert p S) := by
          have h1 := M.r_mono (Finset.subset_insert p S)
          have h2 := M.r_unit S p
          rw [RankMatroid.inCl] at hp h ⊢
          rw [Finset.insert_comm]
          omega
        exact ⟨.together, by simp [Side.p, Side.next, Side.factor, Side.flag, linked, hp, h, he, hr, pow_succ]⟩
      · exact ⟨.none, by simp [Side.p, Side.next, Side.factor, Side.flag, linked, hp, h, hr, pow_succ]⟩

noncomputable def pair (M : RankMatroid E) (p : E) (x a b c : ℝ) (S T : Finset E) : ℝ :=
  x ^ M.r S * x ^ M.r T * cost a b c (decide (M.inCl p S)) (decide (M.inCl p T))

noncomputable def portSum (M : RankMatroid E) (H : Finset E) (p : E) (x a b c : ℝ) :=
  ∑ S ∈ H.powerset, pair M p x a b c S (H \ S)

lemma pair_charge (M : RankMatroid E) (H : Finset E) (p f : E) (S : Finset E)
    (x a b c z : ℝ) (hx : 1 ≤ 2*x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : a ≤ 2*x*b)
    (hz1 : z ≤ 1) (hzx : z ≤ x) (hz : 1 ≤ x + z) :
    z*b * (w M H S x * oddPart H (linked M p f) S * oddPart H (bit M p) S) ≤
      pair M p x a b c (insert f S) (H \ S) + pair M p x a b c S (insert f (H \ S))
        - pair M p x a b c S (H \ S) := by
  obtain ⟨i,h1,h2,h3,h4⟩ := side_spec M p f S x
  obtain ⟨j,g1,g2,g3,g4⟩ := side_spec M p f (H \ S) x
  have hi : bit M p S = (if i.p then (1:ℝ) else 0) := by simp [bit, ← h1]
  have hj : bit M p (H \ S) = (if j.p then (1:ℝ) else 0) := by simp [bit, ← g1]
  simp only [pair, w, oddPart, hi, hj, h1, h2, h3, h4, g1, g2, g3, g4, pow_add]
  have hx0 : 0 ≤ x := by linarith
  have hle := mul_le_mul_of_nonneg_left (charge i j x a b c z hx ha hb hc hab hz1 hzx hz)
    (show 0 ≤ x ^ M.r S * x ^ M.r (H \ S) by positivity)
  exact le_trans (le_of_eq (by ring)) (le_trans hle (le_of_eq (by ring)))

/-- Any one-port cost with a ≤ 2 x b is monotone for x ≥ 1/2. -/
theorem port_mono (M : RankMatroid E) (H : Finset E) (p f : E) (hf : f ∈ H)
    (x a b c : ℝ) (hx : 1 ≤ 2*x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : a ≤ 2*x*b) :
    portSum M (H.erase f) p x a b c ≤ portSum M H p x a b c := by
  set K := H.erase f
  let z := max (1-x) 0
  have hz1 : z ≤ 1 := max_le (by linarith) zero_le_one
  have hzx : z ≤ x := max_le (by linarith) (by linarith)
  have hz : 1 ≤ x + z := by
    have h : 1-x ≤ z := le_max_left _ _
    linarith
  have hnn : 0 ≤ z*b * (∑ S ∈ K.powerset,
      w M K S x * oddPart K (linked M p f) S * oddPart K (bit M p) S) := by
    by_cases hx1 : x ≤ 1
    · exact mul_nonneg (mul_nonneg (le_max_right _ _) hb)
        (port_correlation M K p f (by linarith) hx1)
    · have hz0 : z = 0 := max_eq_right (by linarith)
      simp [hz0]
  apply sub_nonneg.mp
  unfold portSum
  rw [sum_powerset_erase H hf, ← Finset.sum_sub_distrib]
  refine hnn.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S hS => ?_
  have hs := Finset.mem_powerset.mp hS
  rw [sdiff_insert_erase_eq hs, sdiff_of_subset_erase_eq hf hs]
  exact pair_charge M K p f S x a b c z hx ha hb hc hab hz1 hzx hz

/-- Direct substitution of the deletion, insertion and contraction values of a body. -/
theorem port_body (M : RankMatroid E) (H : Finset E) (p f : E) (hf : f ∈ H)
    (x A B C : ℝ) (hx : 1 ≤ 2*x) (ha : 0 ≤ A) (hab : A ≤ B) (hc : 0 ≤ C) :
    portSum M (H.erase f) p x (2*x*A) B (2*x*C) ≤ portSum M H p x (2*x*A) B (2*x*C) :=
  port_mono M H p f hf x _ _ _ hx
    (mul_nonneg (by linarith) ha) (ha.trans hab) (mul_nonneg (by linarith) hc)
    (mul_le_mul_of_nonneg_left hab (by linarith))


/-! ## The rank sum before and after substitution -/

abbrev RK (E : Type*) := Finset E → ℕ

noncomputable def hit (R : RK E) (e : E) (A : Finset E) : ℝ :=
  if R (insert e A) = R A then 1 else 0

noncomputable def score (R U : RK E) (i j : E) (x : ℝ) (A B : Finset E) :=
  x ^ R A * x ^ U B * (hit R i A - hit U i B) * (hit R j A - hit U j B)

noncomputable def mixed (R U : RK E) (L : Finset E) (i j : E) (x : ℝ) :=
  ∑ A ∈ L.powerset, score R U i j x A (L \ A)

noncomputable def P (R : RK E) (L : Finset E) (i j : E) (x : ℝ) :=
  mixed R R L i j x

def forced (R : RK E) (p : E) : RK E := fun A => R (insert p A) - 1

def selectR (R : RK E) (p : E) (b : Bool) : RK E :=
  if b then forced R p else R

lemma mixed_swap (R U : RK E) (L : Finset E) (i j : E) (x : ℝ) :
    mixed R U L i j x = mixed U R L i j x := by
  unfold mixed
  refine Finset.sum_bij (fun A _ => L \ A) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun a ha b hb h => by
      have := congrArg (fun A => L \ A) h
      simpa [Finset.sdiff_sdiff_eq_self (mem_powerset.mp ha), Finset.sdiff_sdiff_eq_self (mem_powerset.mp hb)] using this)
    (fun a ha => ⟨L \ a, mem_powerset.mpr sdiff_subset, Finset.sdiff_sdiff_eq_self (mem_powerset.mp ha)⟩) ?_
  intro a ha
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp ha)]
  unfold score
  ring

lemma force_hit (D : RankMatroid E) (p : E) (hp : D.r {p} = 1) (A : Finset E) (i : E) :
    hit D.r i (insert p A) = hit (forced D.r p) i A := by
  have h0 := D.r_mono (singleton_subset_iff.mpr (mem_insert_self p A))
  have h1 := D.r_mono (subset_insert i (insert p A))
  unfold hit forced
  rw [Finset.insert_comm p i A]
  split_ifs <;> first | rfl | omega

lemma mixed_edge (D : RankMatroid E) (L : Finset E) (i j p : E)
    (hp : D.r {p} = 1) (hn : p ∉ L) (x : ℝ) :
    P D.r (insert p L) i j x = 2*x * mixed (forced D.r p) D.r L i j x := by
  have hf : ∀ A : Finset E, x ^ D.r (insert p A) = x * x ^ forced D.r p A := by
    intro A
    have h0 := D.r_mono (singleton_subset_iff.mpr (mem_insert_self p A))
    have h : D.r (insert p A) = (forced D.r p A) + 1 := by unfold forced; omega
    rw [h, pow_succ, mul_comm]
  have ht : P D.r (insert p L) i j x =
      x * mixed (forced D.r p) D.r L i j x + x * mixed D.r (forced D.r p) L i j x := by
    unfold P mixed
    rw [sum_powerset_erase (insert p L) (mem_insert_self p L), erase_insert hn,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hs : A ⊆ (insert p L).erase p := by rw [erase_insert hn]; exact mem_powerset.mp hA
    rw [sdiff_insert_erase_eq hs, sdiff_of_subset_erase_eq (mem_insert_self p L) hs,
      erase_insert hn]
    simp only [score, hf, force_hit D p hp]
    ring
  rw [ht, mixed_swap D.r (forced D.r p)]
  ring

lemma split_union (L K : Finset E) (hd : Disjoint L K) (F : Finset E → Finset E → ℝ) :
    (∑ A ∈ (L ∪ K).powerset, F A ((L ∪ K) \ A)) =
      ∑ S ∈ K.powerset, ∑ B ∈ L.powerset, F (B ∪ S) ((L \ B) ∪ (K \ S)) := by
  rw [← sum_product']
  refine sum_bij' (fun A _ => (A ∩ K, A ∩ L)) (fun t _ => t.2 ∪ t.1) ?_ ?_ ?_ ?_ ?_
  · intro A _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  · intro t ht
    obtain ⟨h1,h2⟩ := mem_product.mp ht
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp h2) (mem_powerset.mp h1))
  · intro A hA
    ext a
    have h : a ∈ A → a ∈ L ∪ K := fun ha => (mem_powerset.mp hA) ha
    simp only [mem_union, mem_inter] at h ⊢
    tauto
  · rintro ⟨s,t⟩ h
    obtain ⟨hs,ht⟩ := mem_product.mp h
    have ds := mem_powerset.mp hs
    have dt := mem_powerset.mp ht
    apply Prod.ext <;> ext a <;>
      have h : a ∈ L → a ∈ K → False := fun hl hk => Finset.disjoint_left.mp hd hl hk
    all_goals
      have i : a ∈ s → a ∈ K := fun ha => ds ha
      have j : a ∈ t → a ∈ L := fun ha => dt ha
      simp only [mem_union, mem_inter]
      tauto
  · intro A hA
    have h1 : (A ∩ L) ∪ (A ∩ K) = A := by
      ext a
      have h : a ∈ A → a ∈ L ∪ K := fun ha => (mem_powerset.mp hA) ha
      simp only [mem_union, mem_inter] at h ⊢
      tauto
    have h2 : (L \ (A ∩ L)) ∪ (K \ (A ∩ K)) = (L ∪ K) \ A := by
      ext a; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    exact (congrArg₂ F h1 h2).symm


/-- The rank formula states exactly what the gluing operation must preserve. -/
def Glues (M D N : RankMatroid E) (L K : Finset E) (i j p : E) : Prop :=
  ∀ S ⊆ K, ∀ A ⊆ insert i (insert j L),
    M.r (A ∪ S) = N.r S + selectR D.r p (decide (N.inCl p S)) A

lemma glues_min (M D N : RankMatroid E) (L K : Finset E) (i j p : E)
    (hp : D.r {p} = 1)
    (h : ∀ A ⊆ insert i (insert j L), ∀ S ⊆ K, M.r (A ∪ S) =
      min (D.r A + N.r S) (D.r (insert p A) + N.r (insert p S) - 1)) :
    Glues M D N L K i j p := by
  intro S hs A ha
  have h1 := h A ha S hs
  have h2 := D.r_unit A p
  have h3 := D.r_mono (subset_insert p A)
  have h4 := N.r_unit S p
  have h5 := N.r_mono (subset_insert p S)
  have h6 := D.r_mono (singleton_subset_iff.mpr (mem_insert_self p A))
  by_cases h0 : N.inCl p S
  · simp only [selectR, decide_eq_true h0, if_true, forced]
    rw [RankMatroid.inCl] at h0
    omega
  · simp only [selectR, decide_eq_false h0, Bool.false_eq_true, if_false]
    rw [RankMatroid.inCl] at h0
    omega

lemma total_cost (D : RankMatroid E) (L : Finset E) (i j p : E)
    (hp : D.r {p} = 1) (hn : p ∉ L) (x : ℝ) (u v : Bool) :
    2*x * mixed (selectR D.r p u) (selectR D.r p v) L i j x =
    cost (2*x*P D.r L i j x) (P D.r (insert p L) i j x)
      (2*x*P (forced D.r p) L i j x) u v := by
  rw [mixed_edge D L i j p hp hn]
  cases u <;> cases v <;> simp only [selectR, if_true, Bool.false_eq_true, if_false, cost, P]
  rw [mixed_swap]

lemma glue_eq (M D N : RankMatroid E) (L K : Finset E) (i j p : E)
    (hd : Disjoint L K) (hp : D.r {p} = 1) (hn : p ∉ L)
    (hg : Glues M D N L K i j p) (x : ℝ) :
    2*x * P M.r (L ∪ K) i j x =
    portSum N K p x (2*x*P D.r L i j x) (P D.r (insert p L) i j x)
      (2*x*P (forced D.r p) L i j x) := by
  let R := fun S => selectR D.r p (decide (N.inCl p S))
  have hl : L ⊆ insert i (insert j L) :=
    (subset_insert j L).trans (subset_insert i _)
  have aux : ∀ S ⊆ K, ∀ A ⊆ L, ∀ e ∈ insert i (insert j L),
      hit M.r e (A ∪ S) = hit (R S) e A := by
    intro S hs A ha e he
    have hi := insert_subset_iff.mpr ⟨he, ha.trans hl⟩
    unfold hit
    rw [← Finset.insert_union, hg S hs _ hi, hg S hs _ (ha.trans hl)]
    simp only [R, Nat.add_left_cancel_iff]
  have hi := mem_insert_self i (insert j L)
  have hj : j ∈ insert i (insert j L) := mem_insert_of_mem (mem_insert_self j L)
  change 2*x * (∑ A ∈ (L ∪ K).powerset, score M.r M.r i j x A ((L ∪ K) \ A)) = _
  rw [split_union L K hd (score M.r M.r i j x), Finset.mul_sum]
  unfold portSum
  refine Finset.sum_congr rfl fun S hS => ?_
  have hs := mem_powerset.mp hS
  have ht : K \ S ⊆ K := sdiff_subset
  unfold pair
  rw [← total_cost D L i j p hp hn]
  unfold mixed
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  have ha := mem_powerset.mp hA
  have hb : L \ A ⊆ L := sdiff_subset
  unfold score
  rw [aux S hs A ha i hi, aux S hs A ha j hj, aux _ ht _ hb i hi, aux _ ht _ hb j hj,
      hg S hs A (ha.trans hl), hg _ ht _ (hb.trans hl), pow_add, pow_add]
  dsimp only [R]
  ring

/-- A deletion inside the substituted part reduces to the three smaller body tests. -/
theorem substitution_deletion (M D N : RankMatroid E) (L K : Finset E) (i j p f : E)
    (hd : Disjoint L K) (hp : D.r {p} = 1) (hn : p ∉ L)
    (hg : Glues M D N L K i j p) (hf : f ∈ K) (x : ℝ) (hx : 1 ≤ 2*x)
    (ha : 0 ≤ P D.r L i j x) (hab : P D.r L i j x ≤ P D.r (insert p L) i j x)
    (hc : 0 ≤ P (forced D.r p) L i j x) :
    P M.r ((L ∪ K).erase f) i j x ≤ P M.r (L ∪ K) i j x := by
  have hd' := Finset.disjoint_of_subset_right (erase_subset f K) hd
  have hg' : Glues M D N L (K.erase f) i j p :=
    fun S hs => hg S (hs.trans (erase_subset f K))
  have hfl : f ∉ L := fun hl => Finset.disjoint_left.mp hd hl hf
  apply le_of_mul_le_mul_left _ (show 0 < 2*x by linarith)
  rw [erase_union_distrib, erase_eq_of_notMem hfl,
    glue_eq M D N L (K.erase f) i j p hd' hp hn hg' x,
    glue_eq M D N L K i j p hd hp hn hg x]
  exact port_body N K p f hf x _ _ _ hx ha hab hc

set_option pp.fullNames true
#print axioms glues_min
#print axioms glue_eq
#print axioms substitution_deletion

#print axioms port_correlation
#print axioms charge
#print axioms port_mono
#print axioms port_body
end OnePort
