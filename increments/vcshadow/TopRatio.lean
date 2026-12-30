import LocalOmissions

/-!
# Width-dependent expansion of a shadow

A rank gap m allows us to factor m entries out of the binomial
coefficients in the local Lubell bound. No VC hypothesis is used.
-/
namespace VCShadow.Lubell
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {m w r n a : ℕ} {A T : Finset α}

theorem width_ratio_choose (ha : m ≤ a) (hn : n ≤ w) (hw : w ≤ r+m) :
    n.choose a * (r+m).choose m ≤ (r+a).choose a * w.choose m := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos ha)
  calc
    _ = (n.choose a * a.choose m) * (r+m).choose m := by ring
    _ = n.choose m * (n-m).choose (a-m) * (r+m).choose m := by rw [Nat.choose_mul ha]
    _ ≤ w.choose m * (r+a-m).choose (a-m) * (r+a).choose m :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.choose_le_choose _ hn)
        (Nat.choose_le_choose _ (by omega))) (Nat.choose_le_choose _ (by omega))
    _ = ((r+a).choose a * a.choose m) * w.choose m := by rw [Nat.choose_mul ha];ring
    _ = _ := by ring

theorem width_ratio_ticket (ha : A ∈ F) (hl : r+m ≤ A.card)
    (ht : T ∈ A.powersetCard r) (hn : width F T ≤ w) (hw : w ≤ r+m) :
    ((r+m).choose m : ℚ) * (A.card.choose r : ℚ)⁻¹ ≤
      (w.choose m : ℚ) * weight (width F T) (A \ T) := by
  obtain ⟨hta,htc⟩ := mem_powersetCard.mp ht
  have hcnt := card_sdiff_add_card_eq_card hta
  have hle : (A \ T).card ≤ width F T := card_le_card (in_used (in_link ha hta))
  have hrel := width_ratio_choose (by omega : m ≤ (A \ T).card) hn hw
  have he : (r + (A \ T).card).choose (A \ T).card = A.card.choose r := by
    rw [show r+(A \ T).card = A.card by omega,show (A \ T).card = A.card-r by omega]
    exact Nat.choose_symm (by omega)
  rw [he] at hrel
  have hm : (0 : ℚ) < ((width F T).choose (A \ T).card : ℚ) :=
    by exact_mod_cast Nat.choose_pos hle
  have hp : (0 : ℚ) < (A.card.choose r : ℚ) :=
    by exact_mod_cast Nat.choose_pos (show r ≤ A.card by omega)
  unfold weight
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ hp hm,mul_comm,mul_comm (w.choose m : ℚ)]
  exact_mod_cast hrel

theorem width_ratio_mass (ha : A ∈ F) (hl : r+m ≤ A.card)
    (hn : ∀ T ∈ shadow r F, width F T ≤ w) (hw : w ≤ r+m) :
    ((r+m).choose m : ℚ) ≤ (w.choose m : ℚ) * mass r F A := by
  rw [mass_formula r ha,mul_sum]
  calc
    _ = ∑ _T ∈ A.powersetCard r, ((r+m).choose m : ℚ) * (A.card.choose r : ℚ)⁻¹ := by
      rw [sum_const,card_powersetCard,nsmul_eq_mul,← mul_assoc,mul_comm _ ((r+m).choose m : ℚ),
        mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos
          (show r ≤ A.card by omega)).ne'),mul_one]
    _ ≤ _ := sum_le_sum fun T ht => width_ratio_ticket ha hl ht
      (hn T (mem_shadow.mpr ⟨(mem_powersetCard.mp ht).2,A,ha,(mem_powersetCard.mp ht).1⟩)) hw

theorem shadow_ratio (hac : IsAC F) (hm : 1 ≤ m) (hl : ∀ A ∈ F, r+m ≤ A.card)
    (hn : ∀ T ∈ shadow r F, width F T ≤ w) (hw : w ≤ r+m) :
    F.card * (r+m).choose m ≤ (w.choose m) * (shadow r F).card := by
  have hsum := (mass_sum hac (show Large r F from
    fun A ha => by have := hl A ha;omega)).1
  have hh := sum_le_sum (s := F) (fun A ha => width_ratio_mass ha (hl A ha) hn hw)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
  exact_mod_cast hh.trans
    (mul_le_mul_of_nonneg_left hsum (show (0 : ℚ) ≤ (w.choose m : ℚ) by positivity))

end VCShadow.Lubell
#print axioms VCShadow.Lubell.shadow_ratio
