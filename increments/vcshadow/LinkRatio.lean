import NinePoint

/-!
# A two-level comparison of local link weights

If r≥2 and r≤n≤d+2, compare the share 1/choose(d+r,r)
to the Lubell weight 1/choose(n,r) by factoring off two points.
-/
namespace VCShadow.Lubell
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {d m r n : ℕ}

theorem ratio_choose (hr : 2 ≤ r) (_hrn : r ≤ n) (hn : n ≤ d+2) :
    n.choose r * (d+2).choose 2 ≤ (d+r).choose r * n.choose 2 := by
  have hpos := Nat.choose_pos hr
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ = (n.choose r * r.choose 2) * (d+2).choose 2 := by ring
    _ = n.choose 2 * (n-2).choose (r-2) * (d+2).choose 2 := by rw [Nat.choose_mul hr]
    _ ≤ n.choose 2 * (d+r-2).choose (r-2) * (d+r).choose 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega)))
        (Nat.choose_le_choose _ (by omega))
    _ = ((d+r).choose r * r.choose 2) * n.choose 2 := by rw [Nat.choose_mul hr];ring
    _ = _ := by ring

def share (d : ℕ) (A : Finset α) : ℚ := ((d+A.card).choose A.card : ℚ)⁻¹
def discount (d n : ℕ) : ℚ := (n.choose 2 : ℚ) / ((d+2).choose 2 : ℚ)

omit [DecidableEq α] in
theorem share_upper {A : Finset α} (ha : 2 ≤ A.card) (hn : A.card ≤ n) (hd : n ≤ d+2) :
    share d A ≤ discount d n * weight n A := by
  have h1 := ratio_choose ha hn hd
  have h2 : (n.choose A.card : ℚ) * ((d+2).choose 2 : ℚ) ≤
      ((d+A.card).choose A.card : ℚ) * (n.choose 2 : ℚ) := by exact_mod_cast h1
  have h3 : (0 : ℚ) < (n.choose A.card : ℚ) := by exact_mod_cast Nat.choose_pos hn
  have h4 : (0 : ℚ) < ((d+2).choose 2 : ℚ) := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ d+2 by omega)
  have h5 : (0 : ℚ) < ((d+A.card).choose A.card : ℚ) := by
    exact_mod_cast Nat.choose_pos (show A.card ≤ d+A.card by omega)
  unfold share discount weight
  field_simp
  nlinarith only [h2]

theorem discount_nonneg (d n : ℕ) : 0 ≤ discount d n := by unfold discount;positivity

theorem share_sum (hac : IsAC F) (hl : ∀ A ∈ F, 2 ≤ A.card)
    (hw : (usedPoints F).card ≤ d+2) :
    (∑ A ∈ F, share d A) ≤ discount d (usedPoints F).card ∧
    (Mixed F → (∑ A ∈ F, share d A) < discount d (usedPoints F).card) := by
  rcases F.eq_empty_or_nonempty with rfl | hn
  · rw [sum_empty]
    exact ⟨discount_nonneg _ _,fun ⟨_,ha,_⟩ => (notMem_empty _ ha).elim⟩
  obtain ⟨A,ha⟩ := (show F.Nonempty from hn)
  have he : ∅ ∉ F := by
    intro hh
    have := hl ∅ hh
    simp at this
  have hle : ∑ A ∈ F, share d A ≤ discount d (usedPoints F).card *
      ∑ A ∈ F, weight (usedPoints F).card A := by
    rw [mul_sum]
    exact sum_le_sum (fun A ha => share_upper (hl _ ha) (card_le_card (in_used ha)) hw)
  have hn' : 2 ≤ (usedPoints F).card := (hl _ ha).trans (card_le_card (in_used ha))
  have hp : 0 < discount d (usedPoints F).card := by
    have := Nat.choose_pos hn'
    have := Nat.choose_pos (show 2 ≤ d+2 by omega)
    unfold discount
    positivity
  obtain ⟨h1,h2⟩ := actual_bound hac hn he
  exact ⟨hle.trans (mul_le_of_le_one_right hp.le h1),fun hm =>
    hle.trans_lt (mul_lt_of_lt_one_right hp (h2 hm))⟩

theorem discount_formula (h : 2 ≤ n) :
    discount d n = (n : ℚ) * (n-1 : ℚ) / (((d:ℚ)+2)*((d:ℚ)+1)) := by
  have hch (k : ℕ) (hk : 2 ≤ k) : (k.choose 2 : ℚ) * 2 = (k : ℚ) * (k-1 : ℚ) := by
    have h1 := Nat.add_one_mul_choose_eq (k-1) 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k),Nat.choose_one_right] at h1
    have h2 : (k.choose 2 : ℚ) * 2 = (k : ℚ) * ((k-1 : ℕ) : ℚ) := by exact_mod_cast h1.symm
    rwa [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at h2
  have h1 := hch n h
  have h2 := hch (d+2) (by omega)
  push_cast at h2
  have h3 : (0 : ℚ) < ((d+2).choose 2 : ℚ) := by exact_mod_cast Nat.choose_pos (by omega)
  unfold discount
  rw [div_eq_div_iff h3.ne' (by positivity : (0 : ℚ) < (d+2)*(d+1)).ne']
  rw [← h1,show ((d:ℚ)+2)*(d+1) = ((d+2).choose 2 : ℚ)*2 by linarith only [h2]]
  ring

end VCShadow.Lubell
