import LedgerThird
import LedgerTwoCuts

/-! Reveal all the edges outside the designated star before applying the two-cut estimate. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

variable {n : ℕ} {R W : Edges n} {S : Set (Fin n)} {e : Sym2 (Fin n)}

lemma star_only (s : Fin n) (hr : R ⊆ allcross S) (hS : S ∈ regions W)
    (ho : Sᶜ.Nonempty) (hle : R.card ≤ 11) :
    2*(12-R.card)*conn R W ≤ 15*localI R W S + 3960*prob R W S := by
  obtain ⟨i,hi⟩ := ho
  have hT := here W i
  have hn : S ≠ side i (g W) := fun he => hi ((region_mem hS).mpr he)
  by_cases hp : pair W
  · have hx := cut_price s ((stable_of hS).away.mono_right hr) (stable_of hS)
    rw [show cut R S = R from inter_eq_left.mpr hr] at hx
    exact one_rate hle (mark_bounds _ _ _).1 (localI_nonneg s _ _ _) (prob_nonneg _ _ _)
      hx (empty_flank ⟨hp,hS⟩ R)
  have ho' : (S ∪ side i (g W))ᶜ.Nonempty := by
    by_contra hf
    exact hp ((union_pair hS hT hn).mpr (fun v => by by_contra hv; exact hf ⟨v,hv⟩))
  exact (two_cuts s hr hS hT hn ho').trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (prob_nonneg R W S)))

lemma cut_erase (R : Edges n) (h : e ∉ allcross S) :
    cut (R.erase e) S = cut R S := by
  ext x
  by_cases hx : x=e
  · simp [cut,hx,h]
  simp [cut,hx]

lemma split_local (W : Edges n) (he : e ∈ R) (hx : e ∉ allcross S) :
    localI (R.erase e) W S + localI (R.erase e) (insert e W) S = 2*localI R W S := by
  unfold localI
  rw [cut_erase _ hx,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro x _
  unfold jump
  rw [insert_comm x e W]
  linarith only [FairCube.split W (level components 1) he,
    FairCube.split (insert x W) (level components 1) he]

lemma at_star (s : Fin n) (R : Edges n) (hS : S ∈ regions W)
    (ho : Sᶜ.Nonempty) (hle : (cut R S).card ≤ 11) :
    2*(12-(cut R S).card)*conn R W ≤ 15*localI R W S + 3960*prob R W S := by
  induction R using Finset.strongInductionOn generalizing W with
  | _ R ih =>
    by_cases hr : R ⊆ allcross S
    · have hh : cut R S = R := inter_eq_left.mpr hr
      rw [hh] at hle ⊢
      exact star_only s hr hS ho hle
    obtain ⟨e,he,hx⟩ := Finset.not_subset.mp hr
    have ha : S ∈ regions (insert e W) := by
      apply retained_after hS (subset_insert _ _)
      exact stable_of_away (Finset.disjoint_insert_left.mpr ⟨hx,(stable_of hS).away⟩)
    have hl : (cut (R.erase e) S).card ≤ 11 := by rwa [cut_erase _ hx]
    have h := add_le_add (ih _ (erase_ssubset he) hS hl) (ih _ (erase_ssubset he) ha hl)
    rw [cut_erase _ hx,← mul_add,add_add_add_comm,← mul_add,← mul_add,split_local W he hx] at h
    unfold conn prob at h ⊢
    rw [FairCube.split W _ he,FairCube.split W _ he] at h
    linarith only [h]

#print axioms at_star

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
