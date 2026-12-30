import ModularRanks
import PivotFaces

/-!
# Nonempty local tests suffice, including the zero residue class

The prime p may now divide every member size. No interpolation
equation at the empty face is needed. At residue d the cardinality
inequality still follows.
-/
namespace VCShadow.FieldProof
open Finset
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {d r p : ℕ} {w : α → K} {c : K}

theorem positive_of_weight (ht : ∀ A ∈ F, ∑ i ∈ A, w i = c)
    (hg : ∀ S, S.Nonempty → InHull F S → S.card < d → (∑ i ∈ S, w i) ≠ c) :
    PositiveSystem K d F :=
  fun S hn hs hh => ⟨normalizedWeight w c S,fun A ha hsa =>
    (normalized_sum (hg S hn hh hs) hsa).mpr (ht A ha)⟩

theorem nonempty_separated [Fintype α] (hd : 1 ≤ d) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (ht : ∀ A ∈ F, ∑ i ∈ A, w i = c)
    (hg : ∀ S, S.Nonempty → InHull F S → S.card ≤ d → (∑ i ∈ S, w i) ≠ c) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  have hs := positive_of_weight (d := d) ht (fun S hn hh hs => hg S hn hh hs.le)
  refine hs.classify hd hne hac hv hl ?_
  intro E he B hm hn hbad
  obtain ⟨hc,A,ha,hEA⟩ := mem_shadow.mp he
  have hbc := hbad.small
  have hgap := hg B hn ⟨A,ha,hm.sub.trans hEA⟩ hbc.le
  have hw : Normalized F B (normalizedWeight w c B) :=
    fun X hx hbx => (normalized_sum hgap hbx).mpr (ht X hx)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (E \ B).card by
    rw [card_sdiff_of_subset hm.sub];omega)
  have hb := subset_erase.mpr ⟨hm.sub,(mem_sdiff.mp hj).2⟩
  have hcount := (mem_shadow.mp (subface he (mem_sdiff.mp hj).1)).1
  exact hg _ (hn.mono hb) ⟨A,ha,(erase_subset _ _).trans hEA⟩ hcount.le
    ((normalized_sum hgap hb).mp (hbad.every j hj _ hw))

omit [DecidableEq α] in
theorem rank_residue_total (hrp : r < p) (hm : ∀ A ∈ F, A.card % p = r) :
    ∀ A ∈ F, ∑ _i ∈ A, (1 : ZMod p) = (r : ZMod p) := by
  intro A ha
  rw [sum_const,nsmul_eq_mul,mul_one,ZMod.natCast_eq_natCast_iff',hm A ha,Nat.mod_eq_of_lt hrp]

omit [DecidableEq α] in
theorem rank_avoids {S : Finset α} (hrp : r < p) (hs : S.card < p)
    (hn : S.card ≠ r) : (∑ _i ∈ S, (1 : ZMod p)) ≠ (r : ZMod p) := by
  rw [sum_const,nsmul_eq_mul,mul_one,Ne,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hs,
    Nat.mod_eq_of_lt hrp]
  exact hn

theorem zero_or_high_shadow [Fintype α] (hp : p.Prime) (hd : 1 ≤ d) (hdp : d < p)
    (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hrp : r < p) (hr : r = 0 ∨ d < r) (hm : ∀ A ∈ F, A.card % p = r) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply nonempty_separated hd hne hac hv hl (rank_residue_total hrp hm)
  intro S hn _ hs
  have := card_pos.mpr hn
  exact rank_avoids hrp (hs.trans_lt hdp) (by omega)

theorem zero_or_high_bound [Fintype α] (hp : p.Prime) (hdp : d < p)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hrp : r < p) (hr : r = 0 ∨ d ≤ r) (hm : ∀ A ∈ F, A.card % p = r) :
    F.card ≤ (shadow d F).card := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hs : PositiveSystem (ZMod p) d F := by
    apply positive_of_weight (rank_residue_total hrp hm)
    intro S hn _ h
    have := card_pos.mpr hn
    exact rank_avoids hrp (h.trans hdp) (by omega)
  exact hs.bound hac hv hl

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.nonempty_separated
#print axioms VCShadow.FieldProof.zero_or_high_shadow
#print axioms VCShadow.FieldProof.zero_or_high_bound
