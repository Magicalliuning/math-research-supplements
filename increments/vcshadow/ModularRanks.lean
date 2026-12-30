import FieldRigidity
import Mathlib.Algebra.Field.ZMod

/-!
# An arbitrary number of occupied levels in a common residue class

For a prime p, take member sizes congruent to r with d < r < p.
The actual shadow inequality and the full equality classification
follow in all dimensions from linear interpolation over ZMod p.
-/
namespace VCShadow.FieldProof
open Finset
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    {d r p : ℕ} {F : Finset (Finset α)} {w : α → K} {c : K} {S B E : Finset α}

def normalizedWeight (w : α → K) (c : K) (S : Finset α) (i : α) :=
  w i / (c - ∑ j ∈ S, w j)

theorem normalized_sum (hc : (∑ i ∈ S, w i) ≠ c)
    (hbs : S ⊆ B) : (∑ i ∈ B \ S, normalizedWeight w c S i) = 1 ↔
    (∑ i ∈ B, w i) = c := by
  have hs := sum_sdiff (f := w) hbs
  unfold normalizedWeight
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,div_eq_one_iff_eq (sub_ne_zero.mpr (Ne.symm hc)),eq_sub_iff_add_eq,hs]

def Separated (d : ℕ) (F : Finset (Finset α)) (w : α → K) (c : K) : Prop :=
  (∀ A ∈ F, ∑ i ∈ A, w i = c) ∧
    ∀ S, InHull F S → S.card ≤ d → (∑ i ∈ S, w i) ≠ c

theorem system_of_weight (ht : ∀ A ∈ F, ∑ i ∈ A, w i = c)
    (hg : ∀ S, InHull F S → S.card < d → (∑ i ∈ S, w i) ≠ c) :
    LinkSystem K d F :=
  fun S hs hh => ⟨normalizedWeight w c S,fun A ha hsa =>
    (normalized_sum (hg S hh hs) hsa).mpr (ht A ha)⟩

theorem Separated.system (h : Separated d F w c) : LinkSystem K d F :=
  system_of_weight h.1 (fun S hh hs => h.2 S hh hs.le)

theorem Separated.excludes (h : Separated d F w c) (he : E ∈ shadow (d+1) F)
    (hm : Missing d F E B) : ¬ Restricted K d F E B := by
  rintro ⟨_,hbc,hall⟩
  obtain ⟨hc,A,ha,hEA⟩ := mem_shadow.mp he
  have hba := hm.sub.trans hEA
  have hB := h.2 B ⟨A,ha,hba⟩ hbc.le
  obtain ⟨T,hbt,ht,hTc⟩ := exists_subsuperset_card_eq hm.sub hbc.le (show d ≤ E.card by omega)
  have hw : Normalized F B (normalizedWeight w c B) :=
    fun X hx hbx => (normalized_sum hB hbx).mpr (h.1 X hx)
  exact h.2 T ⟨A,ha,ht.trans hEA⟩ hTc.le
    ((normalized_sum hB hbt).mp (hall _ ht hTc hbt _ hw))

theorem separated_shadow [Fintype α] (hd : 1 ≤ d) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F) (h : Separated d F w c) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) :=
  h.system.classify hd hne hac hv hl (fun _ he _ hm _ => h.excludes he hm)

omit [DecidableEq α] in
theorem constant_mod (p : ℕ) [Fact p.Prime] (hrp : r < p) (hd : d < r)
    (hm : ∀ A ∈ F, A.card % p = r) :
    Separated d F (fun _ => (1 : ZMod p)) (r : ZMod p) := by
  constructor
  · intro A ha
    rw [sum_const,nsmul_eq_mul,mul_one,ZMod.natCast_eq_natCast_iff',hm A ha,Nat.mod_eq_of_lt hrp]
  intro S _ hs
  rw [sum_const,nsmul_eq_mul,mul_one,Ne,ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (show S.card < p by omega),Nat.mod_eq_of_lt hrp]
  omega

theorem residue_shadow [Fintype α] (hp : p.Prime) (hd : 1 ≤ d) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hdr : d < r) (hrp : r < p)
    (hm : ∀ A ∈ F, A.card % p = r) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hl : Large d F := fun A ha => hdr.trans_le
    ((hm A ha).symm.le.trans (Nat.mod_le _ _))
  exact separated_shadow hd hne hac hv hl (constant_mod p hrp hdr hm)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.separated_shadow
#print axioms VCShadow.FieldProof.residue_shadow
