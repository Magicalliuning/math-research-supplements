import CriticalStar

/-!
# An antichain of traces realizable on both sides of a coordinate

The witnesses for different tests need not agree. In particular the
antichain may mix positive tails and negative members.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F C R : Finset (Finset α)}
    {k d : ℕ} {x : α} {U T : Finset α}

def Realized (d : ℕ) (R : Finset (Finset α)) (U : Finset α) : Prop :=
  ∀ T : Finset α, T.card ≤ d → ∃ A ∈ R, T ∩ A = T ∩ U

def Both (d : ℕ) (F : Finset (Finset α)) (x : α) (U : Finset α) : Prop :=
  Realized d (F.memberSubfamily x) U ∧ Realized d (F.nonMemberSubfamily x) U

theorem realized_self (hu : U ∈ R) (d : ℕ) : Realized d R U := fun _ _ => ⟨U,hu,rfl⟩

theorem transfer_shattering (h : ∀ U ∈ C, Realized d R U)
    (ht : C.Shatters T) (hc : T.card ≤ d) : R.Shatters T := by
  intro P hp
  obtain ⟨A,ha,he⟩ := ht hp
  obtain ⟨B,hb,hB⟩ := h A ha T hc
  exact ⟨B,hb,hB.trans he⟩

theorem both_vc (hv : F.vcDim ≤ k+1) (hc : ∀ U ∈ C, Both (k+1) F x U) :
    C.vcDim ≤ k := by
  apply vc_iff.mpr
  intro E he
  by_contra! hlt
  obtain ⟨S,hs,hsc⟩ := exists_subset_card_eq (show k+1 ≤ E.card from hlt)
  have ht := he.mono_right hs
  have h1 := transfer_shattering (fun U hu => (hc U hu).1) ht hsc.le
  have h2 := transfer_shattering (fun U hu => (hc U hu).2) ht hsc.le
  obtain ⟨B,hb,hsb⟩ := h1.exists_superset
  have hx : x ∉ S := fun hh => (mem_memberSubfamily.mp hb).2 (hsb hh)
  have := ((trace_split hx).mpr ⟨h1,h2⟩).card_le_vcDim.trans hv
  rw [card_insert_of_notMem hx,hsc] at this
  omega

theorem both_shadow (hc : ∀ U ∈ C, Both (k+1) F x U) :
    shadow k C ⊆ (shadow (k+1) F).memberSubfamily x := by
  rw [← shadow_after_member]
  intro S hs
  obtain ⟨hsc,A,ha,hsa⟩ := mem_shadow.mp hs
  obtain ⟨B,hb,he⟩ := (hc A ha).1 S (by omega)
  rw [inter_eq_left.mpr hsa] at he
  exact mem_shadow.mpr ⟨hsc,B,hb,inter_eq_left.mp he⟩

theorem both_bound (hv : F.vcDim ≤ k+1) (hs : SolvesAt α k)
    (ha : IsAC C) (hl : Large k C) (hc : ∀ U ∈ C, Both (k+1) F x U) :
    C.card ≤ budget (k+1) F x ∧ (C.card = budget (k+1) F x → C.Nonempty → Layer k C) := by
  rcases C.eq_empty_or_nonempty with rfl | hn
  · simp
  have he := hs C hn ha (both_vc hv hc) hl
  have hle : (shadow k C).card ≤ budget (k+1) F x := card_le_card (both_shadow hc)
  exact ⟨he.1.trans hle,fun hh _ => he.2.mp (le_antisymm he.1 (hle.trans hh.ge))⟩

end VCShadow.Descent
#print axioms VCShadow.Descent.both_vc
#print axioms VCShadow.Descent.both_bound
