import ColorShadow

/-!
# Weighted tests on shattered sets only

A single coordinate whose positive rows have a common color can be
peeled away. The remaining equations need only hold at tests shattered
by the remaining rows. No hypothesis of uniformity or incomparability
is used in the elimination lemma.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α γ K : Type*} [DecidableEq α] [Field K]
    {F : Finset (Finset α)} {S P N : Finset α} {x : α}
    {μ : F → K} {r : Finset α → γ} {c : γ → Finset α → K} {u : γ}

def scaled (μ : F → K) (r : Finset α → γ) (c : γ → Finset α → K)
    (S : Finset α) (A : F) := μ A * c (r A.val) S

def TestNZ (F : Finset (Finset α)) (r : Finset α → γ) (c : γ → Finset α → K) : Prop :=
  ∀ A ∈ F, ∀ S : Finset α, F.Shatters S → c (r A) S ≠ 0

def ShatZero (μ : F → K) (r : Finset α → γ) (c : γ → Finset α → K) : Prop :=
  ∀ S : Finset α, F.Shatters S → moment (scaled μ r c S) S = 0

theorem scaled_at (h : ∀ A : F, μ A ≠ 0 → P ⊆ A.val → r A.val = u)
    (S : Finset α) :
    moment (scaled μ r c S) P = moment μ P * c u S := by
  unfold moment scaled
  rw [sum_mul]
  refine sum_congr rfl ?_
  intro A _
  by_cases hp : P ⊆ A.val
  · by_cases hz : μ A = 0
    · simp [hz]
    rw [if_pos hp,if_pos hp,h A hz hp]
  simp [hp]

theorem through_shatters (hS : (F.nonMemberSubfamily x).Shatters S)
    (hx : x ∉ S) (hn : moment μ (insert x S) ≠ 0)
    (hsmall : ∀ U ⊆ S, U.card < S.card → moment μ (insert x U) = 0) :
    F.Shatters (insert x S) := by
  intro P hp
  by_cases hxp : x ∈ P
  · have hd : Disjoint P (insert x S \ P) := disjoint_sdiff
    have he := union_sdiff_of_subset hp
    have hz : cell μ P (insert x S \ P) ≠ 0 := by
      rw [cell_formula_between _ _ _ hd ?_,he]
      · exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hn
      intro U hpu hu hc
      rw [he] at hu hc
      have hxu := hpu hxp
      have hs : U.erase x ⊆ S := fun _ hi =>
        (mem_insert.mp (hu (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
      have ht := hsmall _ hs (by
        rw [card_insert_of_notMem hx] at hc
        rw [card_erase_of_mem hxu]
        have := card_pos.mpr (show U.Nonempty from ⟨x,hxu⟩)
        omega)
      rwa [insert_erase hxu] at ht
    by_contra h
    apply hz
    refine sum_eq_zero ?_
    intro A _
    apply if_neg
    rintro ⟨ha,hdis⟩
    apply h
    refine ⟨A.val,A.property,Subset.antisymm ?_ (subset_inter hp ha)⟩
    intro i hi
    by_contra hh
    exact disjoint_left.mp hdis (mem_sdiff.mpr ⟨(mem_inter.mp hi).1,hh⟩) (mem_inter.mp hi).2
  have hps : P ⊆ S := fun _ hi =>
    (mem_insert.mp (hp hi)).resolve_left (fun he => hxp (he ▸ hi))
  obtain ⟨A,ha,he⟩ := hS hps
  obtain ⟨hA,hxa⟩ := mem_nonMemberSubfamily.mp ha
  exact ⟨A,hA,(insert_inter_of_notMem hxa).trans he⟩

theorem ShatZero.through (hz : ShatZero μ r c) (hn : TestNZ F r c)
    (hr : ∀ A ∈ F, x ∈ A → r A = u) (hx : x ∈ usedPoints F)
    (hS : (F.nonMemberSubfamily x).Shatters S) : moment μ (insert x S) = 0 := by
  generalize hc : S.card = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    obtain ⟨A,ha,hsa⟩ := hS.exists_superset
    have hxs : x ∉ S := fun hh => (mem_nonMemberSubfamily.mp ha).2 (hsa hh)
    by_contra hne
    have hsh := through_shatters hS hxs hne
      (fun U hu ht => ih U.card (by omega) (hS.mono_right hu) rfl)
    obtain ⟨B,hb,hxb⟩ := mem_used.mp hx
    have hcu := hn B hb _ hsh
    rw [hr B hb hxb] at hcu
    have he := hz _ hsh
    rw [scaled_at (u := u) (fun C _ hp => hr _ C.property (hp (mem_insert_self _ _)))] at he
    exact mul_ne_zero hne hcu he

variable [Fintype α]

theorem ShatZero.one_color (hz : ShatZero μ r c) (hn : TestNZ F r c)
    (hr : ∀ A : F, μ A ≠ 0 → r A.val = u) : μ = 0 := by
  by_contra hne
  obtain ⟨A,hA⟩ := Function.ne_iff.mp hne
  change μ A ≠ 0 at hA
  have hall (S : Finset α) : moment μ S = 0 := by
    generalize hc : S.card = n
    induction n using Nat.strong_induction_on generalizing S with
    | h n ih =>
      by_contra hh
      have hsh := shatters_of_min_moment hh (fun U _ ht => ih U.card (by omega) U rfl)
      have hcu := hn _ A.property S hsh
      rw [hr A hA] at hcu
      have he := hz S hsh
      rw [scaled_at (u := u) (fun C hC _ => hr C hC)] at he
      exact mul_ne_zero hh hcu he
  have hv : F.vcDim ≤ F.vcDim := le_rfl
  exact hne (low_zero_any hv (fun S _ => hall S))

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.ShatZero.through
#print axioms VCShadow.FieldProof.ShatZero.one_color
