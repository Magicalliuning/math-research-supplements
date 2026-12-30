import WeightedUpper
import CoveredThree

/-!
# Counting the upper exchanges at a pair cover

At a weak overflow, a pair covering all upper members forces a
lower-dimensional nonlayer failure, unless the original family is a
complete layer. All lower upper-rank rows have two distinct lifts.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {k m : ℕ} {x y z w : α} {T : Finset α}

theorem PairCover.lower_ranks (h : PairCover m F x y) (hac : IsAC F)
    (ht : T ∈ twins x y F) : T.card = m-1 ∨ T.card = m := by
  obtain ⟨hx,_,hA,_⟩ := twins_lift hac ht
  have := card_insert_of_notMem hx
  have := h _ hA
  omega

theorem PairCover.next (h : PairCover m F x y) (hac : IsAC F)
    (hn : z ≠ x) (hn' : w ≠ x) (hp : PairCover m F z w) :
    PairCover (m-1) (twins x y F) z w := by
  intro T ht
  rcases h.lower_ranks hac ht with he | he
  · exact Or.inl he
  obtain ⟨hx,_,hA,_⟩ := twins_lift hac ht
  have hh := hp _ hA
  rw [card_insert_of_notMem hx,he] at hh
  have hm : 0 < m := by
    by_contra! hzero
    have htc : T.card = 0 := by omega
    have heq := card_eq_zero.mp htc
    have hor := (hh.resolve_left (by omega)).2
    simp [heq,hn,hn'] at hor
  refine Or.inr ⟨by omega,?_⟩
  simpa [hn,hn'] using (hh.resolve_left (by omega)).2

theorem PairCover.common_lower (h : PairCover m F x y) (hac : IsAC F)
    (hp : PairCover m F x z) (hxy : y ≠ x) (hyz : y ≠ z) :
    ∀ T ∈ twins x y F, T.card = m-1 ∨ T.card = m ∧ z ∈ T := by
  intro T ht
  rcases h.lower_ranks hac ht with he | he
  · exact Or.inl he
  obtain ⟨hxt,hyt,_,hA⟩ := twins_lift hac ht
  have hh := hp _ hA
  rw [card_insert_of_notMem hyt,he] at hh
  exact Or.inr ⟨he,by simpa [hxy.symm,hyz.symm,hxt] using (hh.resolve_left (by omega)).2⟩

theorem PairCover.upper_injection (hac : IsAC F) :
    (upper (m-1) (twins x y F)).card ≤ ((upper m F).nonMemberSubfamily x).card := by
  refine card_le_card_of_injOn (insert y) ?_ ?_
  · intro T ht
    obtain ⟨ht',hc⟩ := upper_iff.mp ht
    obtain ⟨hx,hy,_,hT,hxy⟩ := (twins_iff hac).mp ht'
    exact mem_nonMemberSubfamily.mpr ⟨upper_iff.mpr ⟨hT,by
      rw [card_insert_of_notMem hy];omega⟩,by simp [hxy,hx]⟩
  intro A ha B hb he
  have h1 := (twins_lift hac (upper_iff.mp ha).1).2.1
  have h2 := (twins_lift hac (upper_iff.mp hb).1).2.1
  simpa only [erase_insert h1,erase_insert h2] using
    congrArg (fun T : Finset α => T.erase y) he

variable [Fintype α]

theorem PairCover.descent (h : PairCover m F x y) (hk : 1 ≤ k) (hm : k+2 ≤ m)
    (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ k+1)
    (hbad : (shadow (k+1) F).card ≤ F.card) (hn : ¬ Layer (k+1) F) :
    (twins x y F).Nonempty ∧
    (shadow k (twins x y F)).card ≤ (twins x y F).card ∧ ¬ Layer k (twins x y F) := by
  have hl : Large (k+1) F := fun A ha => hm.trans (h.minimum A ha)
  have hh : ¬ ∀ T ∈ twins x y F, T.card ≠ m := by
    intro hzero
    have he := h.no_upper_swap hk (by omega) hne hac hv hl hzero
    exact hn (he.2.mp (le_antisymm he.1 hbad))
  push Not at hh
  obtain ⟨T,ht,htc⟩ := hh
  have h1 := cut_identity hac x y
  have h2 := cut_identity (shadow_ac (k+1) F) x y
  have h3 := h.primary (by omega : k+1 ≤ m) hv
  have h4 := card_le_card (shadow_twins (k := k) hac x y)
  refine ⟨⟨T,ht⟩,by omega,?_⟩
  intro hL
  exact h.exclude_high hk hm hac hv hbad
    ⟨(layer_eq_card hL).le,fun _ => hL,layer_eq_card⟩ T ht htc

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.PairCover.descent
#print axioms VCShadow.FieldProof.PairCover.upper_injection
