import WidthHall

/-!
# A matching test equivalent to the full conjecture

At x join two original members A,B if A \ B is exactly {x}.
The inequality to test compares the maximum number of disjoint pairs
to the number of actual shadow faces through x.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F S : Finset (Finset α)}
    {x : α} {A B : Finset α} {d : ℕ}

def ManyPairs (d : ℕ) (F : Finset (Finset α)) (x : α) : Prop :=
  ∃ S ⊆ F, ((shadow d F).memberSubfamily x).card < S.card ∧
    ∃ f : Finset α → Finset α, Set.InjOn f S ∧ ∀ A ∈ S, f A ∈ F ∧ A \ f A = {x}

theorem Demand.matching (h : Demand d F x) : ManyPairs d F x := by
  obtain ⟨R,hr,hc,f,hinj,hf⟩ := partial_matching _ _ _ h
  have ha (U : Finset α) (hu : U ∈ R) : (insert x U).erase x = U :=
    erase_insert (mem_memberSubfamily.mp (hr hu)).2
  have hi : Set.InjOn (fun U : Finset α => insert x U) R := by
    intro U hu V hv he
    exact (ha _ hu).symm.trans ((congrArg (fun A : Finset α => A.erase x) he).trans (ha _ hv))
  refine ⟨R.image (insert x),?_,by rwa [card_image_of_injOn hi],fun A => f (A.erase x),?_,?_⟩
  · intro A hA
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hA
    exact (mem_memberSubfamily.mp (hr hu)).1
  · intro A hA B hB he
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hA
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hB
    change f ((insert x U).erase x) = f ((insert x V).erase x) at he
    rw [ha U hu,ha V hv] at he
    exact congrArg (insert x) (hinj hu hv he)
  intro A hA
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hA
  simp only [ha U hu]
  obtain ⟨hb,hxb,hsub⟩ := mem_extensions.mp (hf U hu)
  refine ⟨hb,?_⟩
  ext i
  have hh : i ∈ U → i ∈ f U := fun h' => hsub h'
  by_cases he : i = x
  · simp [he,hxb]
  simp only [mem_insert,mem_sdiff,mem_singleton,he]
  tauto

theorem Least.matching [Fintype α] (h : Least d F) (hx : x ∈ usedPoints F) :
    ManyPairs d F x := (h.demand hx).matching

theorem layer_small_matching (h : Layer d F) (x : α) : ¬ ManyPairs d F x := by
  obtain ⟨r,Q,hr,hq,rfl⟩ := h
  rintro ⟨R,hR,hc,f,hinj,hf⟩
  rw [layer_shadow hr.le (by omega)] at hc
  have him (U : Finset α) (hu : U ∈ R) :
      Q \ f U ∈ Q.powersetCard d ∧ x ∈ Q \ f U := by
    obtain ⟨hb,he⟩ := hf U hu
    obtain ⟨hs,ht⟩ := mem_powersetCard.mp hb
    obtain ⟨hx,hn⟩ := mem_sdiff.mp (show x ∈ U \ f U by rw [he];simp)
    exact ⟨mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hs,ht,hq];omega⟩,
      mem_sdiff.mpr ⟨(mem_powersetCard.mp (hR hu)).1 hx,hn⟩⟩
  apply hc.not_ge
  refine card_le_card_of_injOn (fun U => (Q \ f U).erase x) ?_ ?_
  · intro U hu
    obtain ⟨hm,hx⟩ := him U hu
    exact mem_memberSubfamily.mpr ⟨by rwa [insert_erase hx],notMem_erase _ _⟩
  intro U hu V hv he
  have heq := congrArg (insert x) he
  change insert x ((Q \ f U).erase x) = insert x ((Q \ f V).erase x) at heq
  rw [insert_erase (him U hu).2,insert_erase (him V hv).2] at heq
  have hh := congrArg (Q \ ·) heq
  rw [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (hf U hu).1).1,
     Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (hf V hv).1).1] at hh
  exact hinj hu hv hh

def MatchingTest : Prop :=
  ∀ n d : ℕ, 3 ≤ d → ∀ F : Finset (Finset (Fin n)), IsAC F → F.vcDim ≤ d →
    Large d F → Tight d F → ∃ x ∈ usedPoints F, ¬ ManyPairs d F x

theorem solve_matching (h : MatchingTest) (n d : ℕ) (hd : 1 ≤ d) : SolvesAt (Fin n) d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro G hn ha hv hl
    by_cases hlt : G.card < (shadow d G).card
    · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
    have hL : Layer d G := by
      by_contra hno
      obtain ⟨K,_,hk⟩ := residual_below hd hn ha hv hl (le_of_not_gt hlt) hno
      obtain ⟨H,hH⟩ := least_at_dimension hk (fun j hj hlt' => ih j hlt' hj)
      obtain ⟨x,hx,hx'⟩ := h n d hk.three_le H hH.ac hH.vc hH.large hH.tight
      exact hx' (hH.matching hx)
    exact ⟨(layer_eq_card hL).le,fun _ => hL,layer_eq_card⟩

theorem conjecture_iff_matching : Conjecture ↔ MatchingTest := by
  constructor
  · intro h n d hd G ha hv hl ht
    have hL := (h n d (by omega) G ht.nonempty ha hv hl).2.mp ht.equal
    obtain ⟨x,hx,_⟩ := layer_anchor (by omega) hL
    exact ⟨x,hx,layer_small_matching hL x⟩
  exact fun h n d hd => solve_matching h n d hd

end VCShadow.Descent
#print axioms VCShadow.Descent.Least.matching
#print axioms VCShadow.Descent.conjecture_iff_matching
