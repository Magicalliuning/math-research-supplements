import PeelInduction

/-!
# Keeping a terminal member and passing to its internal exchanges
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α γ : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {r : Finset α → γ} {Q : Finset α} {x y : α}

theorem Peel.terminal (h : Peel F ∅ r) (hne : F.Nonempty) :
    ∃ B ∈ F, Peel F B r := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hh : Solid F r
    · obtain ⟨B,hB⟩ := hne
      exact ⟨B,hB,fun _ hg => Or.inl (fun A ha C hc => hh A (hg ha) C (hg hc))⟩
    obtain ⟨i,hi,_,u,hr⟩ := (h F Subset.rfl).resolve_left hh
    have hs : F.nonMemberSubfamily i ⊆ F := fun _ ha => (mem_nonMemberSubfamily.mp ha).1
    have hss : F.nonMemberSubfamily i ⊂ F := by
      obtain ⟨A,ha,hxA⟩ := mem_used.mp hi
      exact ⟨hs,fun h' => (mem_nonMemberSubfamily.mp (h' ha)).2 hxA⟩
    have hn : (F.nonMemberSubfamily i).Nonempty := by
      by_contra h0
      have hall (A : Finset α) (ha : A ∈ F) : i ∈ A := by_contra fun h' =>
        h0 ⟨A,mem_nonMemberSubfamily.mpr ⟨ha,h'⟩⟩
      exact hh (fun A ha C hc => (hr A ha (hall A ha)).trans (hr C hc (hall C hc)).symm)
    obtain ⟨B,hB,hgood⟩ := ih _ hss (h.sub hs) hn
    refine ⟨B,hs hB,?_⟩
    intro G hg
    by_cases hx : i ∈ usedPoints G
    · exact Or.inr ⟨i,hx,(mem_nonMemberSubfamily.mp hB).2,u,fun A ha => hr A (hg ha)⟩
    exact hgood G (fun A ha => mem_nonMemberSubfamily.mpr ⟨hg ha,fun h' => hx (in_used ha h')⟩)

theorem Peel.exchanges (h : Peel F Q card) (hac : IsAC F) (hx : x ∈ Q) (y : α) :
    Peel (twins x y F) Q card := by
  intro G hg
  let H := G.image (insert x)
  have hsub : H ⊆ F := by
    intro X hX
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hX
    exact (twins_lift hac (hg ha)).2.2.1
  have hs (A : Finset α) (ha : A ∈ G) :
      insert x A ∈ H ∧ (insert x A).card = A.card+1 :=
    ⟨mem_image_of_mem _ ha,card_insert_of_notMem (twins_lift hac (hg ha)).1⟩
  rcases h H hsub with hsolid | ⟨i,hi,hiq,t,ht⟩
  · left
    intro A ha B hb
    have he := hsolid _ (hs A ha).1 _ (hs B hb).1
    rw [(hs A ha).2,(hs B hb).2] at he
    exact Nat.succ.inj he
  obtain ⟨D,hD,hiD⟩ := mem_used.mp hi
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hD
  have hix : i ≠ x := fun he => hiq (he.symm ▸ hx)
  refine Or.inr ⟨i,in_used ha ((mem_insert.mp hiD).resolve_left hix),hiq,t-1,?_⟩
  intro B hb hib
  have he := ht _ (hs B hb).1 (mem_insert_of_mem hib)
  rw [(hs B hb).2] at he
  omega

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Peel.terminal
#print axioms VCShadow.FieldProof.Peel.exchanges
