import MixedCore

/-!
# Choosing a common effective size separately at each deletion

Each retained row may be lifted to any intermediate size between its
trace size and the size of a preimage. At a point, pairwise compatibility
of those integer intervals suffices to give a single choice.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {d : ℕ} {Q X Y : Finset α} {x : α}

def Allows (d : ℕ) (F : Finset (Finset α)) (Q X : Finset α) (s : ℕ) : Prop :=
  d ≤ s ∧ X.card ≤ s ∧ ∃ A ∈ F, Q ∩ A = X ∧ s ≤ A.card

def ShortOf (F : Finset (Finset α)) (Q X Y : Finset α) : Prop :=
  ∀ A ∈ F, Q ∩ A = Y → A.card < X.card

def Conflicts (F : Finset (Finset α)) (Q : Finset α) (G : Finset (Finset α)) : Prop :=
  (usedPoints G).Nonempty ∧
    ∀ i ∈ usedPoints G, ∃ X ∈ G, ∃ Y ∈ G, i ∈ X ∧ i ∈ Y ∧ ShortOf F Q X Y

theorem common_size (hl : ∀ A ∈ F, d ≤ A.card)
    (hx : x ∈ usedPoints G)
    (hh : ¬ ∃ X ∈ G, ∃ Y ∈ G, x ∈ X ∧ x ∈ Y ∧ ShortOf F Q X Y) :
    ∃ s : ℕ, ∀ Y ∈ G, x ∈ Y → Allows d F Q Y s := by
  obtain ⟨B,hb,hxb⟩ := mem_used.mp hx
  obtain ⟨T,ht,hmax⟩ := (G.filter fun A => x ∈ A).exists_max_image card
    ⟨B,mem_filter.mpr ⟨hb,hxb⟩⟩
  obtain ⟨hT,hxt⟩ := mem_filter.mp ht
  refine ⟨max d T.card,?_⟩
  intro Y hy hxy
  have hty := hmax Y (mem_filter.mpr ⟨hy,hxy⟩)
  have hno : ¬ ShortOf F Q T Y := fun hs => hh ⟨T,hT,Y,hy,hxt,hxy,hs⟩
  unfold ShortOf at hno
  push Not at hno
  obtain ⟨A,ha,he,hc⟩ := hno
  exact ⟨le_max_left _ _,hty.trans (le_max_right _ _),A,ha,he,max_le (hl A ha) hc⟩

theorem choose_sizes (hl : ∀ A ∈ F, d ≤ A.card) (hg : G ⊆ traces Q F)
    (hn : ∀ H ⊆ G, ¬ Conflicts F Q H) :
    ∃ r : Finset α → ℕ, (∀ A ∈ G, Allows d F Q A (r A)) ∧ Peel G ∅ r := by
  classical
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    rcases (usedPoints G).eq_empty_or_nonempty with he | hp
    · refine ⟨fun _ => d,?_,fun _ _ => Or.inl (fun _ _ _ _ => rfl)⟩
      intro A ha
      have hem := eq_empty_of_forall_notMem (s := A)
        (fun i hi => notMem_empty i (he ▸ in_used ha hi))
      obtain ⟨B,hb,heq⟩ := mem_image.mp (hg ha)
      exact ⟨le_rfl,by rw [hem];simp,B,hb,heq,hl B hb⟩
    have hh := hn G Subset.rfl
    unfold Conflicts at hh
    rw [and_iff_right hp] at hh
    obtain ⟨i,hi,hno⟩ := not_forall₂.mp hh
    obtain ⟨s,hs⟩ := common_size hl hi hno
    have hsub : G.nonMemberSubfamily i ⊆ G := fun _ ha => (mem_nonMemberSubfamily.mp ha).1
    have hss : G.nonMemberSubfamily i ⊂ G := by
      obtain ⟨A,ha,hxA⟩ := mem_used.mp hi
      exact ⟨hsub,fun h' => (mem_nonMemberSubfamily.mp (h' ha)).2 hxA⟩
    obtain ⟨r,hr,hpeel⟩ := ih _ hss (hsub.trans hg) (fun H hH => hn H (hH.trans hsub))
    let r' := fun A : Finset α => if i ∈ A then s else r A
    refine ⟨r',?_,?_⟩
    · intro A ha
      by_cases hx : i ∈ A
      · rw [show r' A = s from if_pos hx]
        exact hs A ha hx
      rw [show r' A = r A from if_neg hx]
      exact hr A (mem_nonMemberSubfamily.mpr ⟨ha,hx⟩)
    intro H hH
    by_cases hx : i ∈ usedPoints H
    · exact Or.inr ⟨i,hx,notMem_empty _,s,fun _ _ hi => if_pos hi⟩
    have haway (A : Finset α) (ha : A ∈ H) : i ∉ A := fun hi => hx (in_used ha hi)
    have he (A : Finset α) (ha : A ∈ H) : r' A = r A := if_neg (haway _ ha)
    rcases hpeel H (fun A ha => mem_nonMemberSubfamily.mpr ⟨hH ha,haway A ha⟩) with
      hh | ⟨j,hj,he',t,ht⟩
    · exact Or.inl fun A ha B hb => (he A ha).trans ((hh A ha B hb).trans (he B hb).symm)
    exact Or.inr ⟨j,hj,he',t,fun A ha hjA => (he A ha).trans (ht A ha hjA)⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.choose_sizes
