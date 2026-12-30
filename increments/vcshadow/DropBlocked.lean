import LeastFailure

/-!
# A full VC witness among singleton differences at every point

At x shorten all rows whose x-deletion has no other containing
member. If there is nothing to shorten, use the strict link count.
In either case the remaining positive tails already shatter d points.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {x : α} {A B U T : Finset α} {d k : ℕ}

open Classical in
noncomputable def movable (F : Finset (Finset α)) (x : α) :=
  F.filter (Free F x)

theorem mem_movable : A ∈ movable F x ↔ A ∈ F ∧ Free F x A := by
  classical
  exact mem_filter

open Classical in
noncomputable def blocked (F : Finset (Finset α)) (x : α) :=
  (F.memberSubfamily x).filter fun X => ∃ B ∈ F, x ∉ B ∧ X ⊆ B

theorem mem_blocked : U ∈ blocked F x ↔
    insert x U ∈ F ∧ x ∉ U ∧ ∃ B ∈ F, x ∉ B ∧ U ⊆ B := by
  classical
  rw [blocked,mem_filter,mem_memberSubfamily,and_assoc]

theorem blocked_eq (ha : IsAC F) (x : α) :
    blocked F x = positive F x (movable F x) := by
  ext U
  rw [mem_blocked,positive,mem_memberSubfamily,mem_sdiff,mem_movable]
  constructor
  · rintro ⟨hF,hx,B,hb,hxb,hub⟩
    refine ⟨⟨hF,fun hh => ?_⟩,hx⟩
    have he := hh.2.2 B hb (by rwa [erase_insert hx])
    exact hxb (he.symm ▸ mem_insert_self _ _)
  rintro ⟨⟨hf,hn⟩,hx⟩
  refine ⟨hf,hx,?_⟩
  by_contra hno
  apply hn
  refine ⟨hf,mem_insert_self _ _,?_⟩
  intro B hb hsub
  rw [erase_insert hx] at hsub
  have hxb : x ∈ B := by_contradiction fun h => hno ⟨B,hb,h,hsub⟩
  exact (ha _ hf _ hb (insert_subset_iff.mpr ⟨hxb,hsub⟩)).symm

theorem blocked_sub : blocked F x ⊆ F.memberSubfamily x := by
  intro U hu
  obtain ⟨hf,hx,_⟩ := mem_blocked.mp hu
  exact mem_memberSubfamily.mpr ⟨hf,hx⟩

theorem tight_link_excess (ht : Tight (k+1) F) (hl : Large (k+1) F) (hx : x ∈ usedPoints F) :
    (shadow k (F.memberSubfamily x)).card < (F.memberSubfamily x).card := by
  have hh := split_shadow F k x
  have hc := card_memberSubfamily_add_card_nonMemberSubfamily x F
  have he := ht.equal
  obtain ⟨A,ha,hxa⟩ := mem_used.mp hx
  rcases (F.nonMemberSubfamily x).eq_empty_or_nonempty with h0 | hn
  · obtain ⟨T,htA,htc⟩ := exists_subset_card_eq
      (show k+1 ≤ (A.erase x).card by rw [card_erase_of_mem hxa];have := hl _ ha;omega)
    have hh' := card_pos.mpr (show (shadow (k+1) (project x F)).Nonempty from
      ⟨T,mem_shadow.mpr ⟨htc,A.erase x,mem_image_of_mem _ ha,htA⟩⟩)
    rw [h0,card_empty] at hc
    omega
  have hpr : F.nonMemberSubfamily x ⊂ F :=
    ⟨omit_sub _ _,fun hs => (mem_nonMemberSubfamily.mp (hs ha)).2 hxa⟩
  have := (ht.strict _ hpr hn).trans_le (card_le_card (shadow_mono (omit_project F x)))
  omega

theorem movable_selection (hn : (movable F x).Nonempty) : Selection F x (movable F x) :=
  ⟨fun _ ha => (mem_movable.mp ha).1,hn,fun _ ha => (mem_movable.mp ha).2⟩

variable [Fintype α]

theorem Least.link_full (h : Least d F) (hx : x ∈ usedPoints F) :
    ∃ T : Finset α, T.card = d ∧ (F.memberSubfamily x).Shatters T := by
  cases d with
  | zero => have := h.toResidualFamily.dimension;omega
  | succ k =>
    have hk := h.toResidualFamily.dimension
    have hle := tight_link_excess h.tight h.large hx
    have hl : Large k (F.memberSubfamily x) := by
      intro U hu
      obtain ⟨hU,hxU⟩ := mem_memberSubfamily.mp hu
      have hh := h.large _ hU
      rw [card_insert_of_notMem hxU] at hh
      omega
    have hn : ¬ (F.memberSubfamily x).vcDim ≤ k := fun hv =>
      hle.not_ge (h.below k (by omega) (by omega) _ (card_pos.mp (by omega))
        (link_ac h.ac x) hv hl).1
    rw [vc_iff] at hn
    push Not at hn
    obtain ⟨T,ht,hc⟩ := hn
    obtain ⟨U,hu,he⟩ := exists_subset_card_eq hc
    exact ⟨U,he,ht.mono_right hu⟩

theorem Least.blocked_full (h : Least d F) (hx : x ∈ usedPoints F) :
    ∃ T : Finset α, T.card = d ∧ (blocked F x).Shatters T := by
  rw [blocked_eq h.ac]
  rcases (movable F x).eq_empty_or_nonempty with he | hn
  · rw [he,positive,sdiff_empty]
    exact h.link_full hx
  obtain ⟨T,_,hc,hp,_⟩ := h.test (movable_selection hn)
  exact ⟨T,hc,hp⟩

theorem Least.singleton_patterns (h : Least d F) (hx : x ∈ usedPoints F) :
    ∃ T : Finset α, x ∉ T ∧ T.card = d ∧ ∀ P ⊆ T,
      ∃ A ∈ F, ∃ B ∈ F, A \ B = {x} ∧ T ∩ A = P ∧ A.card ≤ B.card := by
  obtain ⟨T,hc,ht⟩ := h.blocked_full hx
  obtain ⟨U,hu,htu⟩ := ht.exists_superset
  have hxt : x ∉ T := fun hh => (mem_blocked.mp hu).2.1 (htu hh)
  refine ⟨T,hxt,hc,?_⟩
  intro P hp
  obtain ⟨R,hr,he⟩ := ht hp
  obtain ⟨hA,hxr,B,hb,hxb,hs⟩ := mem_blocked.mp hr
  have hn : ¬ B ⊆ R := fun hh => hxb (by
    have h' := h.ac B hb _ hA (hh.trans (subset_insert _ _))
    exact h'.symm ▸ mem_insert_self _ _)
  have hlt := card_lt_card (show R ⊂ B from ⟨hs,hn⟩)
  refine ⟨_,hA,B,hb,?_,(inter_insert_of_notMem hxt).trans he,by
    rw [card_insert_of_notMem hxr];omega⟩
  ext i
  have hi : i ∈ R → i ∈ B := fun hh => hs hh
  by_cases hi' : i = x
  · simp [hi',hxb]
  simp only [mem_sdiff,mem_insert,mem_singleton,hi']
  tauto

end VCShadow.Descent
#print axioms VCShadow.Descent.Least.blocked_full
#print axioms VCShadow.Descent.Least.singleton_patterns
