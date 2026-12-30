import LastAll

/-!
# Keeping a set of coordinates until the last projection steps

A set Z meets every short difference from a smaller to a larger row.
Each row has at least d-1 points outside Z. Every projection keeping Z
then satisfies the shadow bound without an extra empty trace.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G P : Finset (Finset α)}
    {Q Z A B : Finset α} {d k t : ℕ} {x y : α}

structure Protected (d : ℕ) (F : Finset (Finset α)) (Z : Finset α) : Prop where
  outside : ∀ A ∈ F, d ≤ (A \ Z).card + 1
  hit : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → (A \ B).card < d →
    ∃ i ∈ A \ B, i ∈ Z

theorem Protected.sub (h : Protected d F Z) (hs : G ⊆ F) : Protected d G Z :=
  ⟨fun A ha => h.outside A (hs ha),fun A ha B hb => h.hit A (hs ha) B (hs hb)⟩

theorem Protected.no_rise (h : Protected d F Z) (ht : t < d)
    (hq : Z ⊆ Q ∨ Q ⊆ Z) (x : α) : ¬ Rise F Q t x := by
  rintro ⟨A,ha,B,hb,hx,he,hc,hl⟩
  have hd : A \ B ⊆ A \ Q := by
    intro i hi
    obtain ⟨hia,hib⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hia,fun hiQ => hib
      (mem_inter.mp (he.symm.subset (mem_insert_of_mem (mem_inter.mpr ⟨hiQ,hia⟩)))).2⟩
  obtain ⟨i,hi,hiz⟩ := h.hit A ha B hb hl ((card_le_card hd).trans_lt (hc.trans_lt ht))
  have hn := (mem_sdiff.mp (hd hi)).2
  rcases hq with hq | hq
  · exact hn (hq hiz)
  have hs : A \ Z ⊂ A \ Q :=
    ⟨sdiff_subset_sdiff Subset.rfl hq,fun hh => (mem_sdiff.mp (hh (hd hi))).2 hiz⟩
  have := card_lt_card hs
  have := h.outside A ha
  omega

theorem Protected.state_le (h : Protected d F Z)
    (st : State F Q t k P G) (hv : P.vcDim ≤ k) (hl : ∀ A ∈ F, d ≤ A.card)
    (he : t+k = d) (hq : Z ⊆ Q ∨ Q ⊆ Z) : P.card ≤ G.card := by
  induction Q using Finset.strongInductionOn generalizing t k P G with
  | _ Q ih =>
    rcases Q.eq_empty_or_nonempty with rfl | hn
    · exact st.empty (by rw [he];exact hl)
    cases k with
    | zero => exact st.vc_zero hv
    | succ k =>
      have hp : ∃ x ∈ Q, Z ⊆ Q.erase x ∨ Q.erase x ⊆ Z := by
        by_cases hs : Q ⊆ Z
        · obtain ⟨i,hi⟩ := hn
          exact ⟨i,hi,Or.inr ((erase_subset _ _).trans hs)⟩
        obtain ⟨i,hi⟩ := sdiff_nonempty.mpr hs
        exact ⟨i,(mem_sdiff.mp hi).1,Or.inl (subset_erase.mpr
          ⟨hq.resolve_right hs,(mem_sdiff.mp hi).2⟩)⟩
      obtain ⟨i,hi,hi'⟩ := hp
      have h0 := ih _ (erase_ssubset hi) (st.project i) (project_vc hv i) he hi'
      have h1 := ih _ (erase_ssubset hi) (st.double hi
        (h.no_rise (by omega) hq i)) (double_vc hv i) (by omega) hi'
      rw [← section_count i P,← section_count i G]
      exact Nat.add_le_add h0 h1

theorem Protected.traces_le (h : Protected d F Z) (hv : (traces Q F).vcDim ≤ d)
    (hl : ∀ A ∈ F, d ≤ A.card) (hq : Z ⊆ Q ∨ Q ⊆ Z) :
    (traces Q F).card ≤ (traces Q (shadow d F)).card :=
  h.state_le (initial_state d F Q) hv hl (zero_add d) hq

theorem Protected.good [Fintype α] (h : Protected d F Z) (hv : F.vcDim ≤ d)
    (hl : Large d F) (hx : x ∉ Z) (hy : y ∉ Z) : GoodProjection d F x y := by
  unfold GoodProjection
  rw [cut_as_trace,cut_as_trace]
  exact h.traces_le (traces_vc hv _) (fun A ha => Nat.le_of_succ_le (hl A ha))
    (Or.inl (subset_erase.mpr ⟨subset_erase.mpr ⟨subset_univ _,hx⟩,hy⟩))

theorem Protected.member (h : Protected (k+1) F Z) (x : α) :
    Protected k (F.memberSubfamily x) Z := by
  constructor
  · intro A ha
    obtain ⟨hA,_⟩ := mem_memberSubfamily.mp ha
    have hh := h.outside _ hA
    have hsub : insert x A \ Z ⊆ insert x (A \ Z) := by
      intro i hi
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
      exact mem_insert.mpr ((mem_insert.mp h1).imp_right fun hh' => mem_sdiff.mpr ⟨hh',h2⟩)
    have := (card_le_card hsub).trans (card_insert_le _ _)
    omega
  intro A ha B hb hl hc
  obtain ⟨hA,hxa⟩ := mem_memberSubfamily.mp ha
  obtain ⟨hB,hxb⟩ := mem_memberSubfamily.mp hb
  have he : insert x A \ insert x B = A \ B := by
    ext i
    by_cases hi : i = x
    · simp [hi,hxa]
    simp [hi]
  have hh := h.hit _ hA _ hB (by rw [card_insert_of_notMem hxa,card_insert_of_notMem hxb];omega)
    (by rw [he];omega)
  rwa [he] at hh

theorem Protected.exchange (h : Protected (k+1) F Z) (hac : IsAC F) (x y : α) :
    Protected k (twins x y F) Z := by
  apply (h.member x).sub
  intro U hu
  obtain ⟨hx,_,hU,_⟩ := twins_lift hac hu
  exact mem_memberSubfamily.mpr ⟨hU,hx⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Protected.traces_le
#print axioms VCShadow.FieldProof.Protected.exchange
