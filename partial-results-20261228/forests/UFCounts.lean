import UFType

/- The paired deletion identity is due to the preceding OMA reduction H1
   (see PR #281469). We use its partition into eligible and blocked classes
   to calibrate the signed count and to avoid division by any count. -/
open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests
noncomputable section
namespace ForestStep
variable {V : Type} [Fintype V] (G : SimpleGraph V) (e f : Sym2 V)

def marked (S : Set (Sym2 V)) :=
  {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ S ⊆ F}

def ready (S : Set (Sym2 V)) :=
  {F : Set (Sym2 V) | F ∈ marked G S ∧ f ∉ F ∧ (fromEdgeSet (insert f F)).IsAcyclic}

def blocked (S : Set (Sym2 V)) :=
  {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧
      S ⊆ F ∧ f ∉ F ∧ ¬ (fromEdgeSet (insert f F)).IsAcyclic}

omit [Fintype V] in
theorem ready_ncard (hf : f ∈ G.edgeSet) {S : Set (Sym2 V)} (hs : f ∉ S) :
    (ready G f S).ncard = numForests G (insert f S) := by
  classical
  change _ = (marked G (insert f S)).ncard
  refine Set.ncard_congr (fun A _ ↦ insert f A) ?_ ?_ ?_
  · rintro A ⟨⟨ha, _, hsa⟩, _, hac⟩
    exact ⟨Set.insert_subset hf ha, hac,
      Set.insert_subset (Set.mem_insert _ _) (hsa.trans (Set.subset_insert _ _))⟩
  · intro A B hA hB heq
    ext x
    by_cases hx : x = f
    · subst x
      simp only [hA.2.1, hB.2.1]
    have h : x ∈ insert f A ↔ x ∈ insert f B := by rw [heq]
    simpa [hx] using h
  · rintro B ⟨hb, ac, hsb⟩
    have he : insert f (B \ {f}) = B := by
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem (hsb (Set.mem_insert _ _))]
    refine ⟨B \ {f}, ⟨⟨Set.sdiff_subset.trans hb, ac.anti (fromEdgeSet_mono Set.sdiff_subset), ?_⟩,
      fun h ↦ h.2 rfl, he.symm ▸ ac⟩, he⟩
    intro x hx
    refine ⟨hsb (Set.mem_insert_of_mem _ hx), ?_⟩
    rintro rfl
    exact hs hx

theorem partition (hf : f ∈ G.edgeSet) {S : Set (Sym2 V)} (hs : f ∉ S) :
    numForests G S = 2 * numForests G (insert f S) + (blocked G f S).ncard := by
  classical
  have eq : marked G S =
      (marked G (insert f S) ∪ ready G f S) ∪ blocked G f S := by
    ext A
    constructor
    · intro h
      by_cases hmem : f ∈ A
      · exact Or.inl (Or.inl ⟨h.1, h.2.1, Set.insert_subset hmem h.2.2⟩)
      by_cases hac : (fromEdgeSet (insert f A)).IsAcyclic
      · exact Or.inl (Or.inr ⟨h, hmem, hac⟩)
      exact Or.inr ⟨h.1, h.2.1, h.2.2, hmem, hac⟩
    · rintro ((h|h)|h)
      · exact ⟨h.1,h.2.1,(Set.subset_insert _ _).trans h.2.2⟩
      · exact h.1
      · exact ⟨h.1,h.2.1,h.2.2.1⟩
  have dis₁ : Disjoint (marked G (insert f S)) (ready G f S) :=
    Set.disjoint_left.mpr (fun _ ha hb ↦ hb.2.1 (ha.2.2 (Set.mem_insert _ _)))
  have dis₂ : Disjoint (marked G (insert f S) ∪ ready G f S) (blocked G f S) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ (ha|ha) hb
    · exact hb.2.2.2.1 (ha.2.2 (Set.mem_insert _ _))
    · exact hb.2.2.2.2 ha.2.2
  change (marked G S).ncard = _
  rw [eq, Set.ncard_union_eq dis₂, Set.ncard_union_eq dis₁, ready_ncard G f hf hs, two_mul]
  rfl

def slack : ℤ := (numForests G {e} : ℤ) * numForests G {f} -
  (numForests G {e,f} : ℤ) * numForests G ∅

theorem exact_difference (hf : f ∈ G.edgeSet) (hne : e ≠ f) :
    slack G e f =
      (numForests G {f} : ℤ) * (blocked G f {e}).ncard -
      (numForests G {e, f} : ℤ) * (blocked G f ∅).ncard := by
  have h₀ := partition G f hf (S := ∅) (by simp)
  have h₁ := partition G f hf (S := {e}) (by simpa using Ne.symm hne)
  rw [show insert f ({e} : Set (Sym2 V)) = {e,f} from Set.pair_comm f e] at h₁
  rw [show insert f (∅ : Set (Sym2 V)) = {f} by ext; simp] at h₀
  unfold slack
  rw [h₁, h₀]
  push_cast
  ring

theorem pair_iff (hf : f ∈ G.edgeSet) (hne : e ≠ f) :
    numForests G {e,f} * (blocked G f ∅).ncard ≤
      numForests G {f} * (blocked G f {e}).ncard ↔ 0 ≤ slack G e f := by
  rw [exact_difference G e f hf hne, sub_nonneg]
  norm_cast

def admissible : Prop :=
    e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ e ≠ f ∧ ¬ G.IsBridge e ∧ ¬ G.IsBridge f ∧
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ e ∈ p.edges ∧ f ∈ p.edges

theorem statement_iff :
    OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1.H2 ↔
    ∀ (A : Type) [Fintype A] (H : SimpleGraph A) (i j : Sym2 A),
      admissible H i j → 0 ≤ slack H i j := by
  constructor
  · rintro h A _ H i j ⟨hi, hj, hn, hb, hc, hp⟩
    exact (pair_iff H i j hj hn).mp (h A H i j hi hj hn hb hc hp)
  · intro h A _ H i j hi hj hn hb hc hp
    exact (pair_iff H i j hj hn).mpr (h A H i j ⟨hi, hj, hn, hb, hc, hp⟩)

end ForestStep
