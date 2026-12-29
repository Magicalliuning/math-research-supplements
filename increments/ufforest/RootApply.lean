import RootPair
import Pressure

/-!
# Pinned incidence and the disjoint step

Liuning Peng, developed with OpenAI Codex (GPT-6).
The ordinary incident sign was known before this formalization.
See Purbhoo, arXiv:2612.21051, and Bado, Cycle bounds, Section 3.
-/

open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests
namespace ForestRoots

lemma orient {V : Type} (e : Sym2 V) (x : V) (hx : x ∈ e) :
    ∃ i, e = s(x,i) := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hx with rfl|rfl
    · exact ⟨_,rfl⟩
    · exact ⟨_,Sym2.eq_swap⟩

theorem pinned {V : Type} [Fintype V] (G : SimpleGraph V)
    (P B : Set (Sym2 V)) (e f : Sym2 V) (hd : Disjoint P B)
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hne : e ≠ f)
    (ex : e ∉ P ∪ B) (fx : f ∉ P ∪ B)
    (h : ∃ x ∈ e, ∃ z ∈ f, (fromEdgeSet P).Reachable x z) :
    let Z := fun Q : Set (Sym2 V) =>
      ({F : Set (Sym2 V) | F ⊆ B ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard : ℤ)
    Z P * Z (insert e (insert f P)) ≤ Z (insert e P) * Z (insert f P) := by
  classical
  obtain ⟨x,hx,z,hz,k⟩ := h
  obtain ⟨i,rfl⟩ := orient e x hx
  obtain ⟨j,rfl⟩ := orient f z hz
  have t := incident P B x i z j hd (G.mem_edgeSet.mp he).ne
    (G.mem_edgeSet.mp hf).ne hne ex fx k
  dsimp only at t ⊢
  exact_mod_cast t

open OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1

section
variable {V : Type} [Fintype V]
private lemma partition (G : SimpleGraph V) (f : Sym2 V) (hf : f ∈ G.edgeSet) {S : Set (Sym2 V)} (hs : f ∉ S) :
    numForests G S = 2 * numForests G (insert f S) + {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧
      (fromEdgeSet F).IsAcyclic ∧ S ⊆ F ∧ f ∉ F ∧ ¬ (fromEdgeSet (insert f F)).IsAcyclic}.ncard := by
  classical
  let marked (S : Set (Sym2 V)) :=
    {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ S ⊆ F}

  let ready (S : Set (Sym2 V)) :=
    {F : Set (Sym2 V) | F ∈ marked S ∧ f ∉ F ∧ (fromEdgeSet (insert f F)).IsAcyclic}

  let blocked (S : Set (Sym2 V)) :=
    {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧
        S ⊆ F ∧ f ∉ F ∧ ¬ (fromEdgeSet (insert f F)).IsAcyclic}
  have ready_ncard :
      (ready S).ncard = numForests G (insert f S) := by
    change _ = (marked (insert f S)).ncard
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
  have eq : marked S =
      (marked (insert f S) ∪ ready S) ∪ blocked S := by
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
  have dis₁ : Disjoint (marked (insert f S)) (ready S) :=
    Set.disjoint_left.mpr (fun _ ha hb ↦ hb.2.1 (ha.2.2 (Set.mem_insert _ _)))
  have dis₂ : Disjoint (marked (insert f S) ∪ ready S) (blocked S) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ (ha|ha) hb
    · exact hb.2.2.2.1 (ha.2.2 (Set.mem_insert _ _))
    · exact hb.2.2.2.2 ha.2.2
  change (marked S).ncard = _
  rw [eq, Set.ncard_union_eq dis₂, Set.ncard_union_eq dis₁, ready_ncard, two_mul]
  rfl

end

theorem blockedOfSign {V : Type} [Fintype V] (G : SimpleGraph V)
    (e f : Sym2 V) (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hne : e ≠ f)
    (s :
      let B := G.edgeSet \ {e,f}
      let Z := fun Q : Set (Sym2 V) =>
        ({F : Set (Sym2 V) | F ⊆ B ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard : ℤ)
      Z ∅ * Z {e,f} ≤ Z {e} * Z {f}) :
    numForests G {e, f} *
      {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧
        (∅ : Set (Sym2 V)) ⊆ F ∧ f ∉ F ∧ ¬ (fromEdgeSet (insert f F)).IsAcyclic}.ncard ≤
    numForests G {f} *
      {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧
        ({e} : Set (Sym2 V)) ⊆ F ∧ f ∉ F ∧ ¬ (fromEdgeSet (insert f F)).IsAcyclic}.ncard := by
  let Z := fun (Q C : Set (Sym2 V)) =>
      ({F : Set (Sym2 V) | F ⊆ C ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard : ℤ)
  let B := G.edgeSet \ {e,f}
  have ie : insert e (∅ : Set (Sym2 V)) = {e} := by ext; simp
  have jf : insert f (∅ : Set (Sym2 V)) = {f} := by ext; simp
  have hs : Z ∅ B * Z {e,f} B ≤ Z {e} B * Z {f} B := s
  have heq : (G.edgeSet \ {e}) \ {f} = B := by ext; simp [B]; tauto
  have hfq : (G.edgeSet \ {f}) \ {e} = B := by ext; simp [B]; tauto
  have ee := splitCount ({e} : Set (Sym2 V)) (G.edgeSet \ {e}) f
    ⟨hf,by simpa using hne.symm⟩
  have ff := splitCount ({f} : Set (Sym2 V)) (G.edgeSet \ {f}) e
    ⟨he,by simpa using hne⟩
  have zz := splitCount (∅ : Set (Sym2 V)) G.edgeSet e he
  have tt := splitCount (∅ : Set (Sym2 V)) (G.edgeSet \ {e}) f
    ⟨hf,by simpa using hne.symm⟩
  have pair : insert f ({e} : Set (Sym2 V)) = {e,f} := Set.pair_comm f e
  dsimp only at ee ff zz tt
  rw [heq,pair] at ee
  rw [hfq] at ff
  rw [heq,jf] at tt
  rw [ie] at zz
  have bound : (numForests G {e,f} : ℤ)*numForests G ∅ ≤
      (numForests G {e} : ℤ)*numForests G {f} := by
    rw [initialCount G {e,f} (Set.insert_subset he (Set.singleton_subset_iff.mpr hf)),initialCount G ∅ (Set.empty_subset _),
        initialCount G {e} (Set.singleton_subset_iff.mpr he),initialCount G {f} (Set.singleton_subset_iff.mpr hf)]
    dsimp only
    rw [Set.sdiff_empty,zz,tt,ee,ff]
    change Z {e,f} B * ((Z ∅ B + Z {f} B) + (Z {e} B + Z {e,f} B)) ≤
      (Z {e} B + Z {e,f} B) * (Z {f} B + Z {e,f} B)
    linarith only [hs]
  have natBound : numForests G {e,f} * numForests G ∅ ≤
      numForests G {e} * numForests G {f} := by exact_mod_cast bound
  have p0 := partition G f hf (S := ∅) (by simp)
  have p1 := partition G f hf (S := {e}) (by simpa using hne.symm)
  rw [pair] at p1
  rw [jf] at p0
  rw [p0,p1] at natBound
  linarith only [natBound]

theorem commonEnd : OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro V _ G e f _ he hf hne touch _ _ _
  obtain ⟨x,hx,hy⟩ := touch
  apply blockedOfSign G e f he hf hne
  have t := pinned G ∅ (G.edgeSet \ {e,f}) e f (Set.empty_disjoint _) he hf hne
    (by simp) (by simp) ⟨x,hx,x,hy,.rfl⟩
  dsimp only at t ⊢
  have ie : insert e (∅ : Set (Sym2 V)) = {e} := by ext; simp
  have jf : insert f (∅ : Set (Sym2 V)) = {f} := by ext; simp
  rw [ie,jf] at t
  exact t

theorem pinnedStep : OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro V _ G P B e f w cross
  obtain ⟨_,_,hd,he,hf,hne,hep,hfp,heb,hfb⟩ := w
  dsimp only
  intro _ _
  exact pinned G P B e f hd he hf hne
    (fun t => t.elim hep heb) (fun t => t.elim hfp hfb) cross

theorem disjointOfRemaining (h : OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2) : OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1.H2 :=
  OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1.main pinnedStep h

theorem sameCycleOfRemaining (h : OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2) : OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1.H2 :=
  OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1.main commonEnd (disjointOfRemaining h)

end ForestRoots
