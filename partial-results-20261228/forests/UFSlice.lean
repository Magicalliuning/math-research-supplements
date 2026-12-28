import UFCounts

namespace ForestStep
open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests
noncomputable section
variable {V : Type} [Fintype V]
/-- The four counts on a common space of subsets omitting both marks.
C is the deleted set and S is the subset of C to be inserted. -/
def eligible (G : SimpleGraph V) (C S : Set (Sym2 V)) :=
  {T : Set (Sym2 V) | T ⊆ G.edgeSet ∧ Disjoint T C ∧ (fromEdgeSet (S ∪ T)).IsAcyclic}

omit [Fintype V] in
theorem eligible_count (G : SimpleGraph V) (C S : Set (Sym2 V))
    (hG : S ⊆ G.edgeSet) (hC : S ⊆ C) :
    (eligible G C S).ncard = {T ∈ marked G S | T ∩ C = S}.ncard := by
  classical
  refine Set.ncard_congr (fun T _ ↦ S ∪ T) ?_ ?_ ?_
  · rintro T ⟨hT, hd, ha⟩
    refine ⟨⟨Set.union_subset hG hT,ha,Set.subset_union_left⟩, ?_⟩
    rw [Set.union_inter_distrib_right, Set.inter_eq_self_of_subset_left hC,
      Set.disjoint_iff_inter_eq_empty.mp hd, Set.union_empty]
  · intro T R hT hR hu
    ext x
    by_cases hx : x ∈ S
    · have nT : x ∉ T := fun h ↦ Set.disjoint_left.mp hT.2.1 h (hC hx)
      have nR : x ∉ R := fun h ↦ Set.disjoint_left.mp hR.2.1 h (hC hx)
      simp [nT,nR]
    have h : x ∈ S ∪ T ↔ x ∈ S ∪ R := by rw [hu]
    simpa [hx] using h
  · rintro U ⟨⟨hU,hA,hs⟩,heq⟩
    have h : S ∪ (U \ C) = U := by
      ext x
      by_cases hx : x ∈ C
      · have he : x ∈ S ↔ x ∈ U := by rw [← heq]; simp [hx]
        simp [hx,he]
      · have hn : x ∉ S := fun h ↦ hx (hC h)
        simp [hx,hn]
    refine ⟨U \ C, ⟨Set.sdiff_subset.trans hU, Set.disjoint_left.mpr (fun _ h ↦ h.2), ?_⟩, h⟩
    rw [h]
    exact hA

/-- A disjoint classification by membership of a single edge. -/
theorem split_by (s : Set (Set (Sym2 V))) (e : Sym2 V) :
    s.ncard = {T ∈ s | e ∈ T}.ncard + {T ∈ s | e ∉ T}.ncard := by
  classical
  have eq : {T ∈ s | e ∈ T} ∪ {T ∈ s | e ∉ T} = s := by
    ext T
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hd : Disjoint {T ∈ s | e ∈ T} {T ∈ s | e ∉ T} :=
    Set.disjoint_left.mpr (fun _ h k ↦ k.2 h.2)
  rw [← Set.ncard_union_eq hd, eq]

variable (G : SimpleGraph V) (e f : Sym2 V)

def base : ℕ := (eligible G {e,f} ∅).ncard
def onlyE : ℕ := (eligible G {e,f} {e}).ncard
def onlyF : ℕ := (eligible G {e,f} {f}).ncard
def together : ℕ := (eligible G {e,f} {e,f}).ncard

theorem counts (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hn : e ≠ f) :
    numForests G {e,f} = together G e f ∧
    numForests G {e} = together G e f + onlyE G e f ∧
    numForests G {f} = together G e f + onlyF G e f ∧
    numForests G ∅ = together G e f + onlyE G e f + (onlyF G e f + base G e f) := by
  classical
  let A := marked G ∅
  let s := {T ∈ A | e ∈ T}
  let t := {T ∈ A | e ∉ T}
  have ct : {T ∈ s | f ∈ T}.ncard = together G e f := by
    unfold together
    rw [eligible_count G ({e,f} : Set (Sym2 V)) ({e,f} : Set (Sym2 V)) (Set.insert_subset he (Set.singleton_subset_iff.mpr hf)) Set.Subset.rfl]
    congr 1
    ext T
    simp only [s, A, marked, Set.mem_ofPred_eq, Set.empty_subset, and_true,
      Set.insert_subset_iff, Set.singleton_subset_iff, Set.inter_eq_right]
    tauto
  have ce : {T ∈ s | f ∉ T}.ncard = onlyE G e f := by
    unfold onlyE
    rw [eligible_count _ _ _ (by simp [he]) (by simp)]
    congr 1
    ext T
    have aux : T ∩ ({e,f} : Set (Sym2 V)) = {e} ↔ e ∈ T ∧ f ∉ T := by
      constructor
      · intro h
        refine ⟨(show e ∈ T ∩ ({e,f} : Set (Sym2 V)) by rw [h]; simp).1, ?_⟩
        intro hft
        have h' : f ∈ T ∩ ({e,f} : Set (Sym2 V)) := ⟨hft,by simp⟩
        rw [h] at h'
        exact hn.symm h'
      · rintro ⟨het,hft⟩
        ext x
        by_cases hx : x = e
        · simp [hx,het]
        by_cases hxf : x = f <;> simp [hx,hxf,hft,hn.symm]
    simp only [s,A,marked,Set.mem_ofPred_eq,Set.empty_subset,and_true,
      Set.singleton_subset_iff,aux]
    tauto
  have cf : {T ∈ t | f ∈ T}.ncard = onlyF G e f := by
    unfold onlyF
    rw [eligible_count _ _ _ (by simp [hf]) (by simp)]
    congr 1
    ext T
    have aux : T ∩ ({e,f} : Set (Sym2 V)) = {f} ↔ e ∉ T ∧ f ∈ T := by
      constructor
      · intro h
        refine ⟨?_,(show f ∈ T ∩ ({e,f} : Set (Sym2 V)) by rw [h]; simp).1⟩
        intro het
        have h' : e ∈ T ∩ ({e,f} : Set (Sym2 V)) := ⟨het,by simp⟩
        rw [h] at h'
        exact hn h'
      · rintro ⟨het,hft⟩
        ext x
        by_cases hx : x = f
        · simp [hx,hft]
        by_cases hxe : x = e <;> simp [hx,hxe,het,hn]
    simp only [t,A,marked,Set.mem_ofPred_eq,Set.empty_subset,and_true,
      Set.singleton_subset_iff,aux]
    tauto
  have cb : {T ∈ t | f ∉ T}.ncard = base G e f := by
    unfold base
    rw [eligible_count _ _ _ (by simp) (by simp)]
    congr 1
    ext T
    simp only [t,A,Set.mem_ofPred_eq,←Set.disjoint_iff_inter_eq_empty]
    have hd : Disjoint T ({e,f} : Set (Sym2 V)) ↔ e ∉ T ∧ f ∉ T := by
      rw [disjoint_comm]
      simp
    rw [hd]
    tauto
  have hEF : numForests G {e,f} = {T ∈ s | f ∈ T}.ncard := by
    unfold numForests
    congr 1
    ext T
    simp [s,A,marked,Set.insert_subset_iff]; tauto
  have hE : numForests G {e} = s.ncard := by
    unfold numForests
    congr 1
    ext T
    simp [s,A,marked]; tauto
  have hF : numForests G {f} = {T ∈ s | f ∈ T}.ncard + {T ∈ t | f ∈ T}.ncard := by
    change (marked G {f}).ncard = _
    rw [split_by (marked G {f}) e]
    congr 2 <;> ext T <;> simp [s,t,A,marked] <;> tauto
  have hZ : numForests G ∅ = s.ncard + t.ncard := split_by A e
  rw [hEF,hE,hF,hZ,split_by s f,split_by t f,ct,ce,cf,cb]
  simp

theorem signed_determinant (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hn : e ≠ f) :
    slack G e f =
      (onlyE G e f : ℤ) * onlyF G e f - (base G e f : ℤ) * together G e f := by
  obtain ⟨h,h₁,h₂,h₃⟩ := counts G e f he hf hn
  unfold slack
  rw [h,h₁,h₂,h₃]
  push_cast
  ring

end
end ForestStep
