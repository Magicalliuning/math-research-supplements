import Xor

/-! On a wired configuration, separate b by deleting just the b-edges into
the component of a after b is isolated. No non-b edge changes. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join.Switch
open SimpleGraph
open scoped Classical
variable {n : ℕ} {a b i j : Fin n} {G H : SimpleGraph (Fin n)}

def trim (a b : Fin n) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := G.Adj i j ∧ ((isolate G b).Reachable a i ↔ (isolate G b).Reachable a j)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

lemma trim_le (G : SimpleGraph (Fin n)) (a b : Fin n) : trim a b G ≤ G :=
  fun _ _ e => e.1

lemma trim_keep (a : Fin n) (hi : i ≠ b) (hj : j ≠ b) (he : G.Adj i j) :
    (trim a b G).Adj i j :=
  ⟨he,reach_iff a (show (isolate G b).Adj i j from ⟨he,hi,hj⟩)⟩

lemma trim_sep (hab : a ≠ b) (G : SimpleGraph (Fin n)) :
    ¬ (trim a b G).Reachable a b := by
  have pass {i j} (h : (trim a b G).Reachable i j) :
      (isolate G b).Reachable a i ↔ (isolate G b).Reachable a j := by
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact Iff.rfl
    | cons e _ ih => exact e.2.trans ih
  have no : ¬(isolate G b).Reachable a b :=
    clear_path hab (fun e => e.2.2 rfl) (fun _ _ _ e => (e.2.1 rfl).elim)
  exact fun h => no ((pass h).mp (Reachable.refl _))

lemma trim_wired (hab : a ≠ b) (ht : touches G a b) :
    touches (trim a b G) a b := by
  let A := trim a b G
  let P i := A.Reachable a i ∨ A.Reachable b i
  have ha : P a := Or.inl (Reachable.refl _)
  have hb : P b := Or.inr (Reachable.refl _)
  have keep : isolate G b ≤ A := fun _ _ e => trim_keep _ e.2.1 e.2.2 e.1
  have mark (i) (e : G.Adj b i) : P i := by
    by_cases h : (isolate G b).Reachable a i
    · exact Or.inl (h.mono keep)
    have h' : ¬(isolate G b).Reachable a b := fun r => trim_sep hab G (r.mono keep)
    exact Or.inr (show A.Adj b i from ⟨e,iff_of_false h' h⟩).reachable
  have step (i j) (he : (G ⊔ link a b).Adj i j) : P i ↔ P j := by
    rcases he with e|e
    · by_cases hi : i=b
      · subst i;exact iff_of_true hb (mark j e)
      by_cases hj : j=b
      · subst j;exact iff_of_true (mark i e.symm) hb
      have he' : A.Adj i j := trim_keep a hi hj e
      exact or_congr (reach_iff a he') (reach_iff b he')
    · have h : (i=a ∧ j=b) ∨ (j=a ∧ i=b) := e.2
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact iff_of_true ha hb
      · exact iff_of_true hb ha
  exact fun i => (propagate ((with_link _ hab).mpr ht) P step a i).mp ha

lemma trim_split (hab : a ≠ b) (hg : G ∈ wired H a b) :
    trim a b G ∈ splitSet H a b :=
  ⟨⟨(trim_le G a b).trans hg.1,trim_wired hab hg.2⟩,trim_sep hab G⟩

/-- Every wired configuration maps to an allowed output by changing
only the bits in E. This gives an explicit cost for imposing extra conditions. -/
theorem coding {E : Set (Sym2 (Fin n))} {D : Set (SimpleGraph (Fin n))}
    (f : SimpleGraph (Fin n) → SimpleGraph (Fin n))
    (hf : ∀ G ∈ wired H a b, f G ∈ D)
    (hk : ∀ G ∈ wired H a b, ∀ i j, s(i,j) ∉ E → ((f G).Adj i j ↔ G.Adj i j)) :
    (wired H a b).ncard ≤ D.ncard * 2^E.ncard := by
  rw [← Set.ncard_powerset,← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn (fun G => (f G,G.edgeSet ∩ E))
    (fun G hg => ⟨hf G hg,Set.inter_subset_right⟩) ?_ (Set.toFinite _)
  intro A ha B hb he
  have h1 : f A = f B := congrArg Prod.fst he
  have h2 : A.edgeSet ∩ E = B.edgeSet ∩ E := congrArg Prod.snd he
  ext i j
  by_cases hj : s(i,j) ∈ E
  · have := Set.ext_iff.mp h2 s(i,j)
    simpa only [Set.mem_inter_iff,hj,and_true,mem_edgeSet] using this
  rw [← hk A ha i j hj,← hk B hb i j hj,h1]

lemma trim_eq_off (hg : G ≤ H) (a b i j : Fin n) (h : s(i,j) ∉ H.incidenceSet b) :
    (trim a b G).Adj i j ↔ G.Adj i j := by
  refine ⟨fun e => e.1,fun e => trim_keep _ ?_ ?_ e⟩
  · intro he;subst i;exact h ((mem_incidenceSet H b j).mpr (hg e))
  · intro he;subst j
    apply h
    rw [Sym2.eq_swap]
    exact (mem_incidenceSet H b i).mpr (hg e.symm)

#print axioms coding
#print axioms trim_split
end OMA.S_half_connected_spanning_subgraphs.Join.Switch
