import Assignment
/-! The gain over a compressed graph is strictly subadditive under symmetric
difference whenever both gains are positive. The proof uses a common witness. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join.Switch
open SimpleGraph
open scoped Classical
variable {n : ℕ} {a b : Fin n} {G H : SimpleGraph (Fin n)}
variable {X Z : Set (Fin n)}

def xorSet (X Z : Set (Fin n)) : Set (Fin n) :=
  {i | (i ∈ X ∧ i ∉ Z) ∨ (i ∉ X ∧ i ∈ Z)}

lemma xor_clean (hx : Clean a b X) (hz : Clean a b Z) : Clean a b (xorSet X Z) := by
  unfold Clean xorSet at *
  simp only [Set.mem_ofPred_eq]
  tauto

lemma xor_subset (a b : Fin n) (H : SimpleGraph (Fin n)) (X Z : Set (Fin n)) :
    cuts a b H (xorSet X Z) ⊆ cuts a b H X ∪ cuts a b H Z := by
  rintro G ⟨hg,hn⟩
  by_cases hx : Consistent a b H G X
  · refine Or.inr ⟨hg,fun hz => hn ?_⟩
    intro i j hi hj hr
    simp only [xorSet,Set.mem_ofPred_eq,hx i j hi hj hr,hz i j hi hj hr]
  exact Or.inl ⟨hg,hx⟩

def isolate (H : SimpleGraph (Fin n)) (b : Fin n) : SimpleGraph (Fin n) where
  Adj i j := H.Adj i j ∧ i ≠ b ∧ j ≠ b
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma top_split (hab : a ≠ b) (hd : Compressed a b H) (ht : touches H a b) :
    isolate H b ∈ splitSet H a b := by
  let A := isolate H b
  let P := fun i => A.Reachable a i ∨ A.Reachable b i
  have ha : P a := Or.inl (Reachable.refl _)
  have hb : P b := Or.inr (Reachable.refl _)
  have mark (i) (he : H.Adj b i) : P i := by
    by_cases hi : i=a
    · exact hi.symm ▸ ha
    have e : A.Adj a i := ⟨hd i hi he.ne.symm he,hab,he.ne.symm⟩
    exact Or.inl e.reachable
  have step (i j) (he : (H ⊔ link a b).Adj i j) : P i ↔ P j := by
    rcases he with e|e
    · by_cases hi : i=b
      · subst i;exact iff_of_true hb (mark j e)
      by_cases hj : j=b
      · subst j;exact iff_of_true (mark i e.symm) hb
      have he' : A.Adj i j := ⟨e,hi,hj⟩
      exact or_congr (reach_iff a he') (reach_iff b he')
    · have h : (i=a ∧ j=b) ∨ (j=a ∧ i=b) := e.2
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact iff_of_true ha hb
      · exact iff_of_true hb ha
  refine ⟨⟨fun _ _ h => h.1, fun i =>
    (propagate ((with_link _ hab).mpr ht) P step a i).mp ha⟩,?_⟩
  apply clear_path hab
  · exact fun h => h.2.2 rfl
  exact fun _ _ _ h => (h.2.1 rfl).elim

lemma common_cut (hab : a ≠ b) (hd : Compressed a b H) (hx : (cuts a b H X).Nonempty) :
    isolate H b ∈ cuts a b H X := by
  obtain ⟨F,hf,hn⟩ := hx
  have ht : touches H a b := fun i => (hf.1.2 i).imp
    (fun h => h.mono hf.1.1) (fun h => h.mono hf.1.1)
  have hsub : inside a b F ≤ inside a b (isolate H b) :=
    fun _ _ h => ⟨⟨hf.1.1 h.1,h.2.1.2,h.2.2.2⟩,h.2⟩
  have hs (i) (hi : Single a b H F i) : Single a b H (isolate H b) i := by
    have hn : ¬F.Adj a b := fun h => hf.2 h.reachable
    have hb : i ≠ b := by
      intro he
      subst i
      exact hi.1.elim hn (fun e => e.ne rfl)
    refine ⟨Or.inl ⟨?_,hab,hb⟩,hi.2⟩
    rcases hi.1 with h|h
    · exact hf.1.1 h
    · have ha : i ≠ a := fun e => hn (e ▸ h.symm)
      exact hd i ha hb (hf.1.1 h)
  exact ⟨top_split hab hd ht,fun hc => hn
    (fun i j hi hj hr => hc i j (hs _ hi) (hs _ hj) (hr.mono hsub))⟩

theorem strict_xor (hab : a ≠ b) (hd : Compressed a b H)
    (hx : Clean a b X) (hz : Clean a b Z)
    (gx : connectingCount H < connectingCount (move a b X H))
    (gz : connectingCount H < connectingCount (move a b Z H)) :
    connectingCount (move a b (xorSet X Z) H) + connectingCount H <
      connectingCount (move a b X H) + connectingCount (move a b Z H) := by
  rw [assignment_count hab hd hx] at gx
  rw [assignment_count hab hd hz] at gz
  have ix := common_cut hab hd (X:=X) ((Set.ncard_pos (Set.toFinite _)).mp (by omega))
  have iz := common_cut hab hd (X:=Z) ((Set.ncard_pos (Set.toFinite _)).mp (by omega))
  have hp : 0 < (cuts a b H X ∩ cuts a b H Z).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,ix,iz⟩
  have he := Set.ncard_union_add_ncard_inter (cuts a b H X) (cuts a b H Z)
  have hsub := Set.ncard_le_ncard (xor_subset a b H X Z)
  rw [assignment_count hab hd (xor_clean hx hz), assignment_count hab hd hx,
      assignment_count hab hd hz]
  omega

#print axioms common_cut
#print axioms strict_xor
end OMA.S_half_connected_spanning_subgraphs.Join.Switch
