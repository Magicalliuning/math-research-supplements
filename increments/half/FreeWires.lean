import CutEnvelope

/-! Granting all edges within each color class leaves only the
crossing edges as random bits. Any nontrivial wiring strictly increases
the reliability of a connected graph. -/
namespace OMA.S_half_connected_spanning_subgraphs.Cuts
open SimpleGraph Finset FairStates Join Bundle
open scoped Classical
variable {n : ℕ} {G F H : SimpleGraph (Fin n)} {x y : Fin n}

def wire (c : Fin n → ℕ) : SimpleGraph (Fin n) where
  Adj x y := x≠y ∧ c x=c y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def outer (G : SimpleGraph (Fin n)) (c : Fin n → ℕ) : SimpleGraph (Fin n) where
  Adj x y := G.Adj x y ∧ c x ≠ c y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def repaired (c : Fin n → ℕ) (F : SimpleGraph (Fin n)) : Prop := (F ⊔ wire c).Connected

def cleared (c : Fin n → ℕ) (F : SimpleGraph (Fin n)) : Prop :=
  ∀ x y, F.Adj x y → c x ≠ c y

lemma repaired_dep (c : Fin n → ℕ) : Depends (wire c).edgeSetᶜ (repaired c) := by
  intro F H he
  have h : F ⊔ wire c=H ⊔ wire c := by
    ext x y
    by_cases hw : (wire c).Adj x y
    · simp [hw]
    rw [sup_adj,sup_adj,he x y (fun t => hw ((mem_edgeSet _).mp t))]
  unfold repaired;rw [h]

lemma cleared_dep (c : Fin n → ℕ) : Depends (wire c).edgeSet (cleared c) := by
  intro F H he
  constructor
  · exact fun hf i j e hc => hf i j ((he i j ((mem_edgeSet _).mpr ⟨e.ne,hc⟩)).mpr e) hc
  exact fun hh i j e hc => hh i j ((he i j ((mem_edgeSet _).mpr ⟨e.ne,hc⟩)).mp e) hc

lemma cleared_iff (G F : SimpleGraph (Fin n)) (c : Fin n → ℕ) :
    F ≤ G ∧ cleared c F ↔ F ≤ outer G c :=
  ⟨fun h _ _ e => ⟨h.1 e,h.2 _ _ e⟩,fun h =>
    ⟨fun _ _ e => (h e).1,fun _ _ e => (h e).2⟩⟩

theorem outer_probability (G : SimpleGraph (Fin n)) (c : Fin n → ℕ) :
    pr G (repaired c) = (ways (outer G c) (repaired c):ℝ) / 2^(outer G c).edgeSet.ncard := by
  have hw : ways G (cleared c) = 2^(outer G c).edgeSet.ncard := by
    unfold ways
    rw [← all_count]
    exact congrArg Set.ncard (Set.ext fun F => cleared_iff G F c)
  have hb : ways G (fun F => repaired c F ∧ cleared c F) = ways (outer G c) (repaired c) := by
    unfold ways
    apply congrArg Set.ncard
    ext F
    simp only [Set.mem_ofPred_eq,← cleared_iff]
    tauto
  have he := independent (G:=G) (repaired_dep c) (cleared_dep c) disjoint_compl_left
  unfold pr at he ⊢
  rw [hw,hb,Nat.cast_pow,Nat.cast_ofNat] at he
  rw [eq_div_iff (by positivity)]
  apply (div_left_inj' (by positivity : (2:ℝ)^G.edgeSet.ncard ≠ 0)).mp
  rw [mul_div_assoc]
  exact he.symm

def puncture (G : SimpleGraph (Fin n)) (y : Fin n) : SimpleGraph (Fin n) where
  Adj i j := G.Adj i j ∧ i≠y ∧ j≠y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma stable_reach (F : SimpleGraph (Fin n)) (P : Fin n → Prop)
    (he : ∀ i j, F.Adj i j → (P i ↔ P j)) (h : F.Reachable x y) : P x ↔ P y := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons e _ ih => exact (he _ _ e).trans ih

theorem witness (hG : G.Connected) (c : Fin n → ℕ) (hne : x≠y) (hc : c x=c y) :
    ∃ F ≤ G, repaired c F ∧ ¬F.Connected := by
  let H := puncture G y
  let P := fun v => H.Reachable x v
  let F : SimpleGraph (Fin n) := {
    Adj := fun i j => G.Adj i j ∧ (P i ↔ P j)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hx : P x := Reachable.refl _
  have hy : ¬P y := fun h =>
    (stable_reach H (fun i => i≠y) (fun _ _ e => iff_of_true e.2.1 e.2.2) h).mp hne rfl
  have hl : H ≤ F := fun _ _ e => ⟨e.1,reach_iff x e⟩
  let W := F ⊔ wire c
  have hy' : W.Reachable x y := Adj.reachable (show W.Adj x y from .inr ⟨hne,hc⟩)
  have cross (i j : Fin n) (e : G.Adj i j) (hi : P i) (hj : ¬P j) : W.Reachable i j := by
    have ej : j=y := by
      by_contra h
      have hi' : i≠y := fun he => hy (he ▸ hi)
      exact hj (hi.trans (Adj.reachable (show H.Adj i j from ⟨e,hi',h⟩)))
    rw [ej]
    exact (hi.symm.mono (hl.trans le_sup_left)).trans hy'
  refine ⟨F,fun _ _ e => e.1,transfer_conn hG ?_,?_⟩
  · intro i j e
    by_cases hp : P i
    · by_cases hq : P j
      · exact Adj.reachable (show W.Adj i j from .inl ⟨e,iff_of_true hp hq⟩)
      exact cross i j e hp hq
    by_cases hq : P j
    · exact (cross j i e.symm hq hp).symm
    exact Adj.reachable (show W.Adj i j from .inl ⟨e,iff_of_false hp hq⟩)
  intro h
  exact hy ((stable_reach F P (fun _ _ e => e.2) (h x y)).mp hx)

theorem strict (hG : G.Connected) (c : Fin n → ℕ) (hne : x≠y) (hc : c x=c y) :
    rel G < pr G (repaired c) := by
  obtain ⟨F,hf,hr,hn⟩ := witness hG c hne hc
  have hw : ways G SimpleGraph.Connected < ways G (repaired c) := by
    unfold ways
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    refine ⟨fun A ha => ⟨ha.1,ha.2.mono le_sup_left⟩,fun h => hn ?_⟩
    exact (h (show F ∈ {A | A ≤ G ∧ repaired c A} from ⟨hf,hr⟩)).2
  exact div_lt_div_of_pos_right (by exact_mod_cast hw) (by positivity : (0:ℝ)<2^G.edgeSet.ncard)

#print axioms outer_probability
#print axioms witness
#print axioms strict
end OMA.S_half_connected_spanning_subgraphs.Cuts
