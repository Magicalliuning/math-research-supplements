import CarryTerms

/-! The integer condition for the three-part construction includes both
the contribution that selects the low digits and the entire correction. -/
namespace OMA.S_half_connected_spanning_subgraphs.Bags
open SimpleGraph Stars Tests Colors Multi Finset
open scoped Classical
variable {n b k r K : ℕ} {ι : Type}
variable {c : Fin n → Fin 3} {f : Fin 3 → Fin n}

noncomputable def totalEdges (K : ℕ) (c : Fin n → Fin 3) (f : Fin 3 → Fin n)
    (u : Bag n) : ℕ := (graph c).edgeSet.ncard + (testEdges K c f + edges u)

/-- Any exact predicate on the signed score, for example a single target
value or an interval. No loss when the predicate uses the high digits. -/
theorem panel (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2*K ≤ b) (T : Fans n r)
    (A : Finset (Fin n) → Prop) (g : ι → Finset (Fin n) → ℕ) (q : ι → ℕ)
    (k m : ℕ) (P : ℤ → Prop) :
    (∃ U : Fans n k, Fits A g q U ∧ (assembled K c f T U).edgeSet.ncard=m ∧
      P (connectingCount (assembled K c f T U))) ↔
    ∃ u : Bag n, count u=k ∧ Feasible A g q u ∧ totalEdges K c f (freq T+u)=m ∧
      P (value K c f (freq T+u)) := by
  constructor
  · rintro ⟨U,ha,he,hc⟩
    rw [assembled_size] at he
    rw [evaluate o h hf hb] at hc
    exact ⟨freq U,count_freq U,(feasible_iff A g q U).mpr ha,he,hc⟩
  rintro ⟨u,hu,ha,he,hc⟩
  obtain ⟨U,rfl⟩ := realize u hu
  refine ⟨U,(feasible_iff _ _ _ _).mp ha,?_,?_⟩
  · rw [assembled_size];exact he
  rwa [evaluate o h hf hb]

theorem panel_half (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2*K ≤ b) (T : Fans n r)
    (A : Finset (Fin n) → Prop) (g : ι → Finset (Fin n) → ℕ) (q : ι → ℕ)
    (k m : ℕ) :
    (∃ U : Fans n k, Fits A g q U ∧ (assembled K c f T U).edgeSet.ncard=m ∧
      IsHalfConnected (assembled K c f T U)) ↔
    ∃ u : Bag n, count u=k ∧ Feasible A g q u ∧ totalEdges K c f (freq T+u)=m ∧
      2 * (2 * (testProduct c f (Setoid.ker c):ℤ)^K * monomial (Setoid.ker c) (freq T+u) +
        2^K * residual K c f (freq T+u)) = (2:ℤ)^m := by
  apply Iff.trans _ (panel o h hf hb T A g q k m (fun z => 2*z=(2:ℤ)^m))
  exact exists_congr fun U => and_congr_right fun _ => and_congr_right fun he => by
    dsimp only [IsHalfConnected]
    rw [he]
    norm_cast

#check panel_half
#print axioms panel
#print axioms panel_half
end OMA.S_half_connected_spanning_subgraphs.Bags
