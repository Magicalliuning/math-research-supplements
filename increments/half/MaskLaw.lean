import StarProbability

/-! Compare the complete joint law, including the events that some
specified new vertices are isolated and all others are not. -/
namespace OMA.S_half_connected_spanning_subgraphs.Masks
open SimpleGraph Finset Stars Join FairStates
open scoped Classical
variable {n k N : ℕ} {G : SimpleGraph (Fin n)} {U V : Fans n k}

noncomputable def mask (H F : SimpleGraph (Fin N)) (v : Fin k → Fin N) : Fin k → Bool :=
  fun i => decide (Live H (v i) F)

theorem joint (G : SimpleGraph (Fin n)) (U : Fans n k) (z : Fin k → Bool) :
    let H := Stars.attach G U
    pr H (fun F => mask H F (tip n k) = z) =
      ∏ i, if z i then 1-(1/2:ℝ)^(U i).card else (1/2:ℝ)^(U i).card := by
  let H := Stars.attach G U
  let v := tip n k
  let ev := fun i F => mask H F v i = z i
  have h (i : Fin k) : ev i = if z i then Live H (v i) else fun F => ¬Live H (v i) F := by
    funext F;cases he : z i <;> simp [ev,mask,he]
  have hd (i : Fin k) : Depends (H.incidenceSet (v i)) (ev i) := by
    rw [h]
    split
    · exact live_dep H _
    exact dep_not (live_dep H _)
  have hi (i j : Fin k) (hne : i ≠ j) :
      Disjoint (H.incidenceSet (v i)) (H.incidenceSet (v j)) := by
    apply disjoint_star (v.injective.ne hne)
    intro e
    obtain ⟨x,_,he⟩ := (adj_tip G U i (v j)).mp e
    exact apart x j he
  have hf : (fun F => mask H F v = z) = fun F => ∀ i ∈ univ, ev i F := by
    funext F;simp only [ev,mem_univ,forall_const,funext_iff]
  change pr H (fun F => mask H F v = z) = _
  rw [hf,all_prob H univ ev (fun i => H.incidenceSet (v i))
    (fun i _ => hd i) (fun i _ j _ => hi i j)]
  apply prod_congr rfl
  intro i _
  rw [h]
  split
  · rw [prob_live,degree_tip]
  rw [compl,prob_live,degree_tip]
  ring

abbrev State (H : SimpleGraph (Fin N)) := {F // F ≤ H}

noncomputable def readout (H : SimpleGraph (Fin N)) (v : Fin k → Fin N) (F : State H) :=
  mask H F.val v

lemma fiber (H : SimpleGraph (Fin N)) (v : Fin k → Fin N) (z : Fin k → Bool) :
    Nat.card {F : State H // readout H v F=z} =
      ways H (fun F => mask H F v = z) := by
  let f : {F : State H // readout H v F=z} → ↥{F | F ≤ H ∧ mask H F v=z} :=
    fun F => ⟨F.val.val,F.val.property,F.property⟩
  have hb : Function.Bijective f :=
    ⟨fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun w : ↥{F | F ≤ H ∧ mask H F v=z} => w.val) e)),
      fun y => ⟨⟨⟨y.val,y.property.1⟩,y.property.2⟩,rfl⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective f hb),Nat.card_coe_set_eq]
  rfl

theorem equal_edges (G : SimpleGraph (Fin n)) (h : ∀ i, (U i).card=(V i).card) :
    (Stars.attach G U).edgeSet.ncard=(Stars.attach G V).edgeSet.ncard := by
  apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
  dsimp only
  rw [total,total]
  simp only [h]

theorem transport (G : SimpleGraph (Fin n)) (h : ∀ i, (U i).card=(V i).card) :
    ∃ e : State (Stars.attach G U) ≃ State (Stars.attach G V),
      ∀ F, readout (Stars.attach G V) (tip n k) (e F) =
        readout (Stars.attach G U) (tip n k) F := by
  let A := Stars.attach G U
  let B := Stars.attach G V
  let v := tip n k
  have he (z : Fin k → Bool) :
      Nat.card {F : State A // readout A v F=z} =
      Nat.card {F : State B // readout B v F=z} := by
    rw [fiber,fiber]
    have hp := joint G U z
    simp only [h] at hp
    have hh := hp.trans (joint G V z).symm
    unfold pr at hh
    rw [equal_edges G h] at hh
    exact_mod_cast (div_left_inj' (by positivity : (2:ℝ)^(Stars.attach G V).edgeSet.ncard ≠ 0)).mp hh
  let e := fun z => Fintype.equivOfCardEq (α:={F : State A // readout A v F=z})
    (β:={F : State B // readout B v F=z}) (by simpa [Nat.card_eq_fintype_card] using he z)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

#print axioms joint
#print axioms equal_edges
#print axioms transport
end OMA.S_half_connected_spanning_subgraphs.Masks
