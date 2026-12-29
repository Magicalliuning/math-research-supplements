import OpenProtocol
import MaskLaw

/-! A recoverable transcript first lists the non-isolation bits and
then reveals the whole spanning state. Equality of all prefix relations
suffices to identify the charges in OpenAI's Protocol definitions. -/
namespace OMA.S_half_connected_spanning_subgraphs.Masks
open SimpleGraph Finset Stars Join FairStates
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open scoped Classical
variable {n k N : ℕ} {A B : SimpleGraph (Fin N)}

abbrev Report (N : ℕ) := Bool ⊕ SimpleGraph (Fin N)

noncomputable def message (H : SimpleGraph (Fin N)) (v : Fin k → Fin N)
    (F : State H) (j : Fin (k+1)) : Report N :=
  if h : j.val < k then .inl (readout H v F ⟨j.val,h⟩) else .inr F.val

noncomputable def uniform (H : SimpleGraph (Fin N)) (_F : State H) : ℝ :=
  1/(2:ℝ)^H.edgeSet.ncard

noncomputable def cost (H : SimpleGraph (Fin N)) (v : Fin k → Fin N) (j : Fin (k+1)) :=
  Protocol.charge (Y:=fun _ => Report N) (uniform H) (message H v) j

theorem uniform_mass (H : SimpleGraph (Fin N)) : ∑ F, uniform H F = 1 := by
  have ht : Fintype.card (State H) = 2^H.edgeSet.ncard := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_coe_set_eq {F | F ≤ H}).trans (all_count H)
  unfold uniform
  rw [sum_const,card_univ,ht,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_one_div_cancel (by positivity)

theorem recovery (v : Fin k → Fin N) : Function.Injective (message A v) := by
  intro F G h
  have he := congrFun h (Fin.last k)
  simp only [message,Fin.val_last,lt_self_iff_false,dif_neg,not_false_eq_true,Sum.inr.injEq] at he
  exact Subtype.ext he

lemma pattern (v : Fin k → Fin N) (e : State A ≃ State B)
    (he : ∀ F, readout B v (e F) = readout A v F)
    (x y : State A) (j : Fin (k+1)) :
    message B v (e x) j = message B v (e y) j ↔ message A v x j = message A v y j := by
  unfold message
  split
  · rw [he,he]
  simp only [Sum.inr.injEq,Subtype.val_inj,e.injective.eq_iff]

theorem cost_equal (v : Fin k → Fin N) (e : State A ≃ State B)
    (he : ∀ F, readout B v (e F) = readout A v F) (hm : A.edgeSet.ncard=B.edgeSet.ncard)
    (j : Fin (k+1)) : cost A v j = cost B v j := by
  have hp (F : State A) : uniform A F = uniform B (e F) := by unfold uniform;rw [hm]
  have pull (P : State A → Prop) (Q : State B → Prop) (h : ∀ F, P F ↔ Q (e F)) :
      Protocol.event (uniform A) P = Protocol.event (uniform B) Q := by
    unfold Protocol.event
    rw [← e.sum_comp (fun G => if Q G then uniform B G else 0)]
    apply sum_congr rfl
    intro F _
    exact if_congr (h F) (hp F) rfl
  unfold cost Protocol.charge
  rw [← e.sum_comp (fun y => uniform B y *
    Protocol.surprise (Y:=fun _ => Report N) (uniform B) (message B v) j y)]
  apply sum_congr rfl
  intro x _
  rw [hp x]
  apply congrArg (uniform B (e x) * ·)
  unfold Protocol.surprise
  exact congrArg₂ (· - ·)
    (congrArg Real.log (pull _ _ fun F => forall_congr' fun i =>
      forall_congr' fun _ => (pattern v e he F x i).symm))
    (congrArg Real.log (pull _ _ fun F => forall_congr' fun i =>
      forall_congr' fun _ => (pattern v e he F x i).symm))

theorem same_charge {U V : Fans n k} (G : SimpleGraph (Fin n))
    (h : ∀ i, (U i).card=(V i).card) :
    cost (Stars.attach G U) (tip n k) = cost (Stars.attach G V) (tip n k) := by
  obtain ⟨e,he⟩ := transport G h
  funext j
  exact cost_equal _ e he (equal_edges G h) j

#print axioms uniform_mass
#print axioms recovery
#print axioms cost_equal
#print axioms same_charge
end OMA.S_half_connected_spanning_subgraphs.Masks
