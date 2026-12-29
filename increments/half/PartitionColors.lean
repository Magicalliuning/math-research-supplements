import Core
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! A finite Potts count at a variable integral number of colors.
Partition inversion for this question also appears in earlier notes
and in yuka30240's Left to Solve item 3296079. -/
namespace OMA.S_half_connected_spanning_subgraphs.Colors
open SimpleGraph Finset
open scoped Classical
variable {n q : ℕ} {G H : SimpleGraph (Fin n)}

abbrev Partition (n : ℕ) := Setoid (Fin n)

noncomputable instance partsFintype (n : ℕ) : Fintype (Partition n) :=
  Fintype.ofInjective (fun p : Partition n => fun i j => decide (p.r i j)) (by
    intro p q h
    apply Setoid.ext
    intro i j
    have := congrFun (congrFun h i) j
    simpa using this)

noncomputable def blocks (p : Partition n) : ℕ := Nat.card (Quotient p)

lemma pos_blocks (p : Partition n) (r : Fin n) : 0 < blocks p := by
  let : Nonempty (Quotient p) := ⟨Quotient.mk p r⟩
  exact Nat.card_pos

def samePart (G : SimpleGraph (Fin n)) (p : Partition n) : SimpleGraph (Fin n) where
  Adj i j := G.Adj i j ∧ p.r i j
  symm := ⟨fun _ _ h => ⟨h.1.symm,p.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

noncomputable def internal (G : SimpleGraph (Fin n)) (p : Partition n) :=
  (samePart G p).edgeSet.ncard

def Respects (F : SimpleGraph (Fin n)) (c : Fin n → Fin q) :=
  ∀ i j, F.Adj i j → c i = c j

lemma respect_reach {c : Fin n → Fin q} (h : Respects H c)
    {x y : Fin n} (r : H.Reachable x y) : c x = c y := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => rfl
  | cons e _ ih => exact (h _ _ e).trans ih

noncomputable def components (G : SimpleGraph (Fin n)) := Nat.card G.ConnectedComponent

theorem respects_count (q : ℕ) (G : SimpleGraph (Fin n)) :
    {c : Fin n → Fin q | Respects G c}.ncard = q ^ components G := by
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hh : q ^ components G = (Set.univ : Set (G.ConnectedComponent → Fin q)).ncard := by
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]
    unfold components
    rw [Nat.card_eq_fintype_card]
  rw [hh]
  symm
  refine Set.ncard_congr (fun c _ => c ∘ G.connectedComponentMk) ?_ ?_ ?_
  · intro c _ i j h
    exact congrArg c (ConnectedComponent.sound h.reachable)
  · intro c d _ _ he
    funext z
    exact ConnectedComponent.ind (fun v => congrFun he v) z
  · intro c h
    exact ⟨ConnectedComponent.lift c (fun _ _ w _ => respect_reach h ⟨w⟩),
      Set.mem_univ _,rfl⟩

theorem partition_count (p : Partition n) (q : ℕ) :
    {c : Fin n → Fin q | Setoid.ker c = p}.ncard = q.descFactorial (blocks p) := by
  let : Fintype (Quotient p) := Fintype.ofFinite _
  have he : q.descFactorial (blocks p) = (Set.univ : Set (Quotient p ↪ Fin q)).ncard := by
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin]
    unfold blocks
    rw [Nat.card_eq_fintype_card]
  rw [he]
  symm
  refine Set.ncard_congr (fun f _ => fun i => f (Quotient.mk p i)) ?_ ?_ ?_
  · intro f _
    apply Setoid.ext
    intro i j
    change f (Quotient.mk p i) = f (Quotient.mk p j) ↔ p.r i j
    rw [f.injective.eq_iff]
    exact ⟨Quotient.exact,Quotient.sound⟩
  · intro f g _ _ he
    apply Function.Embedding.ext
    intro z
    obtain ⟨i,rfl⟩ := Quotient.mk_surjective z
    exact congrFun he i
  · intro c hc
    have eq : Setoid.ker c = p := hc
    have eqv (i j) : p.r i j ↔ c i = c j := by rw [← eq]; rfl
    let f : Quotient p → Fin q := Quotient.lift c (fun i j => (eqv i j).mp)
    have hf : Function.Injective f := by
      intro x y h
      obtain ⟨i,rfl⟩ := Quotient.mk_surjective x
      obtain ⟨j,rfl⟩ := Quotient.mk_surjective y
      exact Quotient.sound ((eqv i j).mpr h)
    exact ⟨⟨f,hf⟩,Set.mem_univ _,rfl⟩

lemma subset_iff (c : Fin n → Fin q) (F G : SimpleGraph (Fin n)) :
    F ≤ G ∧ Respects F c ↔ F ≤ samePart G (Setoid.ker c) :=
  ⟨fun h _ _ e => ⟨h.1 e,h.2 _ _ e⟩,fun h =>
    ⟨fun _ _ e => (h e).1,fun _ _ e => (h e).2⟩⟩

theorem potts (q : ℕ) (G : SimpleGraph (Fin n)) :
    (∑ F ∈ (Set.toFinset {F | F ≤ G}), q^components F) =
    ∑ p : Partition n, q.descFactorial (blocks p) * 2^internal G p := by
  calc
    _ = ∑ F : SimpleGraph (Fin n), ∑ c : Fin n → Fin q,
        if F ≤ G ∧ Respects F c then (1:ℕ) else 0 := by
      rw [Set.toFinset_ofPred,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro F _
      by_cases he : F ≤ G
      · simp only [he,if_true,true_and,Finset.sum_boole,Nat.cast_id]
        rw [← respects_count,Set.ncard_eq_toFinset_card',Set.toFinset_ofPred]
      · simp [he]
    _ = ∑ c : Fin n → Fin q, 2^internal G (Setoid.ker c) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      unfold internal
      rw [← all_count, Set.ncard_eq_toFinset_card',Set.toFinset_ofPred]
      simp only [subset_iff,Finset.sum_boole,Nat.cast_id]
    _ = _ := by
      rw [← Finset.sum_fiberwise univ (fun c : Fin n → Fin q => Setoid.ker c)]
      apply sum_congr rfl
      intro p _
      have isConst (c : Fin n → Fin q) (h : c ∈ univ.filter (fun c => Setoid.ker c = p)) :
          2^internal G (Setoid.ker c) = (2:ℕ)^internal G p := by rw [(mem_filter.mp h).2]
      rw [sum_congr rfl isConst,Finset.sum_const,smul_eq_mul,← partition_count p q,
        Set.ncard_eq_toFinset_card',Set.toFinset_ofPred]

#print axioms respects_count
#print axioms partition_count
#print axioms potts
end OMA.S_half_connected_spanning_subgraphs.Colors
