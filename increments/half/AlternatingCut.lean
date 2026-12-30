import SpinScore

/-! The pivot on an adjacent pair toggles exactly those old edges
whose endpoints have distinct nonzero adjacency patterns to the pair. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset Join
open scoped Classical
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {A B : Finset (Fin n)} {i j : Fin n}

def toggle (G H : SimpleGraph (Fin n)) := (G \ H) ⊔ (H \ G)

lemma toggle_adj : (toggle G H).Adj i j ↔ (G.Adj i j ↔ ¬H.Adj i j) := by
  simp only [toggle,sup_adj,sdiff_adj]
  tauto

lemma toggle_disjoint (h : Disjoint G H) : toggle G H=G ⊔ H := by
  rw [toggle,h.sdiff_eq_left,h.symm.sdiff_eq_left]

theorem weight_toggle (G H : SimpleGraph (Fin n)) (c : Fin n → Fin 3) :
    weight (toggle G H) c=weight G c*weight H c := by
  unfold weight
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  have hb : bond c e * bond c e=1 := by unfold bond;split <;>decide
  simp only [toggle,edgeSet_sup,Set.mem_union,edgeSet_sdiff,Set.mem_sdiff]
  by_cases h : e∈G.edgeSet <;> by_cases k : e∈H.edgeSet <;> simp [h,k,hb]

def across (A B : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := (x∈A ∧ y∈B) ↔ ¬(y∈A ∧ x∈B)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun _ h => by tauto⟩

lemma across_comm (A B : Finset (Fin n)) : across A B=across B A := by
  ext x y
  simp only [across]
  tauto

lemma across_empty (B : Finset (Fin n)) : across ∅ B=⊥ := by
  ext; simp [across]

lemma across_insert (hi : i∉A) (B : Finset (Fin n)) :
    across (insert i A) B = toggle (across A B) (across {i} B) := by
  ext x y
  rw [toggle_adj]
  simp only [across,mem_insert,mem_singleton]
  by_cases hx : x=i <;> by_cases hy : y=i
  · subst x;subst y;tauto
  · subst x;tauto
  · subst y;tauto
  tauto

lemma across_pair (i j : Fin n) : across {i} {j} = link i j := by
  ext x y
  simp only [across,mem_singleton,link,fromRel_adj]
  grind

lemma weight_pair (i j : Fin n) (c : Fin n → Fin 3) :
    weight (link i j) c=sign (bit (c i)) (bit (c j)) := by
  by_cases h : i=j
  · subst j
    have ht : link i i=⊥ := by
      ext x y
      simp only [link,fromRel_adj,bot_adj];grind
    rw [ht,← bond_pair]
    simp [weight,bond]
  have he : (link i j).edgeSet={s(i,j)} := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeSet,Set.mem_singleton_iff,Sym2.eq_iff]
      simp only [link,fromRel_adj]
      grind
  have hf : (link i j).edgeSet.toFinset={s(i,j)} := by
    ext e;rw [Set.mem_toFinset,he,Set.mem_singleton_iff,mem_singleton]
  rw [supported,hf,prod_singleton,bond_pair]

theorem weight_row (A : Finset (Fin n)) (i : Fin n) (c : Fin n → Fin 3) :
    weight (across A {i}) c = sign (color c A) (bit (c i)) := by
  rw [← character]
  induction A using Finset.induction_on with
  | empty => rw [across_empty];simp [weight]
  | @insert j A hj ih =>
    rw [across_insert hj,weight_toggle,across_pair,weight_pair,ih,prod_insert hj,mul_comm]

theorem weight_across (A B : Finset (Fin n)) (c : Fin n → Fin 3) :
    weight (across A B) c = sign (color c A) (color c B) := by
  rw [← character]
  induction A using Finset.induction_on with
  | empty => rw [across_empty];simp [weight]
  | @insert j A hj ih =>
    rw [across_insert hj,weight_toggle,across_comm {j} B,weight_row,ih,prod_insert hj,
      sign_swap (color c B),mul_comm]

#print axioms weight_toggle
#print axioms across_insert
#print axioms weight_across
end OMA.S_half_connected_spanning_subgraphs.Phase
