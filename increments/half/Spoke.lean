import AlternatingCut

/-! Delete the first vertex or sum its three labels. The graph operation
spoke adds a new vertex 0 with neighborhood the shifted set A. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}

def push (A : Finset (Fin n)) := A.map (Fin.succEmb n)
def spoke (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : SimpleGraph (Fin (n+1)) :=
  G.map (Fin.succEmb n) ⊔ across (push A) {0}

lemma push_zero (A : Finset (Fin n)) : 0∉push A := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_map.mp h
  exact Fin.succ_ne_zero i hi

lemma push_mem (A : Finset (Fin n)) (i : Fin n) : i.succ∈push A ↔ i∈A :=
  mem_map' (f:=Fin.succEmb n)

lemma spoke_zero (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (i : Fin n) :
    (spoke G A).Adj 0 i.succ ↔ i∈A := by
  have h : ¬(G.map (Fin.succEmb n)).Adj 0 i.succ := by
    intro e
    obtain ⟨a,_,_,he,_⟩ := (map_adj _ _ _ _).mp e
    exact Fin.succ_ne_zero a he
  rw [spoke,sup_adj,or_iff_right h]
  simp [across,push_zero,push_mem]

lemma spoke_old (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (i j : Fin n) :
    (spoke G A).Adj i.succ j.succ ↔ G.Adj i j := by
  rw [spoke,sup_adj]
  have h : ¬ (across (push A) {0}).Adj i.succ j.succ := by simp [across]
  rw [or_iff_left h]
  exact map_adj_apply (f:=Fin.succEmb n)

lemma spoke_separate (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    Disjoint (G.map (Fin.succEmb n)) (across (push A) {0}) := by
  rw [disjoint_iff_inf_le]
  intro i j h
  obtain ⟨x,y,_,rfl,rfl⟩ := (map_adj _ _ _ _).mp h.1
  have hh : ¬(across (push A) {0}).Adj x.succ y.succ := by simp [across]
  exact (hh h.2).elim

def extend (x : Fin 3) (c : Fin n → Fin 3) : Fin (n+1) → Fin 3 :=
  Fin.cons (α:=fun _ => Fin 3) x c

lemma extend_zero (x : Fin 3) (c : Fin n → Fin 3) : extend x c 0=x := rfl
lemma extend_succ (x : Fin 3) (c : Fin n → Fin 3) (i : Fin n) :
    extend x c i.succ=c i := by simp [extend]

lemma old_weight (G : SimpleGraph (Fin n)) (x : Fin 3) (c : Fin n → Fin 3) :
    weight (G.map (Fin.succEmb n)) (extend x c)=weight G c := by
  let f := Fin.succEmb n
  rw [supported]
  trans ∏ e ∈ G.edgeSet.toFinset.map f.sym2Map, bond (extend x c) e
  · apply Finset.prod_congr
    · ext e
      simp only [Set.mem_toFinset,edgeSet_map,Set.mem_image,mem_map,f]
    exact fun _ _ => rfl
  rw [prod_map,supported]
  refine prod_congr rfl ?_
  intro e _
  induction e using Sym2.inductionOn with
  | _ i j =>
    change bond (extend x c) s(i.succ,j.succ)=bond c s(i,j)
    rw [bond_pair,bond_pair,extend_succ,extend_succ]

lemma color_push (A : Finset (Fin n)) (x : Fin 3) (c : Fin n → Fin 3) :
    color (extend x c) (push A)=color c A := by
  unfold color push
  rw [sum_map]
  exact sum_congr rfl fun i _ => congrArg bit (extend_succ x c i)

theorem spoke_weight (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (x : Fin 3) (c : Fin n → Fin 3) :
    weight (spoke G A) (extend x c) = weight G c * sign (bit x) (color c A) := by
  rw [spoke,← toggle_disjoint (spoke_separate G A),weight_toggle,old_weight,weight_row,
    color_push,extend_zero,sign_swap]

lemma sum_extend (f : (Fin (n+1) → Fin 3) → ℤ) :
    ∑ c, f c = ∑ c : Fin n → Fin 3, ∑ x, f (extend x c) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (n:=n) (fun _ => Fin 3)) f,
    Fintype.sum_prod_type,sum_comm]
  rfl

theorem spoke_total (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    total (spoke G A) = ∑ c, weight G c * one (color c A) := by
  rw [total,sum_extend]
  apply sum_congr rfl
  intro c _
  simp only [spoke_weight,one,mul_sum]

#print axioms spoke_zero
#print axioms spoke_old
#print axioms spoke_weight
#print axioms spoke_total
end OMA.S_half_connected_spanning_subgraphs.Phase
