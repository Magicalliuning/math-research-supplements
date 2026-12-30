import PivotRecursion

/-! Every nonempty edge set admits the ordered-edge presentation. The
permutations used below implement the pivot without exchanging endpoints. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

def remove (G : SimpleGraph (Fin (n+1))) := G.comap (Fin.succEmb n)
noncomputable def first (G : SimpleGraph (Fin (n+1))) :=
  univ.filter fun i : Fin n => G.Adj 0 i.succ

lemma put_back (G : SimpleGraph (Fin (n+1))) : spoke (remove G) (first G) = G := by
  ext i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp
    | succ j => rw [spoke_zero,first,mem_filter];simp
  | succ i =>
    induction j using Fin.cases with
    | zero => rw [adj_comm,G.adj_comm,spoke_zero,first,mem_filter];simp
    | succ j => rw [spoke_old];rfl

lemma present_pair (G : SimpleGraph (Fin (n+2))) (h : G.Adj 0 (Fin.succ 0)) :
    ∃ (K : SimpleGraph (Fin n)) (A B : Finset (Fin n)), G=pair K A B := by
  let A := univ.filter fun i : Fin n => G.Adj 0 i.succ.succ
  have he : first G=insert 0 (push A) := by
    ext i
    induction i using Fin.cases with
    | zero => simp [first]; exact h
    | succ i => simp only [first,mem_insert,mem_filter,push_mem,A,mem_univ,true_and,
        Fin.succ_ne_zero,false_or]
  refine ⟨remove (remove G),A,first (remove G),?_⟩
  rw [pair,put_back,← he,put_back]

lemma perm_pair {a b : Fin (n+2)} (hab : a≠b) :
    ∃ e : Equiv.Perm (Fin (n+2)), e 0=a ∧ e (Fin.succ 0)=b := by
  let f := Equiv.swap (0 : Fin (n+2)) a
  let v := f.symm b
  have hv : v≠0 := by
    intro he
    have h := congrArg f he
    simp [v,f] at h
    exact hab h.symm
  refine ⟨(Equiv.swap (Fin.succ 0) v).trans f,?_,?_⟩
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm hv.symm]
    exact Equiv.swap_apply_left _ _
  rw [Equiv.trans_apply,Equiv.swap_apply_left]
  exact f.apply_symm_apply _

theorem presentation (G : SimpleGraph (Fin (n+2))) (h : G≠⊥) :
    ∃ (e : Equiv.Perm (Fin (n+2))) (K : SimpleGraph (Fin n)) (A B : Finset (Fin n)),
      G.comap e=pair K A B := by
  have hex : ∃ x y, G.Adj x y := by
    by_contra! hn
    apply h
    ext i j
    exact iff_of_false (hn i j) (fun e => e.elim)
  obtain ⟨x,y,he⟩ := hex
  obtain ⟨e,ha,hb⟩ := perm_pair he.ne
  have hp : (G.comap e).Adj 0 (Fin.succ 0) := by
    rw [comap_adj,ha,hb];exact he
  exact ⟨e,present_pair _ hp⟩

lemma total_eq_map (G : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n))
    (c : Fin n → Fin 3) :
    weight (G.comap e) (c ∘ e) = weight G c := by
  let f := e.toEmbedding
  have he : G.edgeSet.toFinset=(G.comap e).edgeSet.toFinset.map f.sym2Map := by
    ext b
    induction b using Sym2.inductionOn with
    | _ i j =>
      rw [Set.mem_toFinset,mem_edgeSet,mem_map]
      constructor
      · intro h
        refine ⟨s(e.symm i,e.symm j),?_,?_⟩
        · rw [Set.mem_toFinset,mem_edgeSet,comap_adj];simpa using h
        change s(e (e.symm i),e (e.symm j))=s(i,j)
        simp
      rintro ⟨a,ha,he⟩
      induction a using Sym2.inductionOn with
      | _ x y =>
        change s(e x,e y)=s(i,j) at he
        rw [Set.mem_toFinset,mem_edgeSet,comap_adj] at ha
        rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ha
        exact ha.symm
  rw [supported,supported,he,prod_map]
  refine prod_congr ?_ ?_
  · ext;simp
  intro a _
  induction a using Sym2.inductionOn with
  | _ i j => rfl

theorem total_perm (G : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n)) :
    total (G.comap e)=total G := by
  let f : Equiv.Perm (Fin n → Fin 3) := {
    toFun := fun c => c ∘ e
    invFun := fun c => c ∘ e.symm
    left_inv := fun c => by funext i;simp
    right_inv := fun c => by funext i;simp }
  unfold total
  rw [← Equiv.sum_comp f]
  exact sum_congr rfl fun c _ => total_eq_map G e c

#print axioms presentation
#print axioms total_perm
end OMA.S_half_connected_spanning_subgraphs.Phase
