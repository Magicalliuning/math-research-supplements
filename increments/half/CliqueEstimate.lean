import FairStates
import Mathlib.Tactic.GCongr
/-! Elementary bounds for the two clique cores. Paths using distinct
intermediate vertices use disjoint groups of fair bits. -/
namespace OMA.S_half_connected_spanning_subgraphs.FairStates
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}

lemma no_edge {ι : Type} (s : Finset ι) (u v : ι → Fin n)
    (he : ∀ i ∈ s, G.Adj (u i) (v i))
    (hi : ∀ i ∈ s, ∀ j ∈ s, s(u i,v i)=s(u j,v j) → i=j) :
    pr G (fun F => ∀ i ∈ s, ¬ F.Adj (u i) (v i)) = (1/2:ℝ)^s.card := by
  have hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint ({s(u i,v i)} : Set _) {s(u j,v j)} := by
    intro i h j g hn
    apply Set.disjoint_left.mpr
    rintro z hz hz'
    exact hn (hi i h j g ((show z=s(u i,v i) from hz).symm.trans hz'))
  rw [all_prob G s (fun i F => ¬F.Adj (u i) (v i)) _ (fun i _ => dep_not (dep_bit _ _)) hd]
  rw [← Finset.prod_const]
  exact Finset.prod_congr rfl (fun i he' => no_bit (he _ he'))

lemma no_two_step {ι : Type} (s : Finset ι) (u : ι → Fin n)
    (hne : x ≠ y) (hu : Function.Injective u)
    (he : ∀ i ∈ s, G.Adj x (u i) ∧ G.Adj y (u i)) :
    pr G (fun F => ∀ i ∈ s, ¬ (F.Adj x (u i) ∧ F.Adj y (u i))) =
      (3/4:ℝ)^s.card := by
  let S := fun i => ({s(x,u i)} : Set _) ∪ {s(y,u i)}
  let P := fun i (F : SimpleGraph (Fin n)) => ¬(F.Adj x (u i) ∧ F.Adj y (u i))
  have hd : ∀ i ∈ s, Depends (S i) (P i) :=
    fun i _ => dep_not (dep_and (dep_bit x (u i)) (dep_bit y (u i)))
  have hd' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j) := by
    intro i hi j hj hn
    have heq (a b : Fin n) (h : a ≠ u j) (h' : s(a,u i) = s(b,u j)) : False := by
      exact (Sym2.eq_iff.mp h').elim (fun e => hn (hu e.2)) (fun e => h e.1)
    apply Set.disjoint_left.mpr
    intro e he1 he2
    simp only [S,Set.mem_union,Set.mem_singleton_iff] at he1 he2
    rcases he1 with rfl|rfl <;> rcases he2 with e|e
    · exact heq _ _ (he j hj).1.ne e
    · exact heq _ _ (he j hj).1.ne e
    · exact heq _ _ (he j hj).2.ne e
    · exact heq _ _ (he j hj).2.ne e
  rw [all_prob G s P S hd hd',← prod_const]
  apply prod_congr rfl
  intro i hi
  have hn : Disjoint ({s(x,u i)} : Set _) {s(y,u i)} := by
    apply Set.disjoint_left.mpr
    intro e hx hy
    have hh := Sym2.eq_iff.mp ((show e=s(x,u i) from hx).symm.trans
      (show e=s(y,u i) from hy))
    exact hh.elim (fun h => hne h.1) (fun h => (he i hi).1.ne h.1)
  unfold P
  rw [compl G (fun F => F.Adj x (u i) ∧ F.Adj y (u i)),
    independent (dep_bit _ _) (dep_bit _ _) hn,bit (he i hi).1,bit (he i hi).2]
  norm_num

lemma clique_pair {m : ℕ} (u : Fin m → Fin n) (hu : Function.Injective u)
    (he : ∀ i j, i ≠ j → G.Adj (u i) (u j)) (i j : Fin m) :
    pr G (fun F => ¬F.Reachable (u i) (u j)) ≤ (3/4:ℝ)^(m-2) := by
  by_cases h : i=j
  · subst i
    have hh : pr G (fun F => ¬F.Reachable (u j) (u j)) = 0 := by
      simp
    rw [hh];positivity
  let s := ((univ : Finset (Fin m)).erase i).erase j
  have hm : s.card = m-2 := by
    have hi : j ∈ (univ : Finset (Fin m)).erase i := by simp [Ne.symm h]
    unfold s
    rw [card_erase_of_mem hi,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];omega
  have hj (v) (hv : v ∈ s) : G.Adj (u i) (u v) ∧ G.Adj (u j) (u v) :=
    ⟨he i v (mem_erase.mp (mem_erase.mp hv).2).1.symm, he j v (mem_erase.mp hv).1.symm⟩
  rw [← hm,← no_two_step s u (hu.ne h) hu hj]
  exact pr_mono (fun _ _ hn _ _ h => hn (h.1.reachable.trans h.2.symm.reachable))

def Together {m : ℕ} (u : Fin m → Fin n) (o : Fin m) (F : SimpleGraph (Fin n)) :=
  ∀ i, F.Reachable (u o) (u i)

theorem clique_bad {m : ℕ} (u : Fin m → Fin n) (hu : Function.Injective u)
    (he : ∀ i j, i ≠ j → G.Adj (u i) (u j)) (o : Fin m) :
    pr G (fun F => ¬ Together u o F) ≤ (m:ℝ) * (3/4:ℝ)^(m-2) := by
  have h := union_bound G univ (fun i F => ¬ F.Reachable (u o) (u i))
  have heq : (fun F => ¬ Together u o F) =
      fun F : SimpleGraph (Fin n) => ∃ i ∈ univ, ¬F.Reachable (u o) (u i) := by
    funext F; simp [Together]
  rw [heq]
  refine h.trans ?_
  have hm := Finset.sum_le_sum (s:=univ)
    (fun i _ => clique_pair u hu he o i)
  simpa only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hm

#print axioms no_edge
#print axioms no_two_step
#print axioms clique_bad
end OMA.S_half_connected_spanning_subgraphs.FairStates
