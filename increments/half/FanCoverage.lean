import FanLoad

namespace OMA.S_half_connected_spanning_subgraphs.Reserve
open SimpleGraph Finset Stars FairStates Tune
open scoped Classical
variable {n k t h : ℕ} {U : Fans n k}

lemma common_risk (G : SimpleGraph (Fin n)) (hn : n≤k+t+1)
    (hu : ∀ i, k < (U i).card) (hh : 9*h+t≤k) (a i : Fin k) :
    pr (Stars.attach G U) (fun F => ¬F.Reachable (tip n k a) (tip n k i))≤step (3*h) := by
  by_cases hai : a=i
  · subst i
    have hz : pr (Stars.attach G U)
        (fun F => ¬F.Reachable (tip n k a) (tip n k a))=0 := by simp
    rw [hz];exact (step_pos _).le
  have hed (j) (hj : j∈U a ∩ U i) :
      (Stars.attach G U).Adj (tip n k a) (old n k j) ∧
      (Stars.attach G U).Adj (tip n k i) (old n k j) :=
    ⟨(adj_tip _ _ _ _).mpr ⟨j,(mem_inter.mp hj).1,rfl⟩,
      (adj_tip _ _ _ _).mpr ⟨j,(mem_inter.mp hj).2,rfl⟩⟩
  have he := no_two_step _ (old n k) ((tip n k).injective.ne hai) (old n k).injective hed
  have hp : 3*(3*h)≤(U a ∩ U i).card := by have := common_size hn hu a i;omega
  refine le_trans ?_ ((pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤3/4)
    (by norm_num) hp).trans ?_)
  · rw [← he]
    exact pr_mono (fun _ _ hg _ _ e => hg (e.1.reachable.trans e.2.symm.reachable))
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num : (3/4:ℝ)^3≤1/2) _

def dry (U : Fans n k) (x : Fin n) (F : SimpleGraph (Fin (n+k))) :=
  ∀ i∈adjacentTips U x, ¬ F.Adj (old n k x) (tip n k i)

lemma dry_prob (G : SimpleGraph (Fin n)) (U : Fans n k) (x : Fin n) :
    pr (Stars.attach G U) (dry U x)=step (adjacentTips U x).card := by
  apply no_edge _ (fun _ => old n k x) (tip n k)
  · exact fun _ h => ((adj_tip _ _ _ _).mpr ⟨x,(mem_filter.mp h).2,rfl⟩).symm
  intro i _ j _ he
  rcases Sym2.eq_iff.mp he with h|h
  · exact (tip n k).injective h.2
  exact (apart_old x j h.1).elim
where
  apart_old (x : Fin n) (j : Fin k) : old n k x ≠ tip n k j := Stars.apart x j

def exceptional (U : Fans n k) (t : ℕ) := (thin U t).map (old n k)

lemma reachable_core (a : Fin k) {F : SimpleGraph (Fin (n+k))}
    (hr : Together (tip n k) a F) (hd : ∀ x∉thin U t, ¬dry U x F) :
    ¬apart (exceptional U t) F := by
  have hreach (v) (hv : v∉exceptional U t) : F.Reachable (tip n k a) v := by
    obtain ⟨x|i,rfl⟩ := (finSumFinEquiv (m:=n) (n:=k)).surjective v
    · have hx : x∉thin U t := fun h => hv (mem_map.mpr ⟨x,h,rfl⟩)
      have he := hd x hx
      unfold dry at he
      push Not at he
      obtain ⟨j,_,hj⟩ := he
      exact (hr j).trans hj.symm.reachable
    exact hr i
  rintro ⟨x,hx,y,hy,he⟩
  exact he ((hreach x hx).symm.trans (hreach y hy))

theorem risk (G : SimpleGraph (Fin n)) (hn : n≤k+t+1) (hu : ∀ i, k < (U i).card)
    (hh : 9*h+t≤k) (hm : (t+1)*(3*h)≤k) (a : Fin k) :
    pr (Stars.attach G U) (apart (exceptional U t)) ≤ (k+n:ℝ)*step (3*h) := by
  let J := Stars.attach G U
  let P := fun i (F : SimpleGraph (Fin (n+k))) => ¬F.Reachable (tip n k a) (tip n k i)
  let Q := fun x (F : SimpleGraph (Fin (n+k))) => x∉thin U t ∧ dry U x F
  have h1 : pr J (fun F => ∃ i ∈ univ, P i F) ≤ k*step (3*h) := by
    refine (union_bound J univ P).trans ?_
    have hh' := sum_le_sum (s:=univ) (fun i _ => common_risk G hn hu hh a i)
    simpa only [P,J,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hh'
  have h2' (x : Fin n) : pr J (Q x)≤step (3*h) := by
    by_cases hx : x∈thin U t
    · have hz : pr J (Q x)=0 := by simp [Q,hx]
      rw [hz];exact (step_pos _).le
    have he : k≤(t+1)*(adjacentTips U x).card :=
      le_of_not_gt fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hl : 3*h ≤ (adjacentTips U x).card :=
      Nat.le_of_mul_le_mul_left (hm.trans he) (by omega)
    refine le_trans (pr_mono (G:=J) (P:=Q x) (Q:=dry U x) (fun _ _ h => h.2)) ?_
    unfold J
    rw [dry_prob]
    exact step_mono hl
  have h2 : pr J (fun F => ∃ x ∈ univ, Q x F) ≤ n*step (3*h) := by
    refine (union_bound J univ Q).trans ?_
    have hh' := sum_le_sum (s:=univ) (fun x _ => h2' x)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hh'
  rw [add_mul]
  refine le_trans ?_ ((FairStates.union _ _ _).trans (add_le_add h1 h2))
  apply pr_mono
  intro F _ ha
  by_contra hno
  refine reachable_core a ?_ (U:=U) (t:=t) ?_ ha
  · exact fun i => Classical.byContradiction fun hi => hno (Or.inl ⟨i,mem_univ _,hi⟩)
  exact fun x hx he => hno (Or.inr ⟨x,mem_univ _,hx,he⟩)

#print axioms common_risk
#print axioms dry_prob
#print axioms risk
end OMA.S_half_connected_spanning_subgraphs.Reserve
