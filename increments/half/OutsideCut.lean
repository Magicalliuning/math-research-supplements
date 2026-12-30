import MixedWindows

/-! A cut estimate using the actual number of outside vertices, without
any condition on the other edges. The base may be an arbitrary graph. -/
namespace OMA.S_half_connected_spanning_subgraphs.Clone
open SimpleGraph Finset Tune FairStates
open scoped Classical
variable {n r t : ℕ} {a : Fin r ↪ Fin n} {w : Fin t ↪ Fin n}
variable {G : SimpleGraph (Fin n)} {S : Finset (Fin r)} {x : Fin n}

def avoids (a : Fin r ↪ Fin n) (x : Fin n) (S : Finset (Fin r)) (F : SimpleGraph (Fin n)) :=
  ∀ i∈S, ¬F.Adj x (a i)

def misses (a : Fin r ↪ Fin n) (x : Fin n) (S : Finset (Fin r)) (F : SimpleGraph (Fin n)) :=
  avoids a x S F ∨ avoids a x Sᶜ F

lemma avoids_pr (he : ∀ i,G.Adj x (a i)) (S : Finset (Fin r)) :
    pr G (avoids a x S)=step S.card := by
  apply no_edge S (fun _ => x) a (fun i _ => he i)
  intro i _ j _ h
  exact (Sym2.eq_iff.mp h).elim (fun e => a.injective e.2) (fun e => ((he j).ne e.1).elim)

lemma misses_pr (he : ∀ i,G.Adj x (a i)) (S : Finset (Fin r)) :
    pr G (misses a x S)=step S.card+step (Sᶜ).card-step r := by
  have h := union_exact G (avoids a x S) (avoids a x Sᶜ)
  have hu : (fun F => avoids a x S F ∧ avoids a x Sᶜ F)=avoids a x univ := by
    funext F
    apply propext
    refine ⟨fun h i _ => ?_,fun h => ⟨fun i _ => h i (mem_univ _),fun i _ => h i (mem_univ _)⟩⟩
    by_cases hi : i∈S
    · exact h.1 i hi
    exact h.2 i (mem_compl.mpr hi)
  rw [hu,avoids_pr he,avoids_pr he,avoids_pr he,card_univ,Fintype.card_fin] at h
  exact eq_sub_of_add_eq h

lemma misses_le (hr : 4≤r) (he : ∀ i,G.Adj x (a i))
    (hs : S.Nonempty) (ht : (Sᶜ).Nonempty) : pr G (misses a x S) ≤ 9/16 := by
  have h1 := step_mono (show 1 ≤ S.card from card_pos.mpr hs)
  have h2 := step_mono (show 1 ≤ (Sᶜ).card from card_pos.mpr ht)
  have h3 := step_mono hr
  have h4 : step S.card * step (Sᶜ).card=step r := by
    unfold step
    rw [← pow_add,card_compl,Fintype.card_fin,Nat.add_sub_of_le]
    simpa using card_le_univ S
  rw [show step 1=1/2 by norm_num [step]] at h1 h2
  rw [show step 4=1/16 by norm_num [step]] at h3
  rw [misses_pr he]
  linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),h4,h3]

lemma missed_dep (a : Fin r ↪ Fin n) (x : Fin n) (S : Finset (Fin r)) :
    Depends (zone a x) (misses a x S) := by
  intro F H he
  have hh (T : Finset (Fin r)) : avoids a x T F ↔ avoids a x T H :=
    forall_congr' fun i => forall_congr' fun _ => not_congr (he _ _ ⟨i,rfl⟩)
  exact or_congr (hh _) (hh _)

lemma all_missed (hr : 4≤r) (hw : ∀ i j, G.Adj (a i) (w j))
    (hs : S.Nonempty) (ht : (Sᶜ).Nonempty) :
    pr G (fun F => ∀ j, misses a (w j) S F) ≤ (9/16:ℝ)^t := by
  have hd (i j : Fin t) (hne : i≠j) : Disjoint (zone a (w i)) (zone a (w j)) := by
    apply Set.disjoint_left.mpr
    rintro e ⟨u,rfl⟩ ⟨v,he⟩
    exact (Sym2.eq_iff.mp he).elim (fun e => hne (w.injective e.1))
      (fun e => (hw v i).ne e.1.symm)
  have h := all_prob G univ (fun j => misses a (w j) S) (fun j => zone a (w j))
    (fun j _ => missed_dep a _ _) (fun i _ j _ hh => hd i j hh)
  simp only [mem_univ,forall_const] at h
  rw [h]
  have ht' := prod_le_prod (s:=univ) (fun j _ => nonneg G (misses a (w j) S))
    (fun j _ => misses_le hr (fun i => (hw i j).symm) hs ht)
  simpa only [prod_const,card_univ,Fintype.card_fin] using ht'

theorem core_estimate (hr : 4≤r) (hw : ∀ i j, G.Adj (a i) (w j)) (o : Fin r) :
    pr G (fun F => ¬Together a o F) ≤ (2:ℝ)^(r-1)*(9/16)^t := by
  let cuts := (univ.erase o).powerset.filter Finset.Nonempty
  let Q := fun S (F : SimpleGraph (Fin n)) => ∀ j, misses a (w j) S F
  have hp : pr G (fun F => ¬Together a o F) ≤ pr G (fun F => ∃ S∈cuts,Q S F) := by
    apply pr_mono
    intro F _ he
    let T := univ.filter fun i => ¬ F.Reachable (a o) (a i)
    have hm (i : Fin r) : i∈T ↔ ¬ F.Reachable (a o) (a i) := by simp [T]
    have ho : o∉T := by simp [hm]
    unfold Together at he
    push Not at he
    obtain ⟨i,hi⟩ := he
    refine ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (fun j hj => mem_erase.mpr
      ⟨fun h => ho (h ▸ hj),mem_univ _⟩),⟨i,(hm i).mpr hi⟩⟩,?_⟩
    intro j
    by_cases hj : F.Reachable (a o) (w j)
    · exact Or.inl fun u hu h => (hm u).mp hu (hj.trans h.reachable)
    exact Or.inr fun u hu h => mem_compl.mp hu ((hm u).mpr fun h' => hj
      (h'.trans h.symm.reachable))
  have hs (S) (hS : S∈cuts) : pr G (Q S) ≤ (9/16:ℝ)^t := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hS
    exact all_missed hr hw h2 ⟨o,mem_compl.mpr fun ho =>
      (mem_erase.mp (mem_powerset.mp h1 ho)).1 rfl⟩
  refine hp.trans ((union_bound G cuts Q).trans ((sum_le_sum hs).trans ?_))
  rw [sum_const,nsmul_eq_mul]
  have hcard : cuts.card ≤ 2^(r-1) := by
    have h := card_filter_le (univ.erase o).powerset Finset.Nonempty
    rwa [card_powerset,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

theorem mixed_cut {k : ℕ} {x y : Fin k → Fin n} (hr : 4≤r)
    (h : Rows G a x y) (hw : ∀ i j, G.Adj (a i) (w j)) :
    keep r^k-2^(r-1)*(9/16:ℝ)^t ≤ rel G := by
  let o : Fin r := ⟨0,by omega⟩
  rw [← all_served h,sub_le_iff_le_add]
  have hd := core_estimate hr hw o
  refine le_trans ?_ ((FairStates.union _ _ _).trans (add_le_add le_rfl hd))
  exact pr_mono (fun _ _ hp => or_iff_not_imp_right.mpr (fun hn =>
    restore h o hp (Classical.byContradiction hn)))

#print axioms misses_pr
#print axioms all_missed
#print axioms core_estimate
#print axioms mixed_cut
end OMA.S_half_connected_spanning_subgraphs.Clone
