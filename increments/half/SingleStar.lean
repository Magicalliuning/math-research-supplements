import Spoke
import RootLabels
import NoSelfNesting
import FairStates

/-! Split a spanning state according to the set of chosen incident
edges at one labeled vertex, retaining the distinct old vertices. -/
namespace OMA.S_half_connected_spanning_subgraphs.Clone
open SimpleGraph Finset Join Phase NoSelfNesting
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {i : Fin n}

lemma spoke_empty (G : SimpleGraph (Fin n)) : spoke G ∅ = G.map (Join.Rails.up n) := by
  rw [spoke,push,map_empty,across_empty,sup_bot_eq]
  rfl

lemma star_insert (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (i : Fin n) :
    spoke G (insert i S)=spoke G S ⊔ link 0 i.succ := by
  ext x y
  rw [sup_adj]
  induction x using Fin.cases with
  | zero =>
    induction y using Fin.cases with
    | zero => simp
    | succ y =>
      rw [spoke_zero,spoke_zero]
      simp [link,Fin.succ_inj,or_comm,(Fin.succ_ne_zero y).symm]
  | succ x =>
    induction y using Fin.cases with
    | zero =>
      rw [adj_comm,adj_comm (spoke G S),adj_comm (link _ _),spoke_zero,spoke_zero]
      simp [link,Fin.succ_inj,or_comm,(Fin.succ_ne_zero x).symm]
    | succ y => rw [spoke_old,spoke_old];simp [link]

theorem star_sum (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (P : SimpleGraph (Fin (n+1)) → Prop) :
    ways (spoke G S) P =
      ∑ T∈S.powerset, ways G (fun H => P (spoke H T)) := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    simp only [spoke_empty,powerset_empty,sum_singleton]
    exact Join.Rails.transport G P
  | @insert i S hi ih =>
    have hn : ¬(spoke G S).Adj 0 i.succ := fun e => hi ((spoke_zero _ _ _).mp e)
    rw [star_insert,branch i.succ_ne_zero.symm hn,ih,ih,
      Finset.sum_powerset_insert hi,add_comm]
    congr 1
    apply sum_congr rfl
    intro T _
    simp only [star_insert]

theorem star_total (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    2^(spoke G S).edgeSet.ncard=2^S.card*2^G.edgeSet.ncard := by
  have h := star_sum G S (fun _ => True)
  simpa only [ways,and_true,all_count,sum_const,smul_eq_mul,card_powerset] using h

lemma lift_reach {j : Fin n} (S : Finset (Fin n)) (h : G.Reachable i j) :
    (spoke G S).Reachable i.succ j.succ := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact .refl _
  | @cons x y _ e _ ih =>
    exact ((spoke_old G S x y).mpr e).reachable.trans ih

theorem spoke_iff (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (spoke G S).Connected ↔ TouchesBoundary G S := by
  constructor
  · intro hc
    let P := fun v : Fin (n+1) => ∀ i : Fin n, i.succ=v → ∃ j∈S, G.Reachable i j
    have hz : P 0 := fun i e => (Fin.succ_ne_zero i e).elim
    have hstep (v w : Fin (n+1)) (e : (spoke G S).Adj v w) (hv : P v) : P w := by
      intro i hi
      subst w
      induction v using Fin.cases with
      | zero => exact ⟨i,(spoke_zero G S i).mp e,.refl _⟩
      | succ j =>
        obtain ⟨t,ht,h⟩ := hv j rfl
        exact ⟨t,ht,((spoke_old _ _ _ _).mp e).symm.reachable.trans h⟩
    intro i
    exact ((propagate hc P (fun _ _ e => ⟨hstep _ _ e,hstep _ _ e.symm⟩) 0 i.succ).mp hz) i rfl
  intro hs
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0,fun v => ?_⟩
  induction v using Fin.cases with
  | zero => exact .refl _
  | succ i =>
    obtain ⟨j,hj,h⟩ := hs i
    exact ((spoke_zero G S j).mpr hj).reachable.trans (lift_reach S h.symm)

theorem extend_connected (h : G.Connected) (hs : S.Nonempty) : (spoke G S).Connected := by
  obtain ⟨i,hi⟩ := hs
  exact (spoke_iff G S).mpr (fun j => ⟨i,hi,h j i⟩)

noncomputable def win (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  ways G (fun H => (spoke H S).Connected)

lemma single_count (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    connectingCount (spoke G S)=∑ T ∈ S.powerset, win G T :=
  star_sum G S SimpleGraph.Connected

lemma blank (a : Fin n) (G : SimpleGraph (Fin n)) : win G ∅=0 := by
  apply (Set.ncard_eq_zero (Set.toFinite _)).mpr
  refine Set.eq_empty_of_forall_notMem ?_
  rintro H ⟨_,h⟩
  obtain ⟨t,ht,_⟩ := (spoke_iff H ∅).mp h a
  exact notMem_empty _ ht

#print axioms star_sum
#print axioms star_total
#print axioms spoke_iff
#print axioms single_count
end OMA.S_half_connected_spanning_subgraphs.Clone
