import JoinWindow

/-! If every new vertex is live, a cut of the old vertices fails only
when every new vertex meets precisely one side. This gives a more useful
estimate in the small-order range. -/
namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
open SimpleGraph Finset Stars FairStates Tune
open scoped Classical
variable {r k : ℕ} {G : SimpleGraph (Fin r)} {S : Finset (Fin r)}

def avoids (i : Fin k) (S : Finset (Fin r)) (F : SimpleGraph (Fin (r+k))) :=
  ∀ j∈S, ¬F.Adj (tip r k i) (old r k j)

def stays (i : Fin k) (S : Finset (Fin r)) (F : SimpleGraph (Fin (r+k))) :=
  (avoids i S F ∧ ¬avoids i Sᶜ F) ∨ (¬avoids i S F ∧ avoids i Sᶜ F)

def stripe (i : Fin k) (S : Finset (Fin r)) :=
  {e : Sym2 (Fin (r+k)) | ∃ j∈S, e=s(tip r k i,old r k j)}

lemma adjacent (G : SimpleGraph (Fin r)) (i : Fin k) (j : Fin r) :
    (full G k).Adj (tip r k i) (old r k j) :=
  (adj_tip _ _ _ _).mpr ⟨j,mem_univ _,rfl⟩

lemma avoids_dep (i : Fin k) (S : Finset (Fin r)) :
    Depends (stripe i S) (avoids i S) := by
  intro F H he
  exact forall_congr' fun j => forall_congr' fun hj => not_congr (he _ _ ⟨j,hj,rfl⟩)

lemma stays_dep (G : SimpleGraph (Fin r)) (i : Fin k) (S : Finset (Fin r)) :
    Depends ((full G k).incidenceSet (tip r k i)) (stays i S) := by
  intro F H he
  have hh (T : Finset (Fin r)) : avoids i T F ↔ avoids i T H := by
    apply avoids_dep
    rintro x y ⟨j,_,h⟩
    exact he x y (h.symm ▸ (mem_incidenceSet _ _ _).mpr (adjacent G i j))
  unfold stays
  rw [hh,hh]

lemma no_stripe (G : SimpleGraph (Fin r)) (i : Fin k) (S : Finset (Fin r)) :
    pr (full G k) (avoids i S) = step S.card := by
  apply no_edge S (fun _ => tip r k i) (old r k) (fun j _ => adjacent G i j)
  intro x _ y _ he
  rcases Sym2.eq_iff.mp he with h|h
  · exact (old r k).injective h.2
  exact (apart _ _ h.2).elim

noncomputable def cutRate (S : Finset (Fin r)) :=
  step S.card*(1-step (Sᶜ).card)+(1-step S.card)*step (Sᶜ).card

lemma one_stays (G : SimpleGraph (Fin r)) (i : Fin k) (S : Finset (Fin r)) :
    pr (full G k) (stays i S) ≤ cutRate S := by
  have hd : Disjoint (stripe i S) (stripe i Sᶜ) := by
    apply Set.disjoint_left.mpr
    rintro e ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
    rcases Sym2.eq_iff.mp he with h|h
    · exact mem_compl.mp hb ((old r k).injective h.2 ▸ ha)
    exact apart _ _ h.2
  unfold stays
  refine (FairStates.union _ _ _).trans ?_
  rw [independent (avoids_dep i S) (dep_not (avoids_dep i Sᶜ)) hd,
    independent (dep_not (avoids_dep i S)) (avoids_dep i Sᶜ) hd,
    FairStates.compl,FairStates.compl,no_stripe,no_stripe]
  exact le_rfl

def blocked (k : ℕ) (S : Finset (Fin r)) (F : SimpleGraph (Fin (r+k))) :=
  ∀ i : Fin k, stays i S F

lemma cut_nonnegative (S : Finset (Fin r)) : 0≤cutRate S :=
  add_nonneg (mul_nonneg (step_pos _).le (keep_ge _)) (mul_nonneg (keep_ge _) (step_pos _).le)

lemma block_rate (G : SimpleGraph (Fin r)) (k : ℕ) (S : Finset (Fin r)) :
    pr (full G k) (blocked k S) ≤ (cutRate S)^k := by
  have hh (i j : Fin k) (hne : i≠j) : Disjoint ((full G k).incidenceSet (tip r k i))
      ((full G k).incidenceSet (tip r k j)) := by
    apply disjoint_star ((tip r k).injective.ne hne)
    intro e
    obtain ⟨a,_,he⟩ := (adj_tip _ _ _ _).mp e
    exact apart _ _ he
  have h := all_prob (full G k) univ (fun i => stays i S)
    (fun i => (full G k).incidenceSet (tip r k i))
    (fun i _ => stays_dep G i S) (fun i _ j _ h => hh i j h)
  simp only [mem_univ,forall_const] at h
  unfold blocked
  rw [h]
  have hp := prod_le_prod (s:=univ) (fun i _ => nonneg (full G k) (stays i S))
    (fun i _ => one_stays G i S)
  simpa only [prod_const,card_univ,Fintype.card_fin] using hp

lemma singleton_rate (hs : S.card=1) : cutRate S=1/2 := by
  unfold cutRate
  rw [hs,show step 1=1/2 by norm_num [step]]
  ring

lemma middle_rate (hs : 2≤S.card) (ht : 2≤(Sᶜ).card) : cutRate S ≤ 3/8 := by
  have h1 := step_mono hs
  have h2 := step_mono ht
  rw [show step 2=1/4 by norm_num [step]] at h1 h2
  unfold cutRate
  linarith only [h1,h2,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

#print axioms block_rate
#print axioms singleton_rate
#print axioms middle_rate
end OMA.S_half_connected_spanning_subgraphs.PowerTable
