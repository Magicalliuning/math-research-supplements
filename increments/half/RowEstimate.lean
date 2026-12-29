import IndependentStars
import DenseRows

/-! Uniform error bounds for every permutation at once. The middle row
is independent, and the other two rows are cliques. -/
namespace OMA.S_half_connected_spanning_subgraphs.Matching
open SimpleGraph Join Bundle Equiv Equiv.Perm Finset FairStates
open scoped Classical
variable {k n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A : Labels k → Fin n} {B I : Fin k → Fin n}

structure CoreRows (H : SimpleGraph (Fin n)) (A : Labels k → Fin n) (B I : Fin k → Fin n)
    : Prop extends Rows H A B I where
  completeA : ∀ i j, i ≠ j → H.Adj (A i) (A j)
  completeB : ∀ i j, i ≠ j → H.Adj (B i) (B j)
  noI : ∀ i j, ¬H.Adj (I i) (I j)

noncomputable def loss (k : ℕ) : ℝ :=
  ((k:ℝ)+1)*(3/4:ℝ)^(k+1-2) + k*(3/4:ℝ)^(k-2) + (1/2:ℝ)^k

noncomputable def productTarget (d : Fin k → ℕ) : ℝ :=
  ∏ i, (1 - (1/2:ℝ)^(d i))

lemma close_I (h : Rows H A B I) (π : Order k) (i : Fin k) (v : Fin n) :
    (close H A B π).Adj (I i) v ↔ H.Adj (I i) v := by
  refine ⟨?_,fun e => Or.inl e⟩
  rintro (he|he)
  · exact he
  obtain ⟨j,_,he|he⟩ := at_link he
  · exact (h.ai _ _ he.1.symm).elim
  · exact (h.bi _ _ he.2.symm).elim

theorem degree_I (h : Rows H A B I) (π : Order k) (i : Fin k) :
    (close H A B π).degree (I i) = H.degree (I i) := by
  have he : (close H A B π).neighborFinset (I i) = H.neighborFinset (I i) := by
    ext v; simp only [mem_neighborFinset,close_I h π i v]
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree,he]

private lemma sew (h : CoreRows H A B I) (π : Order k) (o : Fin k)
    (hA : Together A 0 G) (hB : Together B o G)
    (hc : ∃ j : Fin k, G.Adj (A (π j.succ)) (B j))
    (hw : ∀ i, Live (close H A B π) (I i) G) : G.Connected := by
  obtain ⟨j,hj⟩ := hc
  have q (i) : G.Reachable (A 0) (B i) :=
    ((hA (π j.succ)).trans hj.reachable).trans ((hB j).symm.trans (hB i))
  rw [connected_iff_exists_forall_reachable]
  refine ⟨A 0,fun v => ?_⟩
  rcases h.cover v with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
  · exact hA _
  · exact q _
  obtain ⟨w,he,hg⟩ := hw i
  rcases h.cover w with ⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩
  · exact (hA u).trans hg.symm.reachable
  · exact (q u).trans hg.symm.reachable
  · exact (h.noI _ _ ((close_I h.toRows π i _).mp he)).elim

theorem row_estimate (hk : 0 < k) (h : CoreRows H A B I) (π : Order k) :
    let p := productTarget (fun i => H.degree (I i))
    p - loss k ≤ rel (close H A B π) ∧ rel (close H A B π) ≤ p := by
  let G := close H A B π
  let allLive := fun F => ∀ i, Live G (I i) F
  let o : Fin k := ⟨0,hk⟩
  let badA := fun F => ¬Together A 0 F
  let badB := fun F => ¬Together B o F
  let miss := fun F : SimpleGraph (Fin n) => ∀ i : Fin k, ¬F.Adj (A (π i.succ)) (B i)
  have prob : pr G allLive = productTarget (fun i => H.degree (I i)) := by
    have hi : ∀ i j, ¬ G.Adj (I i) (I j) :=
      fun i j e => h.noI i j ((close_I h.toRows π i _).mp e)
    unfold allLive productTarget
    rw [independent_row I h.injI hi]
    exact prod_congr rfl fun i _ => by unfold G; rw [degree_I h.toRows]
  have ha : pr G badA ≤ ((k:ℝ)+1)*(3/4:ℝ)^(k+1-2) := by
    have he : ∀ i j, i ≠ j → G.Adj (A i) (A j) := fun i j e => .inl (h.completeA _ _ e)
    simpa only [Nat.cast_add,Nat.cast_one] using clique_bad A h.injA he 0
  have hb : pr G badB ≤ k*(3/4:ℝ)^(k-2) := by
    have he : ∀ i j, i ≠ j → G.Adj (B i) (B j) := fun i j e => .inl (h.completeB _ _ e)
    exact clique_bad B h.injB he o
  have hm : pr G miss = (1/2:ℝ)^k := by
    have he (i) (_hi : i ∈ (univ : Finset (Fin k))) :
        G.Adj (headRow A π i) (B i) :=
      Or.inr (present (mem_univ _) (h.apart _ _))
    have key : (∀ i ∈ univ, ∀ j ∈ univ, s(headRow A π i,B i)=s(headRow A π j,B j) → i=j) := by
      intro i _ j _ heq
      exact (Sym2.eq_iff.mp heq).elim (fun hh => h.injB hh.2)
        (fun hh => (h.apart _ _ hh.1).elim)
    simpa only [card_univ,Fintype.card_fin,mem_univ,forall_const,headRow] using
      no_edge univ (headRow A π) B he key
  dsimp only
  rw [← prob]
  constructor
  · have hsub : pr G allLive ≤ pr G (fun F => F.Connected ∨ (badA F ∨ badB F) ∨ miss F) := by
      apply pr_mono
      intro F _ hl
      by_cases h1 : badA F
      · exact .inr (.inl (.inl h1))
      by_cases h2 : badB F
      · exact .inr (.inl (.inr h2))
      by_cases h3 : miss F
      · exact .inr (.inr h3)
      have hj : ∃ j : Fin k, F.Adj (A (π j.succ)) (B j) := by
        by_contra! hn;exact h3 hn
      exact .inl (sew h π o (not_not.mp h1) (not_not.mp h2) hj hl)
    change pr G allLive - loss k ≤ pr G SimpleGraph.Connected
    have hu := FairStates.union G SimpleGraph.Connected (fun F => (badA F ∨ badB F) ∨ miss F)
    have hv := FairStates.union G (fun F => badA F ∨ badB F) miss
    have hw := FairStates.union G badA badB
    unfold loss
    linarith only [hsub,hu,hv,hw,ha,hb,hm]
  · exact pr_mono (fun _ hle hc i => live_of_connected hle hc (h.ai 0 i).symm)

#print axioms degree_I
#print axioms row_estimate
end OMA.S_half_connected_spanning_subgraphs.Matching
