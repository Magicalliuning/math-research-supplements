import Assembly
/-! Exact cancellation of pairs of terminal edges modulo three. -/
open SimpleGraph
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.Join
variable {n : ℕ} {a b x : Fin n} {H : SimpleGraph (Fin n)}

noncomputable def ways (H : SimpleGraph (Fin n)) (P : SimpleGraph (Fin n) → Prop) : ℕ :=
  {G | G ≤ H ∧ P G}.ncard

-- The argument also works for a predicate with previously forced edges.
theorem branch (h : a ≠ b) (hn : ¬H.Adj a b) (P : SimpleGraph (Fin n) → Prop) :
    ways (H ⊔ link a b) P = ways H (fun G => P (G ⊔ link a b)) + ways H P := by
  let C := {G : SimpleGraph (Fin n) | G ≤ H ∧ P G}
  let D := {G : SimpleGraph (Fin n) | G ≤ H ⊔ link a b ∧ P G}
  have hsub : C ⊆ D := fun _ hg => ⟨hg.1.trans le_sup_left,hg.2⟩
  have he : ways H (fun G => P (G ⊔ link a b)) = (D \ C).ncard := by
    refine Set.ncard_congr (fun A _ => A ⊔ link a b) ?_ ?_ ?_
    · rintro G ⟨hG,ht⟩
      refine ⟨⟨sup_le_sup hG le_rfl,ht⟩, ?_⟩
      intro hh
      exact hn (hh.1 (Or.inr (link_edge h)))
    · intro A B hA hB he
      have ht := congrArg (fun G => G ⊓ H) he
      rwa [inf_sup_right, inf_sup_right, (avoid hn).eq_bot, sup_bot_eq, sup_bot_eq,
        inf_eq_left.mpr hA.1, inf_eq_left.mpr hB.1] at ht
    · rintro G ⟨⟨hG,hc⟩,hno⟩
      have hab : G.Adj a b := by
        by_contra he
        exact hno ⟨forget hG he,hc⟩
      have hl : link a b ≤ G := by
        intro i j e
        have hm : (i = a ∧ j = b) ∨ (j = a ∧ i = b) := e.2
        rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hab
        · exact hab.symm
      have he : (G ⊓ H) ⊔ link a b = G := by
        calc
          _ = (G ⊓ H) ⊔ (G ⊓ link a b) := by rw [inf_eq_right.mpr hl]
          _ = G := by rw [← inf_sup_left,inf_eq_left.mpr hG]
      refine ⟨G ⊓ H,⟨inf_le_right,?_⟩,he⟩
      change P ((G ⊓ H) ⊔ link a b)
      rwa [he]
  rw [he]
  exact (Set.ncard_sdiff_add_ncard_of_subset hsub).symm

private lemma linked_touches (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (G : SimpleGraph (Fin n)) :
    (touches (G ⊔ link a x ⊔ link b x) a b ↔ touches (G ⊔ link a x) a b) ∧
    (touches (G ⊔ link b x) a b ↔ touches (G ⊔ link a x) a b) := by
  have collapse (p q : Fin n) (hp : p ≠ x) (_hq : q ≠ x) (hpq : p ≠ q) :
      touches (G ⊔ link p x ⊔ link q x) p q → touches (G ⊔ link p x) p q := by
    intro hall
    let L := G ⊔ link p x
    let R i := L.Reachable p i ∨ L.Reachable q i
    have rp : R p := Or.inl (Reachable.refl _)
    have rq : R q := Or.inr (Reachable.refl _)
    have rx : R x := Or.inl ((link_edge hp).reachable.mono le_sup_right)
    have aux (u v : Fin n) (hu : R u) (hv : R v) {i j : Fin n} (e : (link u v).Adj i j) :
        R i ↔ R j := by
      have he : (i=u ∧ j=v) ∨ (j=u ∧ i=v) := e.2
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact iff_of_true hu hv
      · exact iff_of_true hv hu
    have hconn := (with_link _ hpq).mpr hall
    refine fun i => (propagate hconn R ?_ p i).mp rp
    intro i j he
    rcases he with (he|he)|he
    · exact or_congr (reach_iff p he) (reach_iff q he)
    · exact aux q x rq rx he
    · exact aux p q rp rq he
  have mono {A D : SimpleGraph (Fin n)} (h : A ≤ D) :
      touches A a b → touches D a b :=
    fun ha i => (ha i).imp (fun e => e.mono h) (fun e => e.mono h)
  have ca := collapse a b hax hbx hab
  refine ⟨⟨ca,mono le_sup_left⟩, ca ∘ mono (sup_le_sup_right le_sup_left _), ?_⟩
  intro ht
  have h' := mono (show G ⊔ link a x ≤ G ⊔ link b x ⊔ link a x by
    exact sup_le_sup_right le_sup_left _) ht
  exact fun i => (collapse b a hbx hax hab.symm (fun j => (h' j).symm) i).symm

theorem pair_count (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (ha : ¬ H.Adj a x) (hb : ¬ H.Adj b x) :
    (wired (H ⊔ link a x ⊔ link b x) a b).ncard =
      3 * ways H (fun G => touches (G ⊔ link a x) a b) + (wired H a b).ncard := by
  have hn : ¬ (H ⊔ link a x).Adj b x := by
    simp only [link, sup_adj, fromRel_adj]
    tauto
  have he : (fun G => touches (G ⊔ link a x ⊔ link b x) a b) =
      (fun G => touches (G ⊔ link a x) a b) :=
    funext fun G => propext (linked_touches hab hax hbx G).1
  have he' : (fun G => touches (G ⊔ link b x) a b) =
      (fun G => touches (G ⊔ link a x) a b) :=
    funext fun G => propext (linked_touches hab hax hbx G).2
  let P := fun G => touches G a b
  change ways _ P = 3 * _ + ways H P
  rw [branch hbx hn,branch hax ha,branch hax ha]
  unfold P
  rw [he,he']
  omega

#print axioms pair_count
end OMA.S_half_connected_spanning_subgraphs.Join

namespace OMA.S_half_connected_spanning_subgraphs.Join
variable {n : ℕ} {a b : Fin n} {H : SimpleGraph (Fin n)}

private theorem remove_both {x : Fin n} (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (ha : H.Adj a x) (hb : H.Adj b x) :
    ∃ A : SimpleGraph (Fin n), A ≤ H ∧ ¬A.Adj a x ∧ ¬A.Adj b x ∧
      H = A ⊔ link a x ⊔ link b x := by
  let E := link a x ⊔ link b x
  have hE : E ≤ H := by
    intro i j hij
    rcases hij with h|h
    · have he : (i=a ∧ j=x) ∨ (j=a ∧ i=x) := h.2
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ha
      · exact ha.symm
    · have he : (i=b ∧ j=x) ∨ (j=b ∧ i=x) := h.2
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hb
      · exact hb.symm
  refine ⟨H ⊓ Eᶜ, inf_le_left, fun e => e.2.2 (Or.inl (link_edge hax)),
    fun e => e.2.2 (Or.inr (link_edge hbx)), ?_⟩
  rw [sup_assoc]
  change H = H ⊓ Eᶜ ⊔ E
  rw [sup_inf_right,sup_eq_left.mpr hE]
  simp

/-- Every edge leaving P goes to a terminal, and every terminal contact
from P occurs twice (once to each terminal). P need not be connected. -/
theorem paired_cut (hab : a ≠ b) (P : Fin n → Prop) (ha : ¬ P a) (hb : ¬ P b)
    (hp : ∃ i, P i)
    (hc : ∀ i j, P i → ¬P j → H.Adj i j → j = a ∨ j = b)
    (hs : ∀ i, P i → (H.Adj a i ↔ H.Adj b i)) :
    3 ∣ (wired H a b).ncard := by
  suffices aux : ∀ S : Finset (Fin n), ∀ A : SimpleGraph (Fin n), A ≤ H →
      (∀ i, P i → (A.Adj a i ↔ A.Adj b i)) →
      (∀ i, P i → A.Adj a i → i ∈ S) → 3 ∣ (wired A a b).ncard by
    exact aux Finset.univ H le_rfl hs (fun i _ _ => Finset.mem_univ i)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro A hA hsym hsub
    by_cases hex : ∃ x, P x ∧ A.Adj a x
    · obtain ⟨x,hx,hax⟩ := hex
      have hbx := (hsym x hx).mp hax
      have ax : a ≠ x := hax.ne
      have bx : b ≠ x := hbx.ne
      obtain ⟨D,hd,da,db,he⟩ := remove_both hab ax bx hax hbx
      have same (r i : Fin n) (hri : r ≠ x) (hi : i ≠ x) : D.Adj r i ↔ A.Adj r i := by
        rw [he]
        simp only [sup_adj,link,fromRel_adj]
        tauto
      have hs' (i) (pi : P i) : D.Adj a i ↔ D.Adj b i := by
        by_cases hi : i=x
        · subst i; exact iff_of_false da db
        rw [same a i ax hi, same b i bx hi, hsym i pi]
      have hrec := ih (S.erase x) (Finset.erase_ssubset (hsub x hx hax)) D
        (hd.trans hA) hs' (fun i pi e => Finset.mem_erase.mpr
          ⟨fun heq => da (heq ▸ e), hsub i pi (hd e)⟩)
      rw [he,pair_count hab ax bx da db]
      exact dvd_add (dvd_mul_right _ _) hrec
    · have hz : wired A a b = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro G ⟨hG,ht⟩
        have no_cross (i j : Fin n) (pi : P i) (pj : ¬ P j) (e : G.Adj i j) : False := by
          rcases hc i j pi pj (hA (hG e)) with rfl|rfl
          · exact hex ⟨i,pi,(hG e).symm⟩
          · exact hex ⟨i,pi,(hsym i pi).mpr (hG e).symm⟩
        have keep (i j : Fin n) (e : (G ⊔ link a b).Adj i j) : P i ↔ P j := by
          rcases e with e|e
          · exact ⟨fun pi => Classical.byContradiction fun pj => no_cross i j pi pj e,
              fun pj => Classical.byContradiction fun pi => no_cross j i pj pi e.symm⟩
          · have hh : (i=a ∧ j=b) ∨ (j=a ∧ i=b) := e.2
            rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
            · exact iff_of_false ha hb
            · exact iff_of_false hb ha
        obtain ⟨i,pi⟩ := hp
        exact ha ((propagate ((with_link G hab).mpr ht) P keep i a).mp pi)
      rw [hz,Set.ncard_empty]
      exact dvd_zero _

#print axioms paired_cut
end OMA.S_half_connected_spanning_subgraphs.Join
