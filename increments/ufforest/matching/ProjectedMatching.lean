import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
Weighted extensions on a labelled quotient.
Liuning Peng (@Magicalliuning), developed with OpenAI Codex (GPT-6).
Adapted from the BadoMatchingGraph and H2MatchingBridge drafts by
Liuning Peng with Antigravity, and the earlier UFResponse and UFJoining.
-/
namespace ForestStability
open SimpleGraph

section
variable {W : Type} [Fintype W] [DecidableEq W]
/-- Weighted count of acyclic extensions of a forced edge set `Q`. -/
noncomputable def wZ (w : Sym2 W → ℝ) (Q : Set (Sym2 W)) : ℝ :=
  ∑ F : Finset (Sym2 W),
    @ite ℝ ((∀ g ∈ F, ¬ g.IsDiag ∧ g ∉ Q) ∧ (fromEdgeSet (Q ∪ (F : Set (Sym2 W)))).IsAcyclic)
      (Classical.propDecidable _) (∏ g ∈ F, w g) 0

end

variable {V : Type}
theorem insert_valid (T : Set (Sym2 V)) (a b : V)
    (hne : a ≠ b) (hna : s(a,b) ∉ T) :
    (fromEdgeSet (insert s(a,b) T)).IsAcyclic ↔
      (fromEdgeSet T).IsAcyclic ∧ ¬ (fromEdgeSet T).Reachable a b := by
  rw [show insert s(a,b) T = T ∪ {s(a,b)} by ext i; simp [or_comm], fromEdgeSet_union]
  change (fromEdgeSet T ⊔ edge a b).IsAcyclic ↔ _
  rw [isAcyclic_sup_fromEdgeSet_iff]
  simp [hne,fromEdgeSet_adj,hna]

theorem via_new_edge (H : SimpleGraph V) (a b c d : V) (hab : a ≠ b) :
    (H ⊔ edge a b).Reachable c d ↔ H.Reachable c d ∨
      H.Reachable c a ∧ H.Reachable b d ∨ H.Reachable c b ∧ H.Reachable a d := by
  constructor
  · intro hr
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact Or.inl .rfl
    | @tail i j _ hij ih =>
        rw [sup_adj] at hij
        rcases hij with h | h
        · rcases ih with v | ⟨v,w⟩ | ⟨v,w⟩
          · exact Or.inl (v.trans h.reachable)
          · exact Or.inr (Or.inl ⟨v,w.trans h.reachable⟩)
          · exact Or.inr (Or.inr ⟨v,w.trans h.reachable⟩)
        · rcases ((edge_adj _ _ _ _).mp h).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · rcases ih with v | ⟨v,_⟩ | ⟨v,_⟩
            · exact Or.inr (Or.inl ⟨v,.rfl⟩)
            · exact Or.inr (Or.inl ⟨v,.rfl⟩)
            · exact Or.inl v
          · rcases ih with v | ⟨v,_⟩ | ⟨v,_⟩
            · exact Or.inr (Or.inr ⟨v,.rfl⟩)
            · exact Or.inl v
            · exact Or.inr (Or.inr ⟨v,.rfl⟩)
  · have he : (H ⊔ edge a b).Reachable a b :=
      Adj.reachable ((sup_adj _ _ _ _).mpr (Or.inr (by simp [edge_adj,hab])))
    rintro (v | ⟨v,w⟩ | ⟨v,w⟩)
    · exact v.mono le_sup_left
    · exact (v.mono le_sup_left).trans (he.trans (w.mono le_sup_left))
    · exact (v.mono le_sup_left).trans (he.symm.trans (w.mono le_sup_left))

lemma reachAdd (T : Set (Sym2 V)) (u v x y : V) (hne : u ≠ v) :
    (fromEdgeSet (insert s(u,v) T)).Reachable x y ↔
      (fromEdgeSet T).Reachable x y ∨
      (fromEdgeSet T).Reachable x u ∧ (fromEdgeSet T).Reachable v y ∨
      (fromEdgeSet T).Reachable x v ∧ (fromEdgeSet T).Reachable u y := by
  rw [show insert s(u,v) T = T ∪ {s(u,v)} by ext; simp [or_comm],fromEdgeSet_union]
  exact via_new_edge _ u v x y hne


lemma isAcyclic_insert_edge_iff {S : Set (Sym2 V)} {u v : V}
    (huv : u ≠ v) (hnot : s(u, v) ∉ S) :
    (fromEdgeSet (insert s(u, v) S)).IsAcyclic ↔
      (fromEdgeSet S).IsAcyclic ∧ ¬ (fromEdgeSet S).Reachable u v :=
  insert_valid S u v huv hnot

private lemma dropZero {x y z : ℝ} (h : z = 0) (e : x = y) : x = y + z := by rw [h, add_zero,e]

/-- Single-edge deletion/contraction for `wZ`: updating `w` at `g₀ ∉ Q` (`¬ g₀.IsDiag`) splits
    linearly into forests avoiding `g₀` and forests using `g₀`. -/
lemma wZ_update_single {W : Type} [Fintype W] [DecidableEq W]
    (w : Sym2 W → ℝ) (Q : Set (Sym2 W)) (g₀ : Sym2 W)
    (hg₀_nl : ¬ g₀.IsDiag) (hg₀_notQ : g₀ ∉ Q) (r : ℝ) :
    wZ (Function.update w g₀ r) Q =
      wZ (Function.update w g₀ 0) Q + r * wZ (Function.update w g₀ 0) (insert g₀ Q) := by
  classical
  let w0 := Function.update w g₀ 0
  let wr := Function.update w g₀ r
  have hwr_eq : ∀ g, g ≠ g₀ → wr g = w0 g := fun g hg => by simp [wr, w0, hg]
  unfold wZ
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun F : Finset (Sym2 W) => g₀ ∉ F)]
  congr 1
  · -- Forests with `g₀ ∉ F` match `wZ w0 Q` (terms with `g₀ ∈ F` vanish since `w0 g₀ = 0`).
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun F : Finset (Sym2 W) => g₀ ∉ F)]
    refine dropZero ?_ ?_
    · refine Finset.sum_eq_zero fun T hT => ?_
      have hm : g₀ ∈ T := by simpa using (Finset.mem_filter.mp hT).2
      split_ifs
      · exact Finset.prod_eq_zero hm (Function.update_self _ _ _)
      · rfl
    refine Finset.sum_congr rfl fun F hF => ?_
    have hnot : g₀ ∉ F := (Finset.mem_filter.mp hF).2
    split_ifs
    · exact Finset.prod_congr rfl fun g hg => hwr_eq g (fun heq => hnot (heq ▸ hg))
    · rfl
  · -- Forests with `g₀ ∈ F` biject via `F ↦ F.erase g₀` to `r * wZ w0 (insert g₀ Q)`.
    rw [Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Sym2 W) => g₀ ∉ S)]
    refine dropZero ?_ ?_
    · refine Finset.sum_eq_zero fun T hT => ?_
      have hm : g₀ ∈ T := by simpa using (Finset.mem_filter.mp hT).2
      split_ifs with h
      · exact ((h.1 _ hm).2 (Set.mem_insert _ _)).elim
      · exact mul_zero _
    refine Finset.sum_bij (fun F _ => F.erase g₀)
      (fun F _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase g₀ F⟩)
      (fun F₁ h1 F₂ h2 heq => by
        have hm1 : g₀ ∈ F₁ := by simpa using (Finset.mem_filter.mp h1).2
        have hm2 : g₀ ∈ F₂ := by simpa using (Finset.mem_filter.mp h2).2
        rw [← Finset.insert_erase hm1, ← Finset.insert_erase hm2, heq])
      (fun S hS => by
        have hnot : g₀ ∉ S := (Finset.mem_filter.mp hS).2
        exact ⟨insert g₀ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
          Finset.erase_insert hnot⟩)
      (fun F hF => ?_)
    have hmem : g₀ ∈ F := by simpa using (Finset.mem_filter.mp hF).2
    have hnot : g₀ ∉ F.erase g₀ := Finset.notMem_erase g₀ F
    have hF_eq : insert g₀ (F.erase g₀) = F := Finset.insert_erase hmem
    have hcond1 : (∀ g ∈ F, ¬ g.IsDiag ∧ g ∉ Q) ↔ (∀ g ∈ F.erase g₀, ¬ g.IsDiag ∧ g ∉ insert g₀ Q) := by
      constructor
      · intro h g hg
        obtain ⟨hne, hmg⟩ := Finset.mem_erase.mp hg
        exact ⟨(h g hmg).1, fun hm => by rcases hm with rfl | hQ; exact hne rfl; exact (h g hmg).2 hQ⟩
      · intro h g hg
        by_cases he : g = g₀
        · subst he; exact ⟨hg₀_nl, hg₀_notQ⟩
        · have h' := h g (Finset.mem_erase.mpr ⟨he, hg⟩)
          exact ⟨h'.1, fun hQ => h'.2 (Set.mem_insert_of_mem g₀ hQ)⟩
    have hset_eq : Q ∪ (F : Set (Sym2 W)) = insert g₀ Q ∪ ((F.erase g₀ : Finset (Sym2 W)) : Set (Sym2 W)) := by
      ext x; simp only [Set.mem_union, Set.mem_insert_iff,Finset.mem_coe,Finset.mem_erase]; by_cases he : x = g₀ <;> simp [he,hmem]
    rw [hcond1, hset_eq]
    split_ifs
    · conv_lhs => rw [← hF_eq, Finset.prod_insert hnot, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun g hg => hwr_eq g (Finset.mem_erase.mp hg).1
    · rw [mul_zero]

/-- Updating `w` at an edge `g₀ ∈ Q` leaves `wZ w Q` unchanged (no contributing forest contains `g₀`). -/
lemma wZ_update_mem_eq {W : Type} [Fintype W] [DecidableEq W]
    (w : Sym2 W → ℝ) (Q : Set (Sym2 W)) (g₀ : Sym2 W) (hg₀ : g₀ ∈ Q) (r : ℝ) :
    wZ (Function.update w g₀ r) Q = wZ w Q := by
  unfold wZ
  refine Finset.sum_congr rfl fun F _ => ?_
  by_cases hmem : g₀ ∈ F
  · have hbad : ¬ (∀ g ∈ F, ¬ g.IsDiag ∧ g ∉ Q) := fun h => (h g₀ hmem).2 hg₀
    rw [if_neg (fun hc => hbad hc.1), if_neg (fun hc => hbad hc.1)]
  · split_ifs
    · exact Finset.prod_congr rfl fun g hg => Function.update_of_ne (show g ≠ g₀ from fun he => hmem (he ▸ hg)) r w
    · rfl

/-- Parallel-edge cancellation: zeroing the weights on the two marked edges `e'` and `f'`
    leaves the negative-correlation excess `wZ {e'} * wZ {f'} - wZ ∅ * wZ {e', f'}` unchanged! -/
lemma wZ_cancel_parallel {W : Type} [Fintype W] [DecidableEq W]
    (w : Sym2 W → ℝ) (e' f' : Sym2 W) (he' : ¬ e'.IsDiag) (hf' : ¬ f'.IsDiag) (hne : e' ≠ f') :
    let w₀ := Function.update (Function.update w e' 0) f' 0
    wZ w {e'} * wZ w {f'} - wZ w ∅ * wZ w {e', f'} =
      wZ w₀ {e'} * wZ w₀ {f'} - wZ w₀ ∅ * wZ w₀ {e', f'} := by
  intro w₀
  let w₁ := Function.update w₀ f' (w f')
  have hw_eq : w = Function.update w₁ e' (w e') := by
    funext g; by_cases h1 : g = e'
    · subst h1; simp [w₁, w₀]
    · by_cases h2 : g = f'
      · subst h2; simp [w₁, w₀, hne.symm]
      · simp [w₁, w₀, h1, h2]
  have hw1_e0 : Function.update w₁ e' 0 = w₁ := by
    funext g; by_cases h1 : g = e'
    · subst h1; simp [w₁, w₀, hne]
    · simp [h1]
  have hw0_f0 : Function.update w₀ f' 0 = w₀ := by
    funext g; by_cases h2 : g = f'
    · subst h2; simp [w₀]
    · simp [h2]
  have h1_e : wZ w {e'} = wZ w₀ {e'} + w f' * wZ w₀ {e', f'} := by
    conv_lhs => rw [hw_eq]
    rw [wZ_update_mem_eq w₁ {e'} e' (Set.mem_singleton _) (w e')]
    have hpair : insert f' ({e'} : Set (Sym2 W)) = {e', f'} := Set.pair_comm _ _
    have h := wZ_update_single w₀ {e'} f' hf' (by simp [hne.symm]) (w f')
    rwa [hw0_f0, hpair] at h
  have h1_ef : wZ w {e', f'} = wZ w₀ {e', f'} := by
    conv_lhs => rw [hw_eq]
    rw [wZ_update_mem_eq w₁ {e', f'} e' (Set.mem_insert _ _) (w e')]
    exact wZ_update_mem_eq w₀ {e', f'} f' (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (w f')
  have h1_f : wZ w {f'} = wZ w₀ {f'} + w e' * wZ w₀ {e', f'} := by
    conv_lhs => rw [hw_eq]
    have h := wZ_update_single w₁ {f'} e' he' (by simp [hne]) (w e')
    rw [hw1_e0] at h
    have hf1 : wZ w₁ {f'} = wZ w₀ {f'} := wZ_update_mem_eq w₀ {f'} f' (Set.mem_singleton _) (w f')
    have hef1 : wZ w₁ (insert e' {f'}) = wZ w₀ {e', f'} :=
      wZ_update_mem_eq w₀ {e', f'} f' (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (w f')
    rw [h, hf1, hef1]
  have h1_0 : wZ w ∅ =
      wZ w₀ ∅ + w f' * wZ w₀ {f'} + w e' * (wZ w₀ {e'} + w f' * wZ w₀ {e', f'}) := by
    conv_lhs => rw [hw_eq]
    have ha := wZ_update_single w₁ ∅ e' he' (Set.notMem_empty _) (w e')
    rw [hw1_e0, show insert e' (∅ : Set (Sym2 W)) = {e'} by ext; simp] at ha
    have hb := wZ_update_single w₀ ∅ f' hf' (Set.notMem_empty _) (w f')
    rw [hw0_f0, show insert f' (∅ : Set (Sym2 W)) = {f'} by ext; simp] at hb
    have hc : wZ w₁ {e'} = wZ w₀ {e'} + w f' * wZ w₀ {e', f'} := by
      have hpair : insert f' ({e'} : Set (Sym2 W)) = {e', f'} := Set.pair_comm _ _
      have h := wZ_update_single w₀ {e'} f' hf' (by simp [hne.symm]) (w f')
      rwa [hw0_f0, hpair] at h
    rw [ha, hb, hc]
  rw [h1_e, h1_f, h1_0, h1_ef]; ring

end ForestStability


/-! Contract the components of a fixed forest without losing edge labels.
Liuning Peng with OpenAI Codex (GPT-6). -/
namespace ForestStability
open SimpleGraph
open scoped Classical

variable {V W : Type}
abbrev project (π : V → W) : Sym2 V → Sym2 W := Sym2.map π
def contracts (P : Set (Sym2 V)) (π : V → W) : Prop :=
  ∀ x y, π x = π y ↔ (fromEdgeSet P).Reachable x y

variable {P : Set (Sym2 V)} {π : V → W} [Fintype V]

omit [Fintype V] in
lemma ne_of_good {x y : V} (h : ¬(project π s(x,y)).IsDiag) :
    π x ≠ π y := fun eq => h (by simp [project,eq])

omit [Fintype V] in
lemma outsidePin (hπ : contracts P π) {x y : V} (h : π x ≠ π y) : s(x,y) ∉ P := by
  intro k
  have ne : x ≠ y := fun e => h (congrArg _ e)
  exact h ((hπ _ _).mpr (Adj.reachable ((fromEdgeSet_adj P).mpr ⟨k,ne⟩)))

omit [Fintype V] in
lemma push_insert (π : V → W) (g : Sym2 V) (A : Set (Sym2 V)) :
    project π '' insert g A = insert (project π g) (project π '' A) := by
  ext z
  simp only [Set.mem_image,Set.mem_insert_iff]
  constructor
  · rintro ⟨v,rfl|m,t⟩
    · exact Or.inl t.symm
    · exact Or.inr ⟨v,m,t⟩
  · rintro (rfl|⟨v,m,t⟩)
    · exact ⟨g,Or.inl rfl,rfl⟩
    exact ⟨v,Or.inr m,t⟩

theorem reach_quotient (hπ : contracts P π) (A : Set (Sym2 V)) (clean : ∀ g ∈ A, ¬(project π g).IsDiag)
    (u v : V) : (fromEdgeSet (P ∪ A)).Reachable u v ↔
      (fromEdgeSet (project π '' A)).Reachable (π u) (π v) := by
  have fin := Set.toFinite A
  induction A,fin using Set.Finite.induction_on generalizing u v with
  | empty =>
    rw [Set.image_empty,Set.union_empty]
    constructor
    · intro h
      rw [show π u = π v from (hπ _ _).mpr h]
    · intro h
      apply (hπ _ _).mp
      have eq {i j : W} (q : (fromEdgeSet (∅ : Set (Sym2 W))).Reachable i j) : i = j := by
        rw [reachable_iff_reflTransGen] at q
        induction q with
        | refl => rfl
        | tail _ t _ => exact ((fromEdgeSet_adj _).mp t).1.elim
      exact eq h
  | @insert g A _ _ ih =>
    induction g using Sym2.ind with | _ x y =>
    have ne := ne_of_good (clean _ (Set.mem_insert _ _))
    have neq : x ≠ y := fun e => ne (congrArg _ e)
    have small : ∀ g ∈ A, ¬(project π g).IsDiag :=
      fun k m => clean k (Set.mem_insert_of_mem _ m)
    rw [push_insert,show P ∪ insert s(x,y) A = insert s(x,y) (P ∪ A) by ext; simp]
    change _ ↔ (fromEdgeSet (insert s(π x,π y) (project π '' A))).Reachable _ _
    rw [reachAdd _ _ _ _ _ neq,reachAdd _ _ _ _ _ ne]
    have step (i j : V) : (fromEdgeSet (P ∪ A)).Reachable i j ↔
        (fromEdgeSet (project π '' A)).Reachable (π i) (π j) := by
      exact ih small i j
    rw [step,step,step,step,step]

theorem proj_isAcyclic_iff (hπ : contracts P π) (hP : (fromEdgeSet P).IsAcyclic) (A : Set (Sym2 V))
    (clean : ∀ g ∈ A, ¬(project π g).IsDiag)
    (inj : Set.InjOn (project π) A) :
    (fromEdgeSet (P ∪ A)).IsAcyclic ↔ (fromEdgeSet (project π '' A)).IsAcyclic := by
  have fin := Set.toFinite A
  induction A,fin using Set.Finite.induction_on with
  | empty => simp [hP]
  | @insert g A hnot _ ih =>
    induction g using Sym2.ind with | _ x y =>
    have ne := ne_of_good (clean _ (Set.mem_insert _ _))
    have neq : x ≠ y := fun e => ne (congrArg _ e)
    have small : ∀ g ∈ A, ¬(project π g).IsDiag :=
      fun k m => clean k (Set.mem_insert_of_mem _ m)
    have miss : s(π x,π y) ∉ project π '' A := by
      rintro ⟨k,hk,eq⟩
      exact hnot ((inj (Set.mem_insert_of_mem _ hk) (Set.mem_insert _ _) eq) ▸ hk)
    rw [push_insert,show P ∪ insert s(x,y) A = insert s(x,y) (P ∪ A) by ext; simp]
    change _ ↔ (fromEdgeSet (insert s(π x,π y) (project π '' A))).IsAcyclic
    rw [insert_valid _ _ _ neq (fun h => h.elim (outsidePin hπ ne) hnot),
      insert_valid _ _ _ ne miss, reach_quotient hπ A small]
    exact and_congr (ih small (inj.mono (Set.subset_insert _ _))) Iff.rfl

/-- An edge lost to a loop, or parallel to a forced edge, is already blocked. -/
lemma obstructed (hπ : contracts P π) (A : Set (Sym2 V)) (clean : ∀ g ∈ A, ¬(project π g).IsDiag)
    (x y : V) (ne : x ≠ y) (fresh : s(x,y) ∉ P ∪ A)
    (bad : (project π s(x,y)).IsDiag ∨ project π s(x,y) ∈ project π '' A) :
    ¬ (fromEdgeSet (P ∪ insert s(x,y) A)).IsAcyclic := by
  rw [show P ∪ insert s(x,y) A = insert s(x,y) (P ∪ A) by ext; simp,insert_valid _ _ _ ne fresh]
  intro h
  apply h.2
  by_cases q : π x = π y
  · exact ((hπ _ _).mp q).mono (fromEdgeSet_mono Set.subset_union_left)
  have m := bad.resolve_left (fun t => q (by simpa [project,Sym2.mk_isDiag_iff] using t))
  exact (reach_quotient hπ A clean x y).mpr (Adj.reachable ((fromEdgeSet_adj _).mpr ⟨m,q⟩))

end ForestStability


/-! Count a forest by conditioning on each remaining edge once.
The marginal effect on the quotient is either zero or an increment of one.
Liuning Peng with OpenAI Codex (GPT-6). -/
namespace ForestStability
open SimpleGraph
open scoped Classical

variable {W : Type} [Fintype W] [DecidableEq W]

lemma wZ_bump (w : Sym2 W → ℝ) (S : Set (Sym2 W)) (g : Sym2 W) (hg : ¬ g.IsDiag)
    (hn : g ∉ S) :
    wZ (Function.update w g (w g + 1)) S = wZ w S + wZ w (insert g S) := by
  have hi := wZ_update_single w S g hg hn (w g)
  have hu : Function.update w g (w g) = w := by ext i; by_cases h : i = g <;> simp [h]
  rw [hu, wZ_update_mem_eq _ _ _ (Set.mem_insert _ _) 0] at hi
  rw [wZ_update_single w S g hg hn, wZ_update_mem_eq _ _ _ (Set.mem_insert _ _) 0]
  linarith only [hi]

lemma wZ_zero (Q : Set (Sym2 W)) :
    wZ (fun _ => 0) Q = if (fromEdgeSet Q).IsAcyclic then 1 else 0 := by
  unfold wZ
  rw [Finset.sum_eq_single (∅ : Finset (Sym2 W))]
  · simp
  · intro F _ h
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr h
    split_ifs
    · exact Finset.prod_eq_zero hx rfl
    · rfl
  · simp

variable {V : Type} [Fintype V]
noncomputable def mult (π : V → W) (B : Set (Sym2 V)) (g : Sym2 W) : ℝ :=
  if g.IsDiag then 0 else (((B.toFinset.filter (fun b => project π b = g)).card : ℕ) : ℝ)

omit [Fintype W] in
lemma mult_insert (π : V → W) (B : Set (Sym2 V)) (g : Sym2 V) (h : g ∉ B) :
    mult π (insert g B) =
      if (project π g).IsDiag then mult π B else
        Function.update (mult π B) (project π g) (mult π B (project π g) + 1) := by
  funext x
  have k : g ∉ B.toFinset := by simpa using h
  by_cases eq : project π g = x
  · subst x
    by_cases loop : (project π g).IsDiag
    · simp [mult,loop]
    · simp [mult,loop,Set.toFinset_insert,Finset.filter_insert,k]
  · by_cases loop : (project π g).IsDiag <;>
      simp [mult,loop,Set.toFinset_insert,Finset.filter_insert,eq,Ne.symm eq]

def live (P B : Set (Sym2 V)) :=
  {F : Set (Sym2 V) | F ⊆ B ∧ (fromEdgeSet (P ∪ F)).IsAcyclic}

lemma splitChoices (P B : Set (Sym2 V)) (e : Sym2 V) (hm : e ∉ B) :
    (live P (insert e B)).ncard = (live P B).ncard + (live (insert e P) B).ncard := by
  let Y := {F ∈ live P (insert e B) | e ∈ F}
  have de : live P (insert e B) = live P B ∪ Y := by
    ext F
    constructor
    · intro k
      by_cases h : e ∈ F
      · exact Or.inr ⟨k,h⟩
      exact Or.inl ⟨fun x hx => (Set.mem_insert_iff.mp (k.1 hx)).resolve_left
        (fun j => h (j ▸ hx)),k.2⟩
    rintro (k|k)
    · exact ⟨k.1.trans (Set.subset_insert _ _),k.2⟩
    exact k.1
  have dis : Disjoint (live P B) Y := Set.disjoint_left.mpr fun _ h k => hm (h.1 k.2)
  have card : (live (insert e P) B).ncard = Y.ncard := by
    apply Set.ncard_congr (fun F _ => insert e F)
    · rintro F ⟨hb,ac⟩
      exact ⟨⟨Set.insert_subset_insert hb,by simpa [Set.insert_union] using ac⟩, Set.mem_insert _ _⟩
    · intro F H hF hH eq
      ext x
      by_cases he : x = e
      · subst x
        exact iff_of_false (fun h => hm (hF.1 h)) (fun h => hm (hH.1 h))
      have hx : x ∈ insert e F ↔ x ∈ insert e H := by rw [eq]
      simpa [he] using hx
    · rintro F ⟨⟨hF,ac⟩,h⟩
      have back : insert e (F \ {e}) = F := by
        rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem h]
      refine ⟨F \ {e}, ⟨fun x hx => (Set.mem_insert_iff.mp (hF hx.1)).resolve_left hx.2,?_⟩,back⟩
      rwa [show insert e P ∪ (F \ {e}) = P ∪ F by
        calc
          _ = P ∪ insert e (F \ {e}) := by ext; simp; tauto
          _ = _ := by rw [back]]
  rw [de,Set.ncard_union_eq dis,card]

noncomputable def mass (P B : Set (Sym2 V)) : ℝ :=
  {F : Set (Sym2 V) | F ⊆ B ∧ (fromEdgeSet (P ∪ F)).IsAcyclic}.ncard

lemma mass_insert (P B : Set (Sym2 V)) (g : Sym2 V) (h : g ∉ B) :
    mass P (insert g B) = mass P B + mass (insert g P) B := by
  have z := splitChoices P B g h
  unfold mass
  unfold live at z
  exact_mod_cast z

omit [Fintype V] in
lemma impossible_mass (P B : Set (Sym2 V)) (h : ¬ (fromEdgeSet P).IsAcyclic) :
    mass P B = 0 := by
  have emp : {F : Set (Sym2 V) | F ⊆ B ∧ (fromEdgeSet (P ∪ F)).IsAcyclic} = ∅ :=
    Set.eq_empty_of_forall_notMem (fun _ k => h (k.2.anti (fromEdgeSet_mono Set.subset_union_left)))
  unfold mass
  rw [emp,Set.ncard_empty,Nat.cast_zero]

omit [Fintype V] in
lemma mass_empty (P : Set (Sym2 V)) :
    mass P ∅ = if (fromEdgeSet P).IsAcyclic then 1 else 0 := by
  split
  next h =>
    have eq : {F : Set (Sym2 V) | F ⊆ ∅ ∧ (fromEdgeSet (P ∪ F)).IsAcyclic} = {∅} := by
      ext F; simp; rintro rfl; simpa using h
    unfold mass
    rw [eq,Set.ncard_singleton,Nat.cast_one]
  next h => exact impossible_mass _ _ h

theorem contraction {π : V → W} (P B : Set (Sym2 V)) (hπ : contracts P π) (ac : (fromEdgeSet P).IsAcyclic)
    (pb : Disjoint P B) (nl : ∀ g ∈ B, ¬ g.IsDiag)
    (Q : Set (Sym2 V)) (qb : Disjoint Q B)
    (clean : ∀ g ∈ Q, ¬(project π g).IsDiag) (inj : Set.InjOn (project π) Q) :
    mass (P ∪ Q) B = wZ (mult π B) (project π '' Q) := by
  have fin := Set.toFinite B
  induction B,fin using Set.Finite.induction_on generalizing Q with
  | empty =>
    have t : mult π ∅ = fun _ => 0 := by ext g; simp [mult]
    rw [mass_empty,t,wZ_zero,proj_isAcyclic_iff hπ ac Q clean inj]
  | @insert g B notin _ ih =>
    induction g using Sym2.ind with | _ x y =>
    have ne : x ≠ y := fun h => nl _ (Set.mem_insert _ _) (by simp [h])
    rw [Set.disjoint_insert_right] at pb qb
    have fresh : s(x,y) ∉ P ∪ Q := fun h => h.elim pb.1 qb.1
    have step (T : Set (Sym2 V)) (tb : Disjoint T B)
        (ct : ∀ g ∈ T, ¬ (project π g).IsDiag) (it : Set.InjOn (project π) T) :
        mass (P ∪ T) B = wZ (mult π B) (project π '' T) := by
      have nt : ∀ g ∈ B, ¬g.IsDiag := fun g hg => nl g (Set.mem_insert_of_mem _ hg)
      exact ih pb.2 nt T tb ct it
    rw [mass_insert _ _ _ notin,step Q qb.2 clean inj,mult_insert _ _ _ notin,
      show insert s(x,y) (P ∪ Q) = P ∪ insert s(x,y) Q by ext; simp]
    by_cases bad : (project π s(x,y)).IsDiag ∨ project π s(x,y) ∈ project π '' Q
    · rw [impossible_mass _ _ (obstructed hπ Q clean x y ne fresh bad),add_zero]
      split
      · rfl
      next k => exact (wZ_update_mem_eq _ _ _ (bad.resolve_left k) _).symm
    push Not at bad
    have hc : ∀ g ∈ insert s(x,y) Q, ¬ (project π g).IsDiag := by
      rintro g (rfl|h)
      · exact bad.1
      exact clean g h
    have hin : Set.InjOn (project π) (insert s(x,y) Q) := by
      rintro g (rfl|hg) i (rfl|hi) h
      · rfl
      · exact (bad.2 ⟨i,hi,h.symm⟩).elim
      · exact (bad.2 ⟨g,hg,h⟩).elim
      · exact inj hg hi h
    rw [if_neg bad.1,step _ (Set.disjoint_insert_left.mpr ⟨notin,qb.2⟩) hc hin,
      push_insert,wZ_bump _ _ _ bad.1 bad.2]

end ForestStability

/-!
Transport of a marked edge to a fresh endpoint.
Liuning Peng with OpenAI Codex (GPT-6). The series rule is classical.
-/
namespace ForestStability
open SimpleGraph
variable {W : Type}

def off (T : Set (Sym2 W)) (v : W) := ∀ g ∈ T, v ∉ g
def unused (w : Sym2 W → ℝ) (v : W) := ∀ g, v ∈ g → w g = 0

lemma alone {T : Set (Sym2 W)} {v x : W} (h : off T v)
    (ne : x ≠ v) : ¬ (fromEdgeSet T).Reachable x v := by
  intro k
  have r := k.symm
  rw [reachable_iff_reflTransGen] at r
  apply ne
  clear ne k
  induction r with
  | refl => rfl
  | @tail i j _ hij ih =>
    subst i
    exact (h _ ((fromEdgeSet_adj _).mp hij).1 (Sym2.mem_mk_left _ _)).elim

lemma oneLink {T : Set (Sym2 W)} {v x : W} (h : off T v) (ne : x ≠ v) :
    (fromEdgeSet (insert s(x,v) T)).IsAcyclic ↔ (fromEdgeSet T).IsAcyclic := by
  rw [insert_valid _ _ _ ne (fun k => h _ k (Sym2.mem_mk_right _ _))]
  exact and_iff_left (alone h ne)

lemma twoLinks {T : Set (Sym2 W)} {x y v : W} (h : off T v)
    (xy : x ≠ y) (xv : x ≠ v) (yv : y ≠ v) (m : s(x,y) ∉ T) :
    (fromEdgeSet (insert s(y,v) (insert s(x,v) T))).IsAcyclic ↔
    (fromEdgeSet (insert s(x,y) T)).IsAcyclic := by
  have ne : s(y,v) ≠ s(x,v) := by simp [xy.symm,yv]
  have hm : s(y,v) ∉ insert s(x,v) T :=
    fun k => h _ ((Set.mem_insert_iff.mp k).resolve_left ne) (Sym2.mem_mk_right _ _)
  rw [insert_valid _ _ _ yv hm,oneLink h xv,insert_valid _ _ _ xy m,reachAdd _ _ _ _ _ xv]
  simp only [alone h yv, false_or, Reachable.refl, and_true, false_and, or_false]
  exact and_congr_right fun _ => not_congr reachable_comm

variable [Fintype W] [DecidableEq W]

lemma wZ_add_leaf {w : Sym2 W → ℝ} {Q : Set (Sym2 W)} {x v : W}
    (hu : unused w v) (hq : off Q v) (xv : x ≠ v) :
    wZ w (insert s(x,v) Q) = wZ w Q := by
  classical
  unfold wZ
  refine Finset.sum_congr rfl fun F _ => ?_
  by_cases z : ∏ g ∈ F, w g = 0
  · simp [z]
  have hf : off (F : Set (Sym2 W)) v :=
    fun g hg hv => z (Finset.prod_eq_zero (show g ∈ F from hg) (hu g hv))
  have t : off (Q ∪ (F : Set (Sym2 W))) v := fun g hg =>
    hg.elim (hq g) (hf g)
  have eq : (∀ g ∈ F, ¬g.IsDiag ∧ g ∉ insert s(x,v) Q) ↔
      (∀ g ∈ F, ¬g.IsDiag ∧ g ∉ Q) := by
    refine forall_congr' fun g => forall_congr' fun hg => ?_
    have ne : g ≠ s(x,v) := fun h => hf g hg (h ▸ Sym2.mem_mk_right _ _)
    simp only [Set.mem_insert_iff,ne,false_or]
  rw [eq,Set.insert_union,oneLink t xv]

lemma wZ_series {w : Sym2 W → ℝ} {Q : Set (Sym2 W)} {x y v : W}
    (hu : unused w v) (hq : off Q v) (xy : x ≠ y) (xv : x ≠ v) (yv : y ≠ v)
    (wxy : w s(x,y) = 0) (qxy : s(x,y) ∉ Q) :
    wZ w (insert s(y,v) (insert s(x,v) Q)) = wZ w (insert s(x,y) Q) := by
  classical
  unfold wZ
  refine Finset.sum_congr rfl fun F _ => ?_
  by_cases z : ∏ g ∈ F, w g = 0
  · simp [z]
  have hf : off (F : Set (Sym2 W)) v :=
    fun g hg hv => z (Finset.prod_eq_zero (show g ∈ F from hg) (hu g hv))
  have t : off (Q ∪ (F : Set (Sym2 W))) v := fun g hg =>
    hg.elim (hq g) (hf g)
  have mf : s(x,y) ∉ F := fun h => z (Finset.prod_eq_zero h wxy)
  have eq : (∀ g ∈ F, ¬g.IsDiag ∧ g ∉ insert s(y,v) (insert s(x,v) Q)) ↔
      (∀ g ∈ F, ¬g.IsDiag ∧ g ∉ insert s(x,y) Q) := by
    refine forall_congr' fun g => forall_congr' fun hg => ?_
    have ne (a : W) : g ≠ s(a,v) := fun h => hf g hg (h ▸ Sym2.mem_mk_right _ _)
    have e : g ≠ s(x,y) := fun h => mf (h ▸ hg)
    simp only [Set.mem_insert_iff,ne,e,false_or]
  rw [eq,Set.insert_union,Set.insert_union,Set.insert_union,
    twoLinks t xy xv yv (fun h => h.elim qxy mf)]

end ForestStability

/-! Transport the sign of the determinant, retaining every old edge weight. -/
namespace ForestStability
open SimpleGraph
variable {W : Type} [Fintype W] [DecidableEq W]
noncomputable def gap (w : Sym2 W → ℝ) (e f : Sym2 W) :=
  wZ w {e} * wZ w {f} - wZ w ∅ * wZ w {e,f}

lemma wZ_pendant {Q : Set (Sym2 W)} {w : Sym2 W → ℝ} {v x y : W}
    (uv : unused w v) (qv : off Q v) (xy : x ≠ y) (xv : x ≠ v) (yv : y ≠ v)
    (wxy : w s(x,y) = 0) (qxy : s(x,y) ∉ Q) (r : ℝ) :
    let w' := Function.update w s(y,v) r
    wZ w' Q = (1+r) * wZ w Q ∧
      wZ w' (insert s(x,v) Q) = wZ w Q + r * wZ w (insert s(x,y) Q) := by
  have nl : ¬s(y,v).IsDiag := by simp [yv]
  have mq : s(y,v) ∉ Q := fun k => qv _ k (Sym2.mem_mk_right _ _)
  have ne : s(y,v) ≠ s(x,v) := by simp [xy.symm,yv]
  have fresh : s(y,v) ∉ insert s(x,v) Q := by simp [ne,mq]
  have z : Function.update w s(y,v) 0 = w := by
    have ww := uv _ (Sym2.mem_mk_right y v)
    rw [← ww, Function.update_eq_self]
  dsimp only
  rw [wZ_update_single w Q _ nl mq,wZ_update_single w (insert s(x,v) Q) _ nl fresh,z,
    wZ_add_leaf uv qv yv,wZ_add_leaf uv qv xv,wZ_series uv qv xy xv yv wxy qxy]
  constructor
  · ring
  · rfl

theorem marked_series {w : Sym2 W → ℝ} {v x y : W} (e : Sym2 W)
    (uv : unused w v) (ev : v ∉ e) (xy : x ≠ y) (xv : x ≠ v) (yv : y ≠ v)
    (wxy : w s(x,y) = 0) (qxy : s(x,y) ≠ e) (r : ℝ) :
    gap (Function.update w s(y,v) r) e s(x,v) = r*(1+r)*gap w e s(x,y) := by
  have zero := wZ_pendant (Q := ∅) uv (fun _ k => k.elim) xy xv yv wxy (by simp) r
  have one := wZ_pendant (Q := {e}) uv (by rintro g rfl; exact ev) xy xv yv wxy (by simpa) r
  dsimp only at zero one
  rw [show insert s(x,v) (∅ : Set (Sym2 W)) = {s(x,v)} by ext; simp,
    show insert s(x,y) (∅ : Set (Sym2 W)) = {s(x,y)} by ext; simp] at zero
  rw [Set.pair_comm s(x,v) e,Set.pair_comm s(x,y) e] at one
  unfold gap
  rw [zero.1,zero.2,one.1,one.2]
  ring

/-- Replace cd by a three-edge series chain, marking its middle edge.
This is a change of vertex set when the two fresh vertices need to be
adjoined. It does not assert elimination on a fixed vertex set. -/
theorem shield {w : Sym2 W → ℝ} {a b c d i j : W}
    (hi : unused w i) (hj : unused w j)
    (ai : a ≠ i) (aj : a ≠ j) (bi : b ≠ i) (bj : b ≠ j)
    (ci : c ≠ i) (cj : c ≠ j) (di : d ≠ i) (dj : d ≠ j) (ij : i ≠ j)
    (cd : c ≠ d) (ne : s(c,d) ≠ s(a,b)) (zero : w s(c,d) = 0) :
    let w' := Function.update (Function.update w s(d,i) 1) s(c,j) 1
    gap w' s(a,b) s(i,j) = 4 * gap w s(a,b) s(c,d) := by
  let v := Function.update w s(d,i) 1
  have ei : i ∉ s(a,b) := by simp [ai.symm,bi.symm]
  have ej : j ∉ s(a,b) := by simp [aj.symm,bj.symm]
  have no : unused v j := by
    intro g h
    have k : g ≠ s(d,i) := by
      intro eq
      subst g
      simp [dj.symm,ij.symm] at h
    rw [show v g = _ from Function.update_of_ne k _ _,hj g h]
  have z : v s(i,c) = 0 := by
    have k : s(i,c) ≠ s(d,i) := by simp [di.symm,cd]
    exact (Function.update_of_ne k _ _).trans (hi _ (Sym2.mem_mk_left _ _))
  have ic : s(i,c) ≠ s(a,b) := fun h => ei (h ▸ Sym2.mem_mk_left _ _)
  have p := marked_series s(a,b) hi ei cd ci di zero ne 1
  have q := marked_series s(a,b) no ej ci.symm ij cj z ic 1
  rw [show s(i,c) = s(c,i) from Sym2.eq_swap] at q
  dsimp only
  rw [q,p]
  ring

end ForestStability


/-! A finite labelled quotient and a canonical terminal pair.
The weighted partition function and the two matching hypotheses have
the meanings of BadoMatchingGraph and H2MatchingBridge. The proof
of series transport is independent of fixed-order direct elimination.
Liuning Peng with OpenAI Codex (GPT-6), building on drafts by
Liuning Peng with Antigravity. -/

namespace ForestStability
open SimpleGraph
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]

def natural (w : Sym2 W → ℝ) : Prop := ∀ g, ∃ n : ℕ, w g = n

omit [Fintype W] [DecidableEq W] in
lemma natural.nonneg {w : Sym2 W → ℝ} (h : natural w) (g : Sym2 W) : 0 ≤ w g := by
  obtain ⟨n,r⟩ := h g
  rw [r]
  exact Nat.cast_nonneg _

omit [Fintype W] in
lemma natural.set {w : Sym2 W → ℝ} (h : natural w) (g : Sym2 W) (n : ℕ) :
    natural (Function.update w g (n : ℝ)) := by
  intro k
  by_cases e : k = g
  · subst k
    exact ⟨n,Function.update_self _ _ _⟩
  rw [Function.update_of_ne e]
  exact h k

omit [Fintype W] in
lemma mult_natural (π : V → W) (B : Set (Sym2 V)) : natural (mult π B) := by
  intro g
  unfold mult
  split
  · exact ⟨0,by simp⟩
  · exact ⟨_,rfl⟩

omit [Fintype W] in
lemma outside_mult (π : V → W) (B : Set (Sym2 V)) (i : W) (hi : ∀ x, π x ≠ i) :
    unused (mult π B) i := by
  intro g hg
  have z : (B.toFinset.filter fun b => project π b = g) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro b hb
    have e := (Finset.mem_filter.mp hb).2
    rw [← e] at hg
    induction b using Sym2.ind with | _ x y =>
    rcases Sym2.mem_iff.mp hg with h|h
    · exact hi x h.symm
    · exact hi y h.symm
  simp [mult,z]

omit [Fintype W] in
lemma unused.update {w : Sym2 W → ℝ} {i : W} (hu : unused w i) {e : Sym2 W}
    (he : i ∉ e) (t : ℝ) : unused (Function.update w e t) i := by
  intro g hg
  have hn : g ≠ e := fun h => he (h ▸ hg)
  rw [Function.update_of_ne hn,hu _ hg]

/-- Exact determinant transfer, including background edges mapping to marks. -/
theorem projectionGap {P B : Set (Sym2 V)} {π : V → W} {e f : Sym2 V}
    (hπ : contracts P π) (ac : (fromEdgeSet P).IsAcyclic)
    (pb : Disjoint P B) (nl : ∀ g ∈ B, ¬g.IsDiag) (eb : e ∉ B) (fb : f ∉ B)
    (en : ¬ (project π e).IsDiag) (fnl : ¬ (project π f).IsDiag)
    (ne : project π e ≠ project π f) :
    let w := Function.update (Function.update (mult π B) (project π e) 0) (project π f) 0
    gap w (project π e) (project π f) =
      mass (insert e P) B * mass (insert f P) B -
        mass P B * mass (insert e (insert f P)) B := by
  have r := contraction P B hπ ac pb nl
  have n := r ∅ (by simp) (by simp) (by simp)
  have a := r {e} (by simpa) (by simpa) (Set.injOn_singleton _ _)
  have b := r {f} (by simpa) (by simpa) (Set.injOn_singleton _ _)
  have inj : Set.InjOn (project π) {e,f} := by
    rintro x (rfl|rfl) y (rfl|rfl) h
    · rfl
    · exact (ne h).elim
    · exact (ne h.symm).elim
    · rfl
  have u := r {e,f} (by simp [eb,fb]) (by simp [en,fnl]) inj
  rw [Set.union_empty,Set.image_empty] at n
  rw [Set.image_singleton,show P ∪ {e} = insert e P by ext; simp] at a
  rw [Set.image_singleton,show P ∪ {f} = insert f P by ext; simp] at b
  rw [Set.image_pair,show P ∪ {e,f} = insert e (insert f P) by ext; simp] at u
  rw [a,b,n,u]
  exact (wZ_cancel_parallel _ _ _ en fnl ne).symm

set_option maxHeartbeats 650000 in
/-- An integer-weighted witness on any faithful realization of the component labels. -/
theorem witness {G : SimpleGraph V} {P B : Set (Sym2 V)} {π : V → W} {x y z v : V}
    (hπ : contracts P π) (pb : Disjoint P B) (hb : B ⊆ G.edgeSet)
    (he : s(x,y) ∈ G.edgeSet) (hf : s(z,v) ∈ G.edgeSet)
    (ep : s(x,y) ∉ P) (fp : s(z,v) ∉ P) (eb : s(x,y) ∉ B) (fb : s(z,v) ∉ B)
    (sep : ¬ ∃ i ∈ s(x,y), ∃ j ∈ s(z,v), (fromEdgeSet P).Reachable i j)
    (hu : (fromEdgeSet (insert s(x,y) (insert s(z,v) P))).IsAcyclic) :
    let a := π x
    let b := π y
    let c := π z
    let d := π v
    ∃ w : Sym2 W → ℝ, natural w ∧
      (∀ i, (∀ k, π k ≠ i) → unused w i) ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      w s(a,b) = 0 ∧ w s(c,d) = 0 ∧
      gap w s(a,b) s(c,d) =
        mass (insert s(x,y) P) B * mass (insert s(z,v) P) B -
          mass P B * mass (insert s(x,y) (insert s(z,v) P)) B := by
  have acP := hu.anti (fromEdgeSet_mono
    ((Set.subset_insert s(z,v) P).trans (Set.subset_insert s(x,y) _)))
  have acE := hu.anti (fromEdgeSet_mono (Set.insert_subset_insert (a := s(x,y)) (Set.subset_insert s(z,v) P)))
  have acF := hu.anti (fromEdgeSet_mono (Set.subset_insert s(x,y) _))
  have ab : π x ≠ π y := fun h =>
    ((insert_valid _ _ _ (G.mem_edgeSet.mp he).ne ep).mp acE).2 ((hπ _ _).mp h)
  have cd : π z ≠ π v := fun h =>
    ((insert_valid _ _ _ (G.mem_edgeSet.mp hf).ne fp).mp acF).2 ((hπ _ _).mp h)
  have ac : π x ≠ π z := fun h => sep ⟨_,Sym2.mem_mk_left _ _,_,Sym2.mem_mk_left _ _,(hπ _ _).mp h⟩
  have ad : π x ≠ π v := fun h => sep ⟨_,Sym2.mem_mk_left _ _,_,Sym2.mem_mk_right _ _,(hπ _ _).mp h⟩
  have bc : π y ≠ π z := fun h => sep ⟨_,Sym2.mem_mk_right _ _,_,Sym2.mem_mk_left _ _,(hπ _ _).mp h⟩
  have bd : π y ≠ π v := fun h => sep ⟨_,Sym2.mem_mk_right _ _,_,Sym2.mem_mk_right _ _,(hπ _ _).mp h⟩
  have ne : s(π x,π y) ≠ s(π z,π v) := by simp [ac,ad]
  let w := Function.update (Function.update (mult π B) s(π x,π y) 0) s(π z,π v) 0
  have nat : natural w := by
    simpa using (((mult_natural π B).set s(π x,π y) 0).set s(π z,π v) 0)
  refine ⟨w,nat,?_,ab,ac,ad,bc,bd,cd,by simp [w,ne],by simp [w],?_⟩
  · intro i hi
    have k : i ∉ s(π x,π y) := by simp [(hi x).symm,(hi y).symm]
    have m : i ∉ s(π z,π v) := by simp [(hi z).symm,(hi v).symm]
    exact ((outside_mult π B i hi).update k 0).update m 0
  · have u := projectionGap (e := s(x,y)) (f := s(z,v)) hπ acP pb (fun _ hg => G.not_isDiag_of_mem_edgeSet (hb hg))
      eb fb (by simp [project,ab]) (by simp [project,cd]) ne
    simp only [project,Sym2.map_mk] at u
    exact u

end ForestStability


/-! Zero direct cross weights with two auxiliary vertices.
Liuning Peng with OpenAI Codex (GPT-6). The real-weighted targets use
the conventions of the earlier graph matching drafts with Antigravity. -/

namespace ForestStability
open SimpleGraph
open scoped Classical

def ShieldSign : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W], 7 ≤ Fintype.card W →
    ∀ (w : Sym2 W → ℝ), natural w → ∀ a b i j : W,
    a ≠ b → a ≠ i → a ≠ j → b ≠ i → b ≠ j → i ≠ j →
    w s(a,b) = 0 → w s(i,j) = 0 →
    w s(a,i) = 0 → w s(a,j) = 0 → w s(b,i) = 0 → w s(b,j) = 0 →
    0 ≤ gap w s(a,b) s(i,j)

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The determinant scales even if the graph has arbitrary other components. -/
theorem noCrossLift {w : Sym2 W → ℝ} {a b c d i j : W}
    (nat : natural w)
    (hi : unused w i) (hj : unused w j)
    (_ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ai : a ≠ i) (aj : a ≠ j) (bi : b ≠ i) (bj : b ≠ j)
    (ci : c ≠ i) (cj : c ≠ j) (di : d ≠ i) (dj : d ≠ j) (ij : i ≠ j)
    (za : w s(a,b) = 0) (zc : w s(c,d) = 0) :
    ∃ w' : Sym2 W → ℝ, natural w' ∧ w' s(a,b) = 0 ∧ w' s(i,j) = 0 ∧
      w' s(a,i) = 0 ∧ w' s(a,j) = 0 ∧ w' s(b,i) = 0 ∧ w' s(b,j) = 0 ∧
      gap w' s(a,b) s(i,j) = 4 * gap w s(a,b) s(c,d) := by
  let w' := Function.update (Function.update w s(d,i) 1) s(c,j) 1
  have nat' : natural w' := by simpa using (nat.set s(d,i) 1).set s(c,j) 1
  have keep (x y : W) (hx : x ≠ c) (hxd : x ≠ d) (hxi : x ≠ i) (hxj : x ≠ j) :
      w' s(x,y) = w s(x,y) := by
    have ne₁ : s(x,y) ≠ s(c,j) := by simp [hx,hxj]
    have ne₂ : s(x,y) ≠ s(d,i) := by simp [hxd,hxi]
    simp [w',ne₁,ne₂]
  have ne : s(c,d) ≠ s(a,b) := by simp [ac.symm,bc.symm]
  have h1 : s(i,j) ≠ s(d,i) := by simp [di.symm,dj.symm]
  have h2 : s(i,j) ≠ s(c,j) := by simp [ci.symm,ij]
  refine ⟨w',nat', (keep a b ac ad ai aj).trans za,?_,
    (keep a i ac ad ai aj).trans (hi _ (Sym2.mem_mk_right _ _)),
    (keep a j ac ad ai aj).trans (hj _ (Sym2.mem_mk_right _ _)),
    (keep b i bc bd bi bj).trans (hi _ (Sym2.mem_mk_right _ _)),
    (keep b j bc bd bi bj).trans (hj _ (Sym2.mem_mk_right _ _)),
    shield hi hj ai aj bi bj ci cj di dj ij cd ne zc⟩
  rw [show w' s(i,j) = _ from Function.update_of_ne h2 _ _,Function.update_of_ne h1]
  exact hi _ (Sym2.mem_mk_left _ _)

variable {V : Type} [Fintype V]

theorem augmented (h : ShieldSign) (G : SimpleGraph V) (P B : Set (Sym2 V))
    (e f : Sym2 V) (hB : B ⊆ G.edgeSet) (pb : Disjoint P B)
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (ep : e ∉ P) (fp : f ∉ P)
    (eb : e ∉ B) (fb : f ∉ B) (sep : ¬ ∃ i ∈ e, ∃ j ∈ f, (fromEdgeSet P).Reachable i j)
    (hu : (fromEdgeSet (insert e (insert f P))).IsAcyclic) :
    mass P B * mass (insert e (insert f P)) B ≤ mass (insert e P) B * mass (insert f P) B := by
  classical
  induction e using Sym2.ind with | _ x y =>
  induction f using Sym2.ind with | _ z v =>
  let C := (fromEdgeSet P).ConnectedComponent
  let _ : Fintype C := Fintype.ofFinite C
  let W := C ⊕ Fin 3
  let π : V → W := fun k => Sum.inl ((fromEdgeSet P).connectedComponentMk k)
  have proj : contracts P π := by
    intro k l
    exact Sum.inl.injEq _ _ |>.to_iff.trans ConnectedComponent.eq
  obtain ⟨w,nat,avoid,ab,ac,ad,bc,bd,cd,za,zc,eq⟩ :=
    witness proj pb hB he hf ep fp eb fb sep hu
  let i : W := Sum.inr 0
  let j : W := Sum.inr 1
  have ai (k : V) : π k ≠ i := by simp [π,i]
  have aj (k : V) : π k ≠ j := by simp [π,j]
  have ij : i ≠ j := fun h => (by decide : (0 : Fin 3) ≠ 1) (Sum.inr.inj h)
  have card : 7 ≤ Fintype.card W := by
    have hc : 4 ≤ Fintype.card C := by
      let φ : C → W := Sum.inl
      let t := (fromEdgeSet P).connectedComponentMk
      have n (u r : V) (d : π u ≠ π r) : t u ≠ t r := fun q => d (congrArg φ q)
      have ha : t x ∉ ({t y,t z,t v} : Finset C) := by simp [n _ _ ab,n _ _ ac,n _ _ ad]
      have hb : t y ∉ ({t z,t v} : Finset C) := by simp [n _ _ bc,n _ _ bd]
      have m := Finset.card_le_univ ({t x,t y,t z,t v} : Finset C)
      rw [Finset.card_insert_of_notMem ha,Finset.card_insert_of_notMem hb,
        Finset.card_pair (n _ _ cd)] at m
      exact m
    change 7 ≤ Fintype.card (C ⊕ Fin 3)
    rw [Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨w',nat',qa,qc,m1,m2,m3,m4,k⟩ :=
    noCrossLift nat (avoid i ai) (avoid j aj) ab ac ad bc bd cd
      (ai x) (aj x) (ai y) (aj y) (ai z) (aj z) (ai v) (aj v) ij za zc
  have sign := h W card w' nat' _ _ _ _ ab (ai x) (aj x) (ai y) (aj y) ij qa qc m1 m2 m3 m4
  rw [k,eq] at sign
  linarith only [sign]

end ForestStability


/-!
A single weighted matching test suffices. This route uses additional
vertices. It does not assert the fixed-order elimination of Bado's paper.
The wZ definition and the matching targets are from the Liuning Peng and
Antigravity drafts. Adaptation and proof by Liuning Peng with OpenAI Codex (GPT-6).
-/
namespace ForestStability
open SimpleGraph

/-- Real-weighted negative correlation on `Fin 6` with terminals `0, 1` and `2, 3`,
    zero marked weights `w(01) = w(23) = 0`, and canonical matching cross-edges `w(03) = w(12) = 0`. -/
def H1_matching : Prop :=
  ∀ w : Sym2 (Fin 6) → ℝ, (∀ g, 0 ≤ w g) →
    w s(0, 1) = 0 → w s(2, 3) = 0 → w s(0, 3) = 0 → w s(1, 2) = 0 →
    wZ w ∅ * wZ w {s(0, 1), s(2, 3)} ≤ wZ w {s(0, 1)} * wZ w {s(2, 3)}

/-- Real-weighted negative correlation on finite vertex sets with at least `7` vertices,
    distinct terminals `t₀, t₁, t₂, t₃`, zero marked weights `w(t₀t₁) = w(t₂t₃) = 0`,
    and canonical matching cross-edges `w(t₀t₃) = w(t₁t₂) = 0`. -/
def H2_matching : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W], 7 ≤ Fintype.card W →
  ∀ (w : Sym2 W → ℝ), (∀ g, 0 ≤ w g) →
  ∀ (t₀ t₁ t₂ t₃ : W),
    t₀ ≠ t₁ → t₀ ≠ t₂ → t₀ ≠ t₃ → t₁ ≠ t₂ → t₁ ≠ t₃ → t₂ ≠ t₃ →
    w s(t₀, t₁) = 0 → w s(t₂, t₃) = 0 → w s(t₀, t₃) = 0 → w s(t₁, t₂) = 0 →
    wZ w ∅ * wZ w {s(t₀, t₁), s(t₂, t₃)} ≤ wZ w {s(t₀, t₁)} * wZ w {s(t₂, t₃)}


theorem shield_of_matching (h : H2_matching) : ShieldSign := by
  intro W _ _ n w hw a b i j ab ai aj bi bj ij za zb _ zaj zbi _
  rw [gap,sub_nonneg]
  exact h W n w hw.nonneg a b i j ab ai aj bi bj ij za zb zaj zbi

theorem pinned_disjoint (h : ShieldSign) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (P B : Set (Sym2 V)) (e f : Sym2 V),
      (P ⊆ G.edgeSet ∧ B ⊆ G.edgeSet ∧ Disjoint P B ∧
        e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ e ≠ f ∧
        e ∉ P ∧ f ∉ P ∧ e ∉ B ∧ f ∉ B) →
      ¬ (∃ i ∈ e, ∃ j ∈ f, (fromEdgeSet P).Reachable i j) →
      let Z := fun (Q C : Set (Sym2 V)) =>
        ({F : Set (Sym2 V) | F ⊆ C ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard : ℤ)
      0 < Z (insert e (insert f P)) B →
      Z P B * Z (insert e (insert f P)) B ≤ Z (insert e P) B * Z (insert f P) B := by
  intro V _ G P B e f w sep
  dsimp only
  intro hu
  obtain ⟨_,hB,pb,he,hf,_,ep,fp,eb,fb⟩ := w
  have hpos : 0 < ({F : Set (Sym2 V) | F ⊆ B ∧ (fromEdgeSet (insert e (insert f P) ∪ F)).IsAcyclic}).ncard := by
    exact_mod_cast hu
  obtain ⟨F,hF⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
  have ac := hF.2.anti (fromEdgeSet_mono Set.subset_union_left)
  have k := augmented h G P B e f hB pb he hf ep fp eb fb sep ac
  unfold mass at k
  exact_mod_cast k

theorem h2_matching_reduction (_h1 : H1_matching) (h2 : H2_matching) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (P B : Set (Sym2 V)) (e f : Sym2 V),
      (P ⊆ G.edgeSet ∧ B ⊆ G.edgeSet ∧ Disjoint P B ∧
        e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ e ≠ f ∧
        e ∉ P ∧ f ∉ P ∧ e ∉ B ∧ f ∉ B) →
      ¬ (∃ i ∈ e, ∃ j ∈ f, (fromEdgeSet P).Reachable i j) →
      6 ≤ Nat.card (fromEdgeSet P).ConnectedComponent →
      let Z := fun (Q C : Set (Sym2 V)) =>
        ({F : Set (Sym2 V) | F ⊆ C ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard : ℤ)
      0 < Z (insert e (insert f P)) B →
      Z P B * Z (insert e (insert f P)) B ≤ Z (insert e P) B * Z (insert f P) B := by
  intro V _ G P B e f w sep _
  exact pinned_disjoint (shield_of_matching h2) V G P B e f w sep

end ForestStability
