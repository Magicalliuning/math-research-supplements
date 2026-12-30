import ActiveRanks

/-!
# Choosing subfaces using missing traces on small transversals

The ambient set need not be the support of the family.
-/
namespace VCShadow
open Finset

variable {α : Type*} [DecidableEq α] {F U H : Finset (Finset α)}
  {A B C E X P : Finset α} {d : ℕ}

/-- Outside C, a transversal of the other members. -/
def Blocker (d : ℕ) (F : Finset (Finset α)) (C E : Finset α) : Prop :=
  E.card ≤ d+1 ∧ Disjoint E C ∧ ∀ A ∈ F, A ≠ C → (E ∩ A).Nonempty

def Pass (d : ℕ) (E P X : Finset α) : Prop :=
  (E ∩ X).Nonempty ∧ (E.card = d+1 → E ∩ X ≠ P)

theorem blocker_pattern (hvc : F.vcDim ≤ d) (hb : Blocker d F C E) :
    ∃ P : Finset α, (E.card = d+1 → Missing d F E P) ∧ ∀ A ∈ F, A ≠ C → Pass d E P A := by
  by_cases he : E.card = d+1
  · obtain ⟨P,hp⟩ := exists_missing hvc he
    exact ⟨P,fun _ => hp,fun A ha hne => ⟨hb.2.2 _ ha hne,fun _ => hp.absent _ ha⟩⟩
  · exact ⟨∅,fun h => (he h).elim,fun A ha hne => ⟨hb.2.2 _ ha hne,fun h => (he h).elim⟩⟩

theorem Pass.point (h : Pass d E P A) :
    ∃ x ∈ A, ∀ Y : Finset α, x ∈ Y → Y ⊆ A → Pass d E P Y := by
  by_cases hp : P ⊆ E ∩ A ∧ E.card = d+1
  · obtain ⟨x,hx⟩ := sdiff_nonempty.mpr
      (show ¬ E ∩ A ⊆ P from fun hs => h.2 hp.2 (Subset.antisymm hs hp.1))
    obtain ⟨he,ha⟩ := mem_inter.mp (mem_sdiff.mp hx).1
    exact ⟨x,ha,fun Y hy _ => ⟨⟨x,mem_inter.mpr ⟨he,hy⟩⟩,fun _ heq =>
      (mem_sdiff.mp hx).2 (heq ▸ mem_inter.mpr ⟨he,hy⟩)⟩⟩
  · obtain ⟨x,hx⟩ := h.1
    obtain ⟨he,ha⟩ := mem_inter.mp hx
    refine ⟨x,ha,fun Y hy hs => ⟨⟨x,mem_inter.mpr ⟨he,hy⟩⟩,fun hc heq => hp ⟨?_,hc⟩⟩⟩
    rw [← heq]
    exact inter_subset_inter Subset.rfl hs

structure Tests (d : ℕ) (F U : Finset (Finset α)) where
  E : U → Finset α
  P : U → Finset α
  block : ∀ C, Blocker d F C.val (E C)
  missing : ∀ C, (E C).card = d+1 → Missing d F (E C) (P C)
  pass : ∀ C, ∀ A ∈ F, A ≠ C.val → Pass d (E C) (P C) A

def Tests.good (t : Tests d F U) (A Y : Finset α) : Prop :=
  ∀ C : U, A ≠ C.val → Pass d (t.E C) (t.P C) Y

theorem Tests.core (t : Tests d F U) (hu : U.card ≤ d)
    (ha : A ∈ F) (hl : d < A.card) :
    ∃ W ⊆ A, W.card = d ∧ ∀ Y : Finset α, W ⊆ Y → Y ⊆ A → t.good A Y := by
  classical
  have hchoice (C : U) : ∃ x ∈ A, ∀ Y : Finset α, x ∈ Y → Y ⊆ A → A ≠ C.val →
      Pass d (t.E C) (t.P C) Y := by
    by_cases hn : A ≠ C.val
    · obtain ⟨x,hx,h⟩ := (t.pass C A ha hn).point
      exact ⟨x,hx,fun Y hy hs _ => h Y hy hs⟩
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
      exact ⟨x,hx,fun _ _ _ h => (hn h).elim⟩
  choose f hf hp using hchoice
  have hs : univ.image f ⊆ A := by
    intro x hx
    obtain ⟨C,_,rfl⟩ := mem_image.mp hx
    exact hf C
  have hc : (univ.image f).card ≤ d := card_image_le.trans (by
    rw [card_univ,Fintype.card_coe]; exact hu)
  obtain ⟨W,hw,ha',hc'⟩ := exists_subsuperset_card_eq hs hc hl.le
  exact ⟨W,ha',hc',fun Y hy hs' C hn => hp C Y
    (hy (hw (mem_image_of_mem f (mem_univ C)))) hs' hn⟩

theorem pure_shadow (hr : ∀ Y ∈ H, Y.card = d+1) : shadow (d+1) H = H := by
  ext Y
  constructor
  · intro h
    obtain ⟨hc,X,hx,hy⟩ := mem_shadow.mp h
    rwa [eq_of_subset_of_card_le hy ((hr X hx).trans hc.symm).le]
  · exact fun h => mem_shadow.mpr ⟨hr _ h,Y,h,Subset.rfl⟩

variable [Fintype α]

theorem Active.all_traces (h : Active d H) (hr : ∀ Y ∈ H, Y.card = d+1)
    (hx : X ∈ H) : H.Shatters X := by
  have hsh := h.shatters_min (by rw [← pure_shadow hr]; exact shadow_ac _ _)
    (fun Y hy => (hr Y hy).ge) hx (hr _ hx)
  rwa [pure_shadow hr] at hsh

/-- The exterior test needs only one missing trace if E has size d+1. -/
theorem Active.no_unique (h : Active d H) (hr : ∀ Y ∈ H, Y.card = d+1)
    (he : E.card ≤ d+1) (hsh : E.card = d+1 → ¬ H.Shatters E)
    (hx : X ∈ H) (hd : Disjoint E X)
    (huniq : ∀ Y ∈ H, Disjoint E Y → Y = X) : False := by
  obtain ⟨_,μ,hμ,hz⟩ := h
  have low : ∀ S : Finset α, S.card ≤ d → moment μ S = 0 := by
    have lemma' : ∀ ν : shadow (d+1) H → ℚ,
        (∀ S : Finset α, S.card = d → moment ν S = 0) →
        ∀ S : Finset α, S.card ≤ d → moment ν S = 0 :=
      fun _ hh => uniform_moments (Nat.le_succ d) hh
    rw [pure_shadow hr] at lemma'
    exact lemma' μ (exact_moments_zero hz)
  have proper (S : Finset α) (_ : S ⊆ E) (hs : S.card < E.card) : moment μ S = 0 :=
    low S (by omega)
  have hm : moment μ E = 0 := by
    by_contra hn
    exact hsh (by by_contra! hh; exact hn (low E (by omega)))
      (shatters_of_min_moment hn proper)
  have hc : cell μ ∅ E = 0 := by
    rw [cell_formula μ ∅ E (by simp) (by rw [empty_union]; exact proper),
      empty_union, hm, mul_zero]
  unfold cell at hc
  rw [sum_eq_single (⟨X,hx⟩ : H)] at hc
  · have htest : ∅ ⊆ X ∧ Disjoint E X := ⟨empty_subset _,hd⟩
    exact hμ ⟨X,hx⟩ ((if_pos htest).symm.trans hc)
  · intro Y _ hy
    exact if_neg fun hh => hy (Subtype.ext (huniq Y.val Y.property hh.2))
  · exact fun hn => (hn (mem_univ _)).elim

end VCShadow
