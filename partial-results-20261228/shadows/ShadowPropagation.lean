import ShadowMiddleExtension
import ShadowPairs

/-!
# A missing trace forces all corresponding middle sets into the shadow

Apply the extension identity to an alternating sum restricted to the
middle shadow. The unique transversal realizing the omitted pattern
must itself occur in that shadow.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
variable {d r : ℕ} {Q E P R : Finset α} {l : SumRule α}

def readRule (F : Finset (Finset α)) (r : ℕ) (l : SumRule α) (R : shadow r F) : ℚ :=
  l (pointFn R.val)

theorem OnLayer.restrict_eq (h : OnLayer Q r l) {G : Finset (Finset α)}
    (p : Finset α → Prop) [DecidablePred p] (hp : ∀ X ⊆ Q, X.card = r → p X → X ∈ G) :
    (∑ U : G, if p U.val then l (pointFn U.val) else 0) =
      l (fun X => if p X then 1 else 0) := by
  have he : (∑ U : G, if p U.val then l (pointFn U.val) else 0) =
      l (∑ U : G, if p U.val then pointFn U.val else 0) := by
    rw [map_sum]
    exact sum_congr rfl fun U _ => by by_cases hu : p U.val <;> simp [hu]
  rw [he]
  apply h.congr
  intro X hx hc
  rw [sum_apply]
  by_cases hpx : p X
  · let U : G := ⟨X,hp X hx hc hpx⟩
    rw [if_pos hpx, sum_eq_single U]
    · simp [U,hpx,pointFn]
    · intro V _ hne
      have hn : X ≠ V.val := fun hh => hne (Subtype.ext hh.symm)
      by_cases hv : p V.val <;> simp [hv,pointFn,hn]
    · intro hn
      exact (hn (mem_univ _)).elim
  · rw [if_neg hpx]
    refine sum_eq_zero ?_
    intro U _
    by_cases hu : p U.val
    · have hn : X ≠ U.val := fun hh => hpx (hh.symm ▸ hu)
      simp [hu,pointFn,hn]
    · simp [hu]

theorem OnLayer.kills (h : OnLayer Q r l)
    (hk : ∀ B ∈ F, r < B.card → l (belowFn B) = 0) :
    KillsLarger F r (readRule F r l) := by
  intro B hb hlt
  exact (h.restrict_eq (G := shadow r F) (fun X => X ⊆ B)
    (fun X _ hc hxb => mem_shadow.mpr ⟨hc, B, hb, hxb⟩)).trans (hk B hb hlt)

theorem cond_for_pattern (hp : P ⊆ E) (X : Finset α) :
    P ⊆ X ∧ Disjoint (E \ P) X ↔ E ∩ X = P := by
  constructor
  · rintro ⟨hpx, hd⟩
    refine Subset.antisymm ?_ (subset_inter hp hpx)
    intro i hi
    by_contra hn
    exact disjoint_left.mp hd (mem_sdiff.mpr ⟨(mem_inter.mp hi).1,hn⟩) (mem_inter.mp hi).2
  · intro he
    refine ⟨he ▸ inter_subset_right, disjoint_left.mpr ?_⟩
    intro i hi hx
    exact (mem_sdiff.mp hi).2 (he ▸ mem_inter.mpr ⟨(mem_sdiff.mp hi).1,hx⟩)

theorem OnLayer.cell_eq (h : OnLayer Q r l) (hp : P ⊆ E)
    (hs : ∀ X ⊆ Q, X.card = r → E ∩ X = P → X ∈ shadow r F) :
    cell (readRule F r l) P (E \ P) = l (CellFn E P) := by
  have h1 := h.restrict_eq (G := shadow r F) (fun X => E ∩ X = P) hs
  unfold cell readRule
  refine Eq.trans ?_ h1
  exact sum_congr rfl fun X _ => if_congr (cond_for_pattern hp X.val) rfl rfl

variable [Fintype α]

theorem Middle.all_patterns (h : Middle d (d+1) F Q) (hq : 2*(d+1) ≤ Q.card)
    (he : E ∈ shadow (d+1) F) (hne : E ∉ F) (hm : Missing d F E P)
    (hr : R ⊆ Q) (hc : R.card = d+1) (hpat : E ∩ R = P) :
    R ∈ shadow (d+1) F := by
  obtain ⟨_, A, ha, hea⟩ := mem_shadow.mp he
  obtain ⟨l, hl⟩ := pair_rule (hea.trans (h.supp _ ha)) hr hm.size hc hq
  have hkill : KillsLarger F (d+1) (readRule F (d+1) l) :=
    hl.layer.kills fun B hb hlt => hl.kills B (Nat.lt_succ_of_le (h.upper B hb hlt))
  have heq := h.missing_equation hkill he hne hm
  by_contra hn
  have hz : cell (readRule F (d+1) l) P (E \ P) = 0 := by
    refine sum_eq_zero ?_
    intro U _
    by_cases hu : P ⊆ U.val ∧ Disjoint (E \ P) U.val
    · rw [if_pos hu]
      obtain ⟨hcu, B, hb, hub⟩ := mem_shadow.mp U.property
      have hneq : U.val ≠ R := fun h' => hn (h' ▸ U.property)
      have hy := (cond_for_pattern hm.sub U.val).mp hu
      exact hl.unique _ (hub.trans (h.supp _ hb)) hcu (hy.trans hpat.symm) hneq
    · exact if_neg hu
  rw [hz, show readRule F (d+1) l ⟨E,he⟩ = 1 from hl.start, mul_one] at heq
  exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) heq.symm

theorem Middle.transfer (h : Middle d (d+1) F Q) (hq : 2*(d+1) ≤ Q.card)
    (he : E ∈ shadow (d+1) F) (hne : E ∉ F) (hm : Missing d F E P)
    (hl : OnLayer Q (d+1) l) (hk : ∀ B ∈ F, d+1 < B.card → l (belowFn B) = 0) :
    l (CellFn E P) = (-1 : ℚ) ^ (E \ P).card * l (pointFn E) := by
  have h1 := hl.cell_eq (F := F) hm.sub
    (fun _ hr hc hh => h.all_patterns hq he hne hm hr hc hh)
  rw [← h1]
  exact h.missing_equation (hl.kills hk) he hne hm

end VCShadow
