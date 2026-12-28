import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Nat.Choose.Basic

/-!
# Shadows of finite antichains

The ground set can have unused elements. In particular a complete layer need
only occupy its own support. The last result rules out adding any further
member to that layer while preserving the antichain and VC constraints.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α]

def shadow (d : ℕ) (F : Finset (Finset α)) : Finset (Finset α) :=
  F.biUnion (fun A => A.powersetCard d)

def IsAC (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B

def Large (d : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, d + 1 ≤ A.card

def Layer (d : ℕ) (F : Finset (Finset α)) : Prop :=
  ∃ (r : ℕ) (Q : Finset α), d < r ∧ Q.card = r + d ∧ F = Q.powersetCard r

/-- Zhao and Ge, Conjecture 4.1, arXiv:2611.24505v1, p. 7. -/
def Conjecture : Prop :=
  ∀ (n d : ℕ), 1 ≤ d → ∀ (F : Finset (Finset (Fin n))),
    F.Nonempty → IsAC F → F.vcDim ≤ d → Large d F →
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F)

variable {d r : ℕ} {F G : Finset (Finset α)} {Q S : Finset α}

theorem mem_shadow : S ∈ shadow d F ↔ S.card = d ∧ ∃ A ∈ F, S ⊆ A := by
  simp only [shadow, mem_biUnion, mem_powersetCard]
  constructor
  · rintro ⟨A, hA, hsub, hcard⟩
    exact ⟨hcard, A, hA, hsub⟩
  · rintro ⟨hcard, A, hA, hsub⟩
    exact ⟨A, hA, hsub, hcard⟩

theorem shadow_mono (h : F ⊆ G) : shadow d F ⊆ shadow d G := by
  intro S hS
  obtain ⟨hc, A, ha, hs⟩ := mem_shadow.mp hS
  exact mem_shadow.mpr ⟨hc, A, h ha, hs⟩

theorem vc_iff : F.vcDim ≤ d ↔ ∀ T, F.Shatters T → T.card ≤ d := by
  constructor
  · exact fun h _ ht => ht.card_le_vcDim.trans h
  · intro h
    exact Finset.sup_le fun T ht => h T (mem_shatterer.mp ht)

theorem layer_shadow (hdr : d ≤ r) (hrq : r ≤ Q.card) :
    shadow d (Q.powersetCard r) = Q.powersetCard d := by
  ext T
  rw [mem_shadow, mem_powersetCard]
  constructor
  · rintro ⟨ht, A, ha, hta⟩
    exact ⟨hta.trans (mem_powersetCard.mp ha).1, ht⟩
  · rintro ⟨htq, ht⟩
    obtain ⟨A, hta, haq, ha⟩ := exists_subsuperset_card_eq htq (ht ▸ hdr) hrq
    exact ⟨ht, A, mem_powersetCard.mpr ⟨haq, ha⟩, hta⟩

theorem layer_eq_card (h : Layer d F) : F.card = (shadow d F).card := by
  obtain ⟨r, Q, hr, hq, rfl⟩ := h
  rw [layer_shadow hr.le (by omega), card_powersetCard, card_powersetCard, hq]
  exact Nat.choose_symm_add

theorem layer_admissible (h : Layer d F) :
    F.Nonempty ∧ IsAC F ∧ F.vcDim ≤ d ∧ Large d F := by
  obtain ⟨r, Q, hr, hq, rfl⟩ := h
  refine ⟨?_, ?_, vc_iff.mpr ?_, ?_⟩
  · obtain ⟨A, _, ha, hc⟩ := exists_subsuperset_card_eq
      (empty_subset Q) (n := r) (by simp) (by omega)
    exact ⟨A, mem_powersetCard.mpr ⟨ha, hc⟩⟩
  · intro A ha B hb h
    exact eq_of_subset_of_card_le h (by
      rw [(mem_powersetCard.mp ha).2, (mem_powersetCard.mp hb).2])
  · intro T ht
    obtain ⟨A, ha, hta⟩ := ht.exists_superset
    obtain ⟨B, hb, htb⟩ := ht (empty_subset T)
    have hsub : T ⊆ Q \ B :=
      subset_sdiff.mpr ⟨hta.trans (mem_powersetCard.mp ha).1,
        disjoint_iff_inter_eq_empty.mpr htb⟩
    have hc := card_le_card hsub
    rw [card_sdiff_of_subset (mem_powersetCard.mp hb).1, (mem_powersetCard.mp hb).2,
      hq] at hc
    omega
  · intro A ha
    rw [(mem_powersetCard.mp ha).2]
    omega

/-- A complete layer realizes every nonempty trace on a (d+1)-subset. -/
theorem layer_nonempty_trace (hr : d < r) (hq : Q.card = r + d)
    (hs : S ⊆ Q) (hc : S.card = d + 1) {T : Finset α} (ht : T ⊆ S)
    (htn : T.Nonempty) :
    ∃ A ∈ Q.powersetCard r, S ∩ A = T := by
  have htpos := card_pos.mpr htn
  have htle := card_le_card ht
  have hbig : r ≤ (T ∪ (Q \ S)).card := by
    have hdis : Disjoint T (Q \ S) := by
      exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (ht hi)
    rw [card_union_of_disjoint hdis, card_sdiff_of_subset hs]
    omega
  obtain ⟨A, hta, hau, har⟩ := exists_subsuperset_card_eq
    (subset_union_left (s₂ := Q \ S) (s₁ := T)) (by omega : T.card ≤ r) hbig
  have haq : A ⊆ Q := hau.trans (union_subset (ht.trans hs) sdiff_subset)
  refine ⟨A, mem_powersetCard.mpr ⟨haq, har⟩, Subset.antisymm ?_ ?_⟩
  · intro i hi
    obtain ⟨his, hia⟩ := mem_inter.mp hi
    rcases mem_union.mp (hau hia) with hit | hiq
    · exact hit
    · exact False.elim ((mem_sdiff.mp hiq).2 his)
  · exact subset_inter ht hta

/-- If an admissible family already contains a full layer on Q, it equals it. -/
theorem eq_of_layer_subset (hac : IsAC F) (hvc : F.vcDim ≤ d)
    (hr : d < r) (hq : Q.card = r + d) (hl : Q.powersetCard r ⊆ F) :
    F = Q.powersetCard r := by
  refine Subset.antisymm ?_ hl
  intro A ha
  by_cases h : r ≤ (Q ∩ A).card
  · obtain ⟨B, _, hb, hbc⟩ := exists_subsuperset_card_eq
      (empty_subset (Q ∩ A)) (n := r) (by simp) h
    have hbL : B ∈ Q.powersetCard r :=
      mem_powersetCard.mpr ⟨hb.trans inter_subset_left, hbc⟩
    have hba := hac B (hl hbL) A ha (hb.trans inter_subset_right)
    exact hba ▸ hbL
  · have hav := card_sdiff_add_card_inter Q A
    obtain ⟨S, _, hs, hc⟩ := exists_subsuperset_card_eq
      (empty_subset (Q \ A)) (n := d + 1) (by simp) (by omega)
    have hsh : F.Shatters S := by
      intro T ht
      rcases T.eq_empty_or_nonempty with he | htne
      · exact ⟨A, ha, (disjoint_iff_inter_eq_empty.mp (subset_sdiff.mp hs).2).trans he.symm⟩
      · obtain ⟨B, hb, htB⟩ := layer_nonempty_trace hr hq (hs.trans sdiff_subset) hc ht htne
        exact ⟨B, hl hb, htB⟩
    have := hsh.card_le_vcDim
    omega

end VCShadow
