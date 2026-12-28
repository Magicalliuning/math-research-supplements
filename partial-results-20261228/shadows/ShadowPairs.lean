import ShadowMoments
import Mathlib.Tactic.Abel

/-!
# Alternating sums on disjoint pairs

There is a signed sum on the r-subsets of Q supported on a transversal
cube through E and R. It kills every upper test missing fewer than r
points. Among its terms, only R has the trace E ∩ R on E.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α]

abbrev SumRule (α : Type*) := (Finset α → ℚ) →ₗ[ℚ] ℚ

def pointFn (E X : Finset α) : ℚ := if X = E then 1 else 0

def belowFn (B X : Finset α) : ℚ := if X ⊆ B then 1 else 0

def CellFn (E P X : Finset α) : ℚ := if E ∩ X = P then 1 else 0

def OnLayer (Q : Finset α) (r : ℕ) (l : SumRule α) : Prop :=
  ∀ f : Finset α → ℚ, (∀ X ⊆ Q, X.card = r → f X = 0) → l f = 0

omit [DecidableEq α] in
theorem OnLayer.congr {l : SumRule α} {Q : Finset α} {r : ℕ} (h : OnLayer Q r l)
    {f g : Finset α → ℚ} (he : ∀ X ⊆ Q, X.card = r → f X = g X) : l f = l g := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact h _ (fun X hx hc => sub_eq_zero.mpr (he X hx hc))

def differenceRule (l : SumRule α) (i j : α) : SumRule α where
  toFun f := l (fun X => f (insert i X) - f (insert j X))
  map_add' f g := by
    rw [← map_add]
    apply congrArg l
    funext X
    simp only [Pi.add_apply]
    abel
  map_smul' c f := by
    rw [RingHom.id_apply, ← map_smul]
    apply congrArg l
    funext X
    simp only [Pi.smul_apply, smul_sub]

variable {Q E R : Finset α} {r : ℕ} {i j : α}

structure PairRule (Q E R : Finset α) (r : ℕ) (l : SumRule α) : Prop where
  layer : OnLayer Q r l
  start : l (pointFn E) = 1
  unique : ∀ X ⊆ Q, X.card = r → E ∩ X = E ∩ R → X ≠ R → l (pointFn X) = 0
  kills : ∀ B : Finset α, (Q \ B).card < r → l (belowFn B) = 0

theorem choose_pair (he : E ⊆ Q) (hr : R ⊆ Q)
    (hc : E.card = r+1) (hrc : R.card = r+1) (hq : 2*(r+1) ≤ Q.card)
    (hi : i ∈ E) :
    ∃ j ∈ Q, j ∉ E ∧ (i ∈ R ↔ j ∉ R) := by
  by_cases hir : i ∈ R
  · have hp := card_pos.mpr (show (E ∩ R).Nonempty from ⟨i,mem_inter.mpr ⟨hi,hir⟩⟩)
    have hsum := card_union_add_card_inter E R
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (Q \ (E ∪ R)).card by
      rw [card_sdiff_of_subset (union_subset he hr)]; omega)
    obtain ⟨hjq,hjn⟩ := mem_sdiff.mp hj
    exact ⟨j,hjq,fun h => hjn (mem_union_left _ h),
      iff_of_true hir (fun h => hjn (mem_union_right _ h))⟩
  · have hn : ¬ R ⊆ E := by
      intro h
      have eq := eq_of_subset_of_card_le h (by omega)
      exact hir (eq.symm ▸ hi)
    obtain ⟨j,hj⟩ := sdiff_nonempty.mpr hn
    obtain ⟨hjr,hje⟩ := mem_sdiff.mp hj
    exact ⟨j,hr hjr,hje,iff_of_false hir (not_not.mpr hjr)⟩

theorem pair_rule (he : E ⊆ Q) (hr : R ⊆ Q) (hc : E.card = r) (hrc : R.card = r)
    (hq : 2*r ≤ Q.card) : ∃ l : SumRule α, PairRule Q E R r l := by
  induction r generalizing Q E R with
  | zero =>
    have he0 := card_eq_zero.mp hc
    have hr0 := card_eq_zero.mp hrc
    subst E R
    refine ⟨LinearMap.proj ∅, ?_, ?_, ?_, ?_⟩
    · intro f hf
      exact hf ∅ (empty_subset Q) rfl
    · change pointFn (∅ : Finset α) ∅ = 1
      simp [pointFn]
    · intro X _ hx _ hn
      exact (hn (card_eq_zero.mp hx)).elim
    · intro B hb
      omega
  | succ r ih =>
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < E.card by omega)
    obtain ⟨j, hj, hjn, hxor⟩ := choose_pair he hr hc hrc hq hi
    have hne : i ≠ j := fun h => hjn (h ▸ hi)
    let Q' := (Q.erase i).erase j
    let E' := E.erase i
    let R' := (R.erase i).erase j
    have hcQ : Q'.card = Q.card - 2 := by
      unfold Q'
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hj⟩), card_erase_of_mem (he hi)]
      omega
    have hsE : E' ⊆ Q' := subset_erase.mpr
      ⟨erase_subset_erase i he, fun hj' => hjn (mem_erase.mp hj').2⟩
    have hcE : E'.card = r := by unfold E'; rw [card_erase_of_mem hi]; omega
    have hsR : R' ⊆ Q' := erase_subset_erase j (erase_subset_erase i hr)
    have hcR : R'.card = r := by
      unfold R'
      by_cases hir : i ∈ R
      · rw [erase_eq_of_notMem (fun hj' => (hxor.mp hir) (mem_erase.mp hj').2),
          card_erase_of_mem hir]
        omega
      · have hjr : j ∈ R := by_contra (fun h => hir (hxor.mpr h))
        rw [erase_eq_of_notMem hir, card_erase_of_mem hjr]
        omega
    obtain ⟨l, hl⟩ := ih hsE hsR hcE hcR (by omega)
    have hx (X : Finset α) (hX : X ⊆ Q') :
        X ⊆ Q ∧ i ∉ X ∧ j ∉ X := by
      refine ⟨hX.trans ((erase_subset _ _).trans (erase_subset _ _)), ?_, ?_⟩
      · exact fun h => (mem_erase.mp (mem_erase.mp (hX h)).2).1 rfl
      · exact fun h => (mem_erase.mp (hX h)).1 rfl
    refine ⟨differenceRule l i j, ?_, ?_, ?_, ?_⟩
    · intro f hf
      apply hl.layer
      intro X hX hcx
      obtain ⟨hs,hin,hjn'⟩ := hx _ hX
      rw [hf (insert i X) (insert_subset_iff.mpr ⟨he hi,hs⟩)
        (by rw [card_insert_of_notMem hin,hcx]),
        hf (insert j X) (insert_subset_iff.mpr ⟨hj,hs⟩)
        (by rw [card_insert_of_notMem hjn',hcx]), sub_zero]
    · change l (fun X => pointFn E (insert i X) - pointFn E (insert j X)) = 1
      refine (hl.layer.congr (g := pointFn E') ?_).trans hl.start
      intro X hX _
      obtain ⟨_, hin, _⟩ := hx _ hX
      have hje : insert j X ≠ E := fun heq => hjn (heq ▸ mem_insert_self _ _)
      have hie : insert i X = E ↔ X = E' := by
        constructor
        · intro hh
          unfold E'
          rw [← hh, erase_insert hin]
        · intro hh
          rw [hh]
          exact insert_erase hi
      simp [pointFn,hie,hje]
    · intro W hw hwc hwtr hwr
      let W' := (W.erase i).erase j
      have hiw : i ∈ W ↔ i ∈ R := by
        have h1 := Finset.ext_iff.mp hwtr i
        simpa [hi] using h1
      by_cases hpair : i ∈ W ↔ j ∉ W
      · have hsw : W' ⊆ Q' := erase_subset_erase j (erase_subset_erase i hw)
        have hcw : W'.card = r := by
          unfold W'
          by_cases hiw' : i ∈ W
          · rw [erase_eq_of_notMem (fun hj' => (hpair.mp hiw') (mem_erase.mp hj').2),
              card_erase_of_mem hiw']
            omega
          · have hjw : j ∈ W := by_contra (fun h => hiw' (hpair.mpr h))
            rw [erase_eq_of_notMem hiw', card_erase_of_mem hjw]
            omega
        have hetr : E' ∩ W' = E' ∩ R' := by
          ext a
          have ha := Finset.ext_iff.mp hwtr a
          simp only [E', W', R', mem_inter,mem_erase] at *
          tauto
        have hnwr : W' ≠ R' := by
          intro hwr'
          apply hwr
          ext a
          by_cases hai : a = i
          · subst a; exact hiw
          by_cases haj : a = j
          · subst a; tauto
          have ha := Finset.ext_iff.mp hwr' a
          simpa [W',R',hai,haj] using ha
        have hz := hl.unique _ hsw hcw hetr hnwr
        change l (fun X => pointFn W (insert i X) - pointFn W (insert j X)) = 0
        by_cases hiw' : i ∈ W
        · refine (hl.layer.congr (g := pointFn W') ?_).trans hz
          intro X hX _
          obtain ⟨_,hin,_⟩ := hx _ hX
          have hjw := hpair.mp hiw'
          have hxj : insert j X ≠ W := fun eq => hjw (eq ▸ mem_insert_self _ _)
          have hxi : insert i X = W ↔ X = W' := by
            unfold W'
            rw [erase_eq_of_notMem (fun hj' => hjw (mem_erase.mp hj').2)]
            exact ⟨fun eq => by rw [← eq,erase_insert hin],fun eq => by rw [eq,insert_erase hiw']⟩
          simp [pointFn,hxi,hxj]
        · have hjw : j ∈ W := by_contra (fun hh => hiw' (hpair.mpr hh))
          refine (hl.layer.congr (g := -pointFn W') ?_).trans (by rw [map_neg,hz,neg_zero])
          intro X hX _
          obtain ⟨_,_,hjn'⟩ := hx _ hX
          have hxi : insert i X ≠ W := fun eq => hiw' (eq ▸ mem_insert_self _ _)
          have hxj : insert j X = W ↔ X = W' := by
            unfold W'
            rw [erase_eq_of_notMem hiw']
            exact ⟨fun eq => by rw [← eq,erase_insert hjn'],fun eq => by rw [eq,insert_erase hjw]⟩
          simp [pointFn,hxi,hxj]
      · apply hl.layer
        intro X hX _
        obtain ⟨_,hin,hjn'⟩ := hx _ hX
        have hxi : insert i X ≠ W := by
          intro heq
          exact hpair (by rw [← heq]; simp [Ne.symm hne,hjn'])
        have hxj : insert j X ≠ W := by
          intro heq
          exact hpair (by rw [← heq]; simp [hne,hin])
        simp [pointFn,hxi,hxj]
    · intro B hb
      change l (fun X => belowFn B (insert i X) - belowFn B (insert j X)) = 0
      have hsub : Q' \ B ⊆ Q \ B :=
        sdiff_subset_sdiff_left B ((erase_subset _ _).trans (erase_subset _ _))
      have hstep (hmiss : i ∉ B ∨ j ∉ B) : (Q' \ B).card < r := by
        have hlt : Q' \ B ⊂ Q \ B := by
          refine ⟨hsub, ?_⟩
          intro hh
          rcases hmiss with hn | hn
          · exact (hx _ (Subset.rfl : Q' ⊆ Q')).2.1
              (mem_sdiff.mp (hh (mem_sdiff.mpr ⟨he hi,hn⟩))).1
          · exact notMem_erase j _ (mem_sdiff.mp (hh (mem_sdiff.mpr ⟨hj,hn⟩))).1
        have := card_lt_card hlt
        omega
      by_cases hib : i ∈ B <;> by_cases hjb : j ∈ B
      · simp [belowFn,insert_subset_iff,hib,hjb]
        exact map_zero l
      · simp [belowFn,insert_subset_iff,hib,hjb]
        exact hl.kills B (hstep (.inr hjb))
      · simp [belowFn,insert_subset_iff,hib,hjb]
        change l (-belowFn B) = 0
        rw [map_neg, hl.kills B (hstep (.inl hib)), neg_zero]
      · simp [belowFn,insert_subset_iff,hib,hjb]
        exact map_zero l

end VCShadow
