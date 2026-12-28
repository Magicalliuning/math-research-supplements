import ShadowPropagation
import ShadowLinkRigidity

/-!
# A separating sum supported on complements of one complete layer

For E contained in C of codimension d, omit a point i of E and take the
dual d-row of the complementary layer there. The resulting signed sum
on the middle layer is nonzero at E, kills all proper traces on E and
kills the upper tests that do not contain C.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
variable {Q C E P B U : Finset α} {d s : ℕ}

def complementRule (Q : Finset α) (μ : F → ℚ) : SumRule α where
  toFun f := ∑ A : F, μ A * f (Q \ A.val)
  map_add' f g := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' a f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun A _ => mul_left_comm _ _ _

theorem complementRule_layer {μ : F → ℚ} (hs : ∀ A ∈ F, A ⊆ Q)
    (hr : ∀ A ∈ F, A.card = s) (hq : Q.card = s + (d+1)) :
    OnLayer Q (d+1) (complementRule Q μ) := by
  intro f hf
  change ∑ A : F, μ A * f (Q \ A.val) = 0
  refine sum_eq_zero ?_
  intro A _
  have hqA : (Q \ A.val).card = d+1 := by
    rw [card_sdiff_of_subset (hs _ A.property), hr _ A.property]
    omega
  rw [hf _ sdiff_subset hqA, mul_zero]

theorem complementRule_below (Q B : Finset α) (μ : F → ℚ) :
    complementRule Q μ (belowFn B) = moment μ (Q \ B) := by
  change (∑ A : F, μ A * belowFn B (Q \ A.val)) = _
  unfold moment
  refine sum_congr rfl ?_
  intro A _
  have he : Q \ A.val ⊆ B ↔ Q \ B ⊆ A.val := by
    constructor
    · intro h i hi
      by_contra hn
      exact (mem_sdiff.mp hi).2 (h (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,hn⟩))
    · intro h i hi
      by_contra hn
      exact (mem_sdiff.mp hi).2 (h (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,hn⟩))
  by_cases hh : Q \ B ⊆ A.val <;> simp [belowFn, he, hh]

theorem complementRule_pattern (μ : F → ℚ) (he : E ⊆ Q) (hp : P ⊆ E) :
    complementRule Q μ (CellFn E P) = cell μ (E \ P) P := by
  change (∑ A : F, μ A * CellFn E P (Q \ A.val)) = _
  unfold cell
  refine sum_congr rfl ?_
  intro A _
  have heq : E ∩ (Q \ A.val) = P ↔ E \ P ⊆ A.val ∧ Disjoint P A.val := by
    constructor
    · intro h
      constructor
      · intro i hi
        by_contra hn
        have hie := (mem_sdiff.mp hi).1
        exact (mem_sdiff.mp hi).2
          (h ▸ mem_inter.mpr ⟨hie,mem_sdiff.mpr ⟨he hie,hn⟩⟩)
      · rw [← h]
        exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (mem_inter.mp hi).2).2 hj
    · rintro ⟨hh,hd⟩
      ext i
      constructor
      · intro hi
        by_contra hn
        exact (mem_sdiff.mp (mem_inter.mp hi).2).2 (hh (mem_sdiff.mpr ⟨(mem_inter.mp hi).1,hn⟩))
      · intro hi
        exact mem_inter.mpr ⟨hp hi,mem_sdiff.mpr ⟨he (hp hi),disjoint_left.mp hd hi⟩⟩
  by_cases hy : E \ P ⊆ A.val ∧ Disjoint P A.val <;> simp [CellFn,heq,hy]

variable [Fintype α]

theorem layer_dual (hd : 1 ≤ d) (hs : d < s) (hw : U.card = s+d)
    {D : Finset α} (hdu : D ⊆ U) (hdc : D.card = d) :
    ∃ μ : U.powersetCard s → ℚ, Dual d (U.powersetCard s) D μ ∧
      Balanced d (U.powersetCard s) (fun _ => 1) (s : ℚ) ∧ moment μ ∅ ≠ 0 := by
  have hl : Layer d (U.powersetCard s) := ⟨s,U,hs,hw,rfl⟩
  obtain ⟨_,ha,hv,hm⟩ := layer_admissible hl
  have hb : Balanced d (U.powersetCard s) (fun _ => 1) (s : ℚ) := by
    refine ⟨hm,fun _ => zero_lt_one,?_⟩
    intro A hA
    simp [(mem_powersetCard.mp hA).2]
  have hsur : Function.Surjective (incidence d (U.powersetCard s)) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := incidence d (U.powersetCard s)) ?_).mp
      (link_incidence_injective hd ha hv hm (link_equations_of_weight hm _ _ hb.pos hb.total))
    simpa only [Module.finrank_pi, Fintype.card_coe] using layer_eq_card hl
  have hD : D ∈ shadow d (U.powersetCard s) := by
    rw [layer_shadow hs.le (by omega)]
    exact mem_powersetCard.mpr ⟨hdu,hdc⟩
  obtain ⟨μ,hμ⟩ := of_incidence_surjective hsur ⟨D,hD⟩
  have hsd := (link_equations_of_weight hm _ _ hb.pos hb.total).supported hμ
  refine ⟨μ,hμ,hb,?_⟩
  intro hz
  have hon := hμ.one
  rw [hsd.on_supersets ha hv Subset.rfl,hz,mul_zero] at hon
  exact zero_ne_one hon

theorem separation (hd : 1 ≤ d) (hq : 2 * (d+1) ≤ Q.card) (he : E ⊆ C)
    (hc : C ⊆ Q) (hcc : (Q \ C).card = d) (hec : E.card = d+1) :
    ∃ l : SumRule α, OnLayer Q (d+1) l ∧ l (pointFn E) ≠ 0 ∧
      (∀ P ⊂ E, l (CellFn E P) = 0) ∧
      (∀ B : Finset α, (Q \ B).card ≤ d → ¬C ⊆ B → l (belowFn B) = 0) := by
  let s := Q.card - (d+1)
  let D := Q \ C
  have hs : d < s := by unfold s; omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < E.card by omega)
  let W := Q.erase i
  have hiq := hc (he hi)
  have hw : W.card = s+d := by unfold W s; rw [card_erase_of_mem hiq]; omega
  have hdu : D ⊆ W := subset_erase.mpr
    ⟨sdiff_subset,fun hiD => (mem_sdiff.mp hiD).2 (he hi)⟩
  obtain ⟨μ,hμ,hb,htotal⟩ := layer_dual hd hs hw hdu hcc
  have hsupp (A : Finset α) (hA : A ∈ W.powersetCard s) : A ⊆ Q :=
    (mem_powersetCard.mp hA).1.trans (erase_subset _ _)
  have hrank (A : Finset α) (hA : A ∈ W.powersetCard s) : A.card = s :=
    (mem_powersetCard.mp hA).2
  have hl := complementRule_layer (μ := μ) hsupp hrank (d := d) (by unfold s; omega)
  have hzero (U : Finset α) (hu : U ⊆ E) (hne : U.Nonempty) : moment μ U = 0 := by
    by_cases hut : U = E
    · subst U
      exact sum_eq_zero fun A _ => if_neg fun hea =>
        notMem_erase i Q ((mem_powersetCard.mp A.property).1 (hea hi))
    · have hlt := card_lt_card (show U ⊂ E from
        ⟨hu,fun heu => hut (Subset.antisymm hu heu)⟩)
      apply hμ.off hb (by omega)
      obtain ⟨j,hj⟩ := hne
      exact fun hud => (mem_sdiff.mp (hud hj)).2 (he (hu hj))
  have hpt : complementRule Q μ (pointFn E) = moment μ ∅ := by
    have hcon : complementRule Q μ (pointFn E) = complementRule Q μ (CellFn E E) := by
      apply hl.congr
      intro X _ hx
      have heq : E ∩ X = E ↔ X = E := by
        rw [inter_eq_left]
        exact ⟨fun h => (eq_of_subset_of_card_le h (by omega)).symm,
          fun h => h.symm ▸ Subset.rfl⟩
      simp [pointFn,CellFn,heq]
    rw [hcon, complementRule_pattern μ (he.trans hc) Subset.rfl, sdiff_self]
    have he' : cell μ ∅ E = cell μ ∅ (E.erase i) := by
      have heI := cell_insert μ ∅ (E.erase i) i
      rw [insert_erase hi] at heI
      rw [heI]
      have hz : cell μ (insert i ∅) (E.erase i) = 0 := by
        refine sum_eq_zero ?_
        intro A _
        exact if_neg fun hh => notMem_erase i Q
          ((mem_powersetCard.mp A.property).1 (hh.1 (mem_insert_self _ _)))
      rw [hz, sub_zero]
    have hdis : Disjoint (E.erase i) D :=
      disjoint_left.mpr fun _ hj hk => (mem_sdiff.mp hk).2 (he (mem_erase.mp hj).2)
    change cell μ ∅ E = moment μ ∅
    rw [he', hμ.restrict_cell hb (by simp) (by
      rw [empty_union,card_erase_of_mem hi];omega), disjoint_iff_inter_eq_empty.mp hdis]
    simp [cell,moment]
  refine ⟨complementRule Q μ,hl,hpt ▸ htotal,?_,?_⟩
  · intro P hp
    rw [complementRule_pattern μ (he.trans hc) hp.1]
    have hd' : Disjoint (E \ P) P := disjoint_sdiff.symm
    have hnn := sdiff_nonempty.mpr hp.2
    rw [cell_formula_between μ _ _ hd' (by
      rw [sdiff_union_of_subset hp.1]
      exact fun U hpU hue _ => hzero U hue (hnn.mono hpU)),
      sdiff_union_of_subset hp.1,hzero E Subset.rfl ⟨i,hi⟩,mul_zero]
  · intro B hb' hnot
    rw [complementRule_below]
    apply hμ.off hb hb'
    intro hsub
    apply hnot
    intro j hj
    by_contra hn
    exact (mem_sdiff.mp (hsub (mem_sdiff.mpr ⟨hc hj,hn⟩))).2 hj

theorem Middle.above (h : Middle d (d+1) F Q) (hd : 1 ≤ d)
    (hq : 2*(d+1) ≤ Q.card) (hy : E ∈ shadow (d+1) F) (hn : E ∉ F)
    (he : E ⊆ C) (hc : C ⊆ Q) (hcc : (Q \ C).card = d) : InHull F C := by
  by_contra hnot
  obtain ⟨l, hl, hpt, hkill, hbelow⟩ :=
    separation hd hq he hc hcc (mem_shadow.mp hy).1
  obtain ⟨P,hp⟩ := exists_missing h.vc (mem_shadow.mp hy).1
  have hprop : P ⊂ E := by
    obtain ⟨_,A,ha,hea⟩ := mem_shadow.mp hy
    exact ⟨hp.sub,fun hep =>
      hp.absent A ha ((inter_eq_left.mpr hea).trans (Subset.antisymm hep hp.sub))⟩
  have htest (B : Finset α) (hb : B ∈ F) (hlt : d+1 < B.card) :
      l (belowFn B) = 0 :=
    hbelow B (h.upper B hb hlt) (fun hcb => hnot ⟨B,hb,hcb⟩)
  have eq := h.transfer hq hy hn hp hl htest
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hpt
    (eq.symm.trans (hkill P hprop))

end VCShadow
