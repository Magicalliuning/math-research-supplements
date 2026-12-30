import ShadowSupport

/-!
# Recovering a complete layer on its own support

For a d-face T inside the core, the complement of T in that core is
the unique member disjoint from T. The resulting one-point exchanges
generate every d-subset of the core.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
variable {d : ℕ} {T A S : Finset α} {w : α → ℚ} {c : ℚ}
variable {μ : F → ℚ} {z : α}

def extensions (T : Finset α) (μ : F → ℚ) : Finset α :=
  (univ \ T).filter (fun z => moment μ (insert z T) ≠ 0)

theorem Extremal.extension_empty (h : Extremal d F w c)
    (ht : Dual d F T μ) (htq : T ⊆ core d F) (hz : z ∈ extensions T μ) :
    insert z T ∈ shadow (d+1) F ∧ Missing d F (insert z T) ∅ := by
  obtain ⟨hz', hm⟩ := mem_filter.mp hz
  have hcard : (insert z T).card = d+1 := by
    rw [card_insert_of_notMem (mem_sdiff.mp hz').2, ht.size]
  have hf := mem_shadow.mpr ⟨hcard, hull_of_nonzero hm⟩
  obtain ⟨B, hb⟩ := exists_missing h.vc hcard
  have hbt := (ht.missing_iff h.toBalanced hb).mp hm
  have hdis := h.core_avoids_missing hf hb
  have heq : B = ∅ := by
    rw [← subset_empty]
    intro i hi
    exact (disjoint_left.mp hdis (htq (hbt hi)) hi).elim
  rw [heq] at hb
  exact ⟨hf, hb⟩

theorem Extremal.extensions_total (h : Extremal d F w c)
    (ht : Dual d F T μ) (htq : T ⊆ core d F) :
    ∑ z ∈ extensions T μ, w z = c := by
  have hp := h.toBalanced.gap (S := T) (mem_shadow.mp ht.face).2 ht.size.le
  have he := h.toBalanced.moment_sum μ T
  rw [ht.one, mul_one] at he
  have hs : extensions T μ ⊆ univ \ T := filter_subset _ _
  rw [← sum_subset hs (f := fun i => w i * moment μ (insert i T)) (by
        intro i hi hn
        have hz : moment μ (insert i T) = 0 :=
          by_contra fun hne => hn (mem_filter.mpr ⟨hi, hne⟩)
        rw [hz, mul_zero])] at he
  apply mul_right_cancel₀ hp.ne'
  calc
    _ = ∑ z ∈ extensions T μ, w z * (c - ∑ i ∈ T, w i) := sum_mul _ _ _
    _ = ∑ z ∈ extensions T μ, c * (w z * moment μ (insert z T)) := by
      refine sum_congr rfl ?_
      intro z hz
      have hm := (h.extension_empty ht htq hz).2
      have hv := ht.facet_value h.toBalanced hm (empty_subset _) (subset_insert _ _)
      rw [sum_empty, sub_zero] at hv
      rw [← hv, mul_left_comm]
    _ = _ := by rw [← mul_sum, ← he]

theorem Extremal.disjoint_exact (h : Extremal d F w c)
    (ht : Dual d F T μ) (htq : T ⊆ core d F)
    (ha : A ∈ F) (hd : Disjoint T A) : extensions T μ = A := by
  have hs : extensions T μ ⊆ A := by
    intro z hz
    have hm := (h.extension_empty ht htq hz).2
    by_contra hza
    exact hm.absent A ha (disjoint_iff_inter_eq_empty.mp
      (disjoint_insert_left.mpr ⟨hza, hd⟩))
  refine Subset.antisymm hs ?_
  by_contra hn
  have hp := sum_pos (s := A \ extensions T μ) (f := w)
    (fun i _ => h.pos i) (sdiff_nonempty.mpr hn)
  have he := sum_sdiff (f := w) hs
  rw [h.total _ ha, h.extensions_total ht htq] at he
  exact hp.ne' (add_right_cancel (he.trans (zero_add c).symm))

theorem Extremal.extensions_eq (h : Extremal d F w c)
    (ht : Dual d F T μ) (htq : T ⊆ core d F) :
    extensions T μ = core d F \ T := by
  ext z
  constructor
  · intro hz
    obtain ⟨he, hm⟩ := h.extension_empty ht htq hz
    exact mem_sdiff.mpr ⟨core_sub he hm (mem_insert_self _ _),
      (mem_sdiff.mp (mem_filter.mp hz).1).2⟩
  · intro hz
    obtain ⟨hzq, hzt⟩ := mem_sdiff.mp hz
    obtain ⟨A, ha, hza, hd⟩ := h.disjoint_witness ht.face hzq hzt
    rw [h.disjoint_exact ht htq ha hd]
    exact hza

theorem Extremal.complement_member (h : Extremal d F w c)
    (ht : T ∈ shadow d F) (htq : T ⊆ core d F) : core d F \ T ∈ F := by
  obtain ⟨μ, hμ⟩ := h.dual ht
  obtain ⟨z, hz, _, B, hb, hm⟩ := h.extension ht
  have hext : z ∈ extensions T μ :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hz⟩, (hμ.missing_iff h.toBalanced hm).mpr hb⟩
  have heq := h.extensions_eq hμ htq
  obtain ⟨A, ha, _, hd⟩ := h.disjoint_witness ht (mem_sdiff.mp (heq ▸ hext)).1 hz
  rwa [← heq, h.disjoint_exact hμ htq ha hd]

theorem Extremal.core_face (h : Extremal d F w c) (hne : F.Nonempty) :
    ∃ T ∈ shadow d F, T ⊆ core d F := by
  obtain ⟨A, ha⟩ := hne
  obtain ⟨E, _, hea, he⟩ :=
    exists_subsuperset_card_eq (empty_subset A) (by simp) (h.large A ha)
  have hf := mem_shadow.mpr ⟨he, A, ha, hea⟩
  obtain ⟨B, hb⟩ := exists_missing h.vc he
  obtain ⟨Y, hy, hm⟩ := h.reduce_missing hf hb (empty_subset _)
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < Y.card by rw [hm.size]; omega)
  exact ⟨_, subface hy hi, (erase_subset i Y).trans (core_sub hy hm)⟩

theorem Extremal.covers_core (h : Extremal d F w c) (hne : F.Nonempty)
    (hs : S ⊆ core d F) (hc : S.card ≤ d) :
    ∃ T ∈ shadow d F, T ⊆ core d F ∧ S ⊆ T := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨T, ht, htq⟩ := h.core_face hne
    exact ⟨T, ht, htq, empty_subset _⟩
  | @insert x S hx ih =>
    obtain ⟨hxq, hsq⟩ := insert_subset_iff.mp hs
    rw [card_insert_of_notMem hx] at hc
    obtain ⟨T, ht, htq, hst⟩ := ih hsq (by omega)
    by_cases hxt : x ∈ T
    · exact ⟨T, ht, htq, insert_subset_iff.mpr ⟨hxt, hst⟩⟩
    obtain ⟨μ, hμ⟩ := h.dual ht
    have hxe : x ∈ extensions T μ := by
      rw [h.extensions_eq hμ htq]
      exact mem_sdiff.mpr ⟨hxq, hxt⟩
    have he := (h.extension_empty hμ htq hxe).1
    have hnt : ¬ T ⊆ S := by
      intro hts
      have ht' := card_le_card hts
      rw [hμ.size] at ht'
      omega
    obtain ⟨y, hy⟩ := sdiff_nonempty.mpr hnt
    obtain ⟨hyt, hys⟩ := mem_sdiff.mp hy
    refine ⟨_, subface he (mem_insert_of_mem hyt),
      (erase_subset _ _).trans (insert_subset_iff.mpr ⟨hxq, htq⟩), ?_⟩
    refine subset_erase.mpr ⟨insert_subset_insert x hst, ?_⟩
    intro hyx
    rcases mem_insert.mp hyx with hxy | hys'
    · exact hxt (hxy ▸ hyt)
    · exact hys hys'

theorem Extremal.layer (h : Extremal d F w c) (hne : F.Nonempty) :
    Layer d F := by
  let Q := core d F
  let r := Q.card - d
  obtain ⟨T, ht, htq⟩ := h.core_face hne
  have htc := (mem_shadow.mp ht).1
  have hle : d ≤ Q.card := htc ▸ card_le_card htq
  have hq : Q.card = r + d := (Nat.sub_add_cancel hle).symm
  have hr : d < r := by
    have hl := h.large _ (h.complement_member ht htq)
    rw [card_sdiff_of_subset htq, htc] at hl
    exact hl
  refine ⟨r, Q, hr, hq, eq_of_layer_subset h.ac h.vc hr hq ?_⟩
  intro A ha
  obtain ⟨haq, hac⟩ := mem_powersetCard.mp ha
  have hqc : (Q \ A).card = d := by rw [card_sdiff_of_subset haq, hac]; omega
  obtain ⟨U, hu, huq, hqu⟩ := h.covers_core hne (S := Q \ A) sdiff_subset hqc.le
  have heu : Q \ A = U := eq_of_subset_of_card_le hqu (by
    rw [hqc, (mem_shadow.mp hu).1])
  have hm : Q \ U ∈ F := h.complement_member hu huq
  have heq : Q \ U = A := by
    rw [← heu]
    ext i
    simp only [mem_sdiff]
    have hi : i ∈ A → i ∈ Q := fun h' => haq h'
    tauto
  rwa [heq] at hm

theorem weighted_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hsize : Large d F) (w : α → ℚ) (c : ℚ)
    (hw : ∀ i, 0 < w i) (heq : ∀ A ∈ F, ∑ i ∈ A, w i = c) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  have hinj := link_incidence_injective hd hac hvc hsize
    (link_equations_of_weight hsize w c hw heq)
  refine ⟨card_le_shadow_of_injective hinj, ?_, layer_eq_card⟩
  intro he
  have hsur : Function.Surjective (incidence d F) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := incidence d F) ?_).mp hinj
    simpa only [Module.finrank_pi, Fintype.card_coe] using he
  have h : Extremal d F w c := ⟨⟨hsize, hw, heq⟩, hac, hvc, hinj, hsur⟩
  exact h.layer hne

theorem uniform_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hsize : Large d F) {r : ℕ} (hr : ∀ A ∈ F, A.card = r) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  apply weighted_shadow hd hne hac hvc hsize (fun _ => 1) (r : ℚ) (fun _ => zero_lt_one)
  intro A ha
  simp [hr A ha]

end VCShadow
