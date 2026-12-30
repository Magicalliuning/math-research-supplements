import HeavyPoint

/-! A direct use of the high-incidence column improves the quadratic estimate. -/
namespace VCShadow.Sections
open Finset
open VCShadow.Columns
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {x y z w : α} {t : ℕ}

def limit3 (t : ℕ) := 98*(t*t) + 84*t + 4

omit [Fintype α] in
theorem four_ambient (hac : IsAC F) {A : Finset α} (ha : A ∈ fourRows F x y z w) :
    A ⊆ ((rest x y F).erase z).erase w := by
  obtain ⟨hx,hy,hz,hw,_⟩ := four_lifts hac ha
  exact subset_erase.mpr ⟨subset_erase.mpr
    ⟨subset_erase.mpr ⟨subset_erase.mpr ⟨four_supported hac ha,hx⟩,hy⟩,hz⟩,hw⟩

theorem heavy_grid (h : Failure3 F) (ht : HoleCap F t) (ht0 : 1 ≤ t)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hz : z ∈ rest x y F) (hw : w ∈ nbr z (twins x y F))
    (hsize : limit3 t < (usedPoints F).card) :
    ∃ c, c ∈ missingLink F x y ∩ missingLink F z w := by
  have he : limit3 t = 7*t*(2*(7*t+4)+3) + (7*t+4) := by unfold limit3; ring
  have hq : 3*t+5 ≤ (usedPoints F).card := by unfold limit3 at hsize;omega
  have h1 := direct_second_depth h ht hx hy hxy hq hz hw
  change (usedPoints F).card ≤ (fourRows F x y z w).card + (7*t+4) at h1
  have hbig : 7*t*(2*(7*t+4)+3) < (fourRows F x y z w).card := by omega
  have hn : 2*(2*(7*t+4)+3) < (fourRows F x y z w).card :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 2 ≤ 7*t by omega)) hbig
  obtain ⟨hwz,A,ha,_,hwa⟩ := mem_nbr.mp hw
  obtain ⟨hxa,hya,hm,_⟩ := twins_lift h.ac ha
  have hwu := in_used hm (mem_insert_of_mem hwa)
  have hwr := pair_rest_iff.mpr ⟨hwu,show w ≠ x from fun e => hxa (e ▸ hwa),
    show w ≠ y from fun e => hya (e ▸ hwa)⟩
  have hslack : (((rest x y F).erase z).erase w).card ≤ (fourRows F x y z w).card+7*t := by
    have h0 := rest_count hx hy hxy
    have h2 := card_erase_add_one hz
    have h3 := card_erase_add_one (mem_erase.mpr ⟨hwz,hwr⟩)
    omega
  have hac := twins_ac h.ac x y
  have hv : (twins x y F).vcDim ≤ 2 := double_vc (project_vc h.vc x) y
  have hvc : (fourRows F x y z w).vcDim ≤ 1 := double_vc (project_vc hv z) w
  obtain ⟨c,hc⟩ := heavy_point (twins_ac hac z w) hvc
    (twins_rank hac (twins_rank h.ac h.large x y) z w)
    (fun _ ha => four_ambient h.ac ha) hslack hn hbig
  exact ⟨c,crossed_hole h ht hx hy hxy (pair_rest_iff.mp hz).1 hwu hwz.symm hq
    (filter_subset _ _) (fun _ ha => (mem_filter.mp ha).2) hc⟩

theorem Failure3.limit (h : Failure3 F) (ht : HoleCap F t) :
    (usedPoints F).card ≤ limit3 t := by
  by_contra! hlarge
  have h1 : 3*t+5 ≤ (usedPoints F).card := by unfold limit3 at hlarge;omega
  have h2 : t*t + 3*t + 3 < (usedPoints F).card := by unfold limit3 at hlarge;omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (usedPoints F).card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((usedPoints F).erase x).card by
    rw [card_erase_of_mem hx];omega)
  obtain ⟨hyx,hyq⟩ := mem_erase.mp hy
  have hxy := hyx.symm
  have hr := rest_count hx hyq hxy
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (rest x y F).card by omega)
  have h3 := misses_degree ((direct_first_depth h ht hx hyq hxy h1).2 z hz)
  have hdeg : t*t < (nbr z (twins x y F)).card := by omega
  obtain ⟨w,hw,hdis⟩ := disjoint_thirds h.ac ht hx hyq hxy (pair_rest_iff.mp hz).1 hdeg
  obtain ⟨v,hv,hvx,hvy,hmiss⟩ := all_pairs_miss h.nonempty h.ac h.vc h.large h.bad
    h.not_layer x hx y hyq hxy
  have ht0 := (card_pos.mpr (show (missingLink F x y).Nonempty from
    ⟨v,in_missing.mpr ⟨hv,hvx,hvy,hmiss⟩⟩)).trans_le (ht x hx y hyq hxy)
  obtain ⟨c,hc⟩ := heavy_grid h ht ht0 hx hyq hxy hz hw hlarge
  exact disjoint_left.mp hdis (mem_inter.mp hc).1 (mem_inter.mp hc).2

theorem dense_shadow (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ 3) (hl : Large 3 F) (ht : HoleCap F t)
    (hq : limit3 t < (usedPoints F).card) :
    F.card ≤ (shadow 3 F).card ∧ (F.card = (shadow 3 F).card ↔ Layer 3 F) := by
  by_cases hlt : F.card < (shadow 3 F).card
  · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
  have hL : Layer 3 F := by
    by_contra hn
    exact hq.not_ge (Failure3.limit ⟨hne,hac,hv,hl,le_of_not_gt hlt,hn⟩ ht)
  exact ⟨(layer_eq_card hL).le,fun _ => hL,layer_eq_card⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.Failure3.limit
#print axioms VCShadow.Sections.dense_shadow
