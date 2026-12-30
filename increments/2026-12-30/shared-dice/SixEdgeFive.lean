import SixEdgeBase

namespace OMA.S_matching_pennies_pairwise_shared_dice.SixEdge

open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdgePoly

noncomputable section

def IsC5Chord {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) (v : Fin 5 → Fin n) : Prop :=
  Function.Injective v ∧ S = Finset.univ.image v ∧
  ∀ i j : Fin 5, Adj p (v i) (v j) ↔
    (i = 0 ∧ (j = 1 ∨ j = 4 ∨ j = 2)) ∨
    (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
    (i = 2 ∧ (j = 1 ∨ j = 3 ∨ j = 0)) ∨
    (i = 3 ∧ (j = 2 ∨ j = 4)) ∨
    (i = 4 ∧ (j = 3 ∨ j = 0))

/-- `Bowtie`: center `v 0`, triangles `{v 0, v 1, v 2}` and `{v 0, v 3, v 4}`, edges
`0:(0,1), 1:(0,2), 2:(1,2), 3:(0,3), 4:(0,4), 5:(3,4)`. -/
def IsBowtie {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) (v : Fin 5 → Fin n) : Prop :=
  Function.Injective v ∧ S = Finset.univ.image v ∧
  ∀ i j : Fin 5, Adj p (v i) (v j) ↔
    (i = 0 ∧ j ≠ 0) ∨
    (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
    (i = 2 ∧ (j = 0 ∨ j = 1)) ∨
    (i = 3 ∧ (j = 0 ∨ j = 4)) ∨
    (i = 4 ∧ (j = 0 ∨ j = 3))

/-- Every 5-vertex Hall-free graph with min degree ≥ 2 and exactly 6 edges is
either `Bowtie` or `C₅ + chord`. -/
theorem five_eq_six_classify {n : ℕ} (p : Die n → I) {S : Finset (Fin n)}
    (hS : S.card = 5) (hh : HallFree p S)
    (hdeg : ∀ i ∈ S, 2 ≤ (adjSet p S i).card)
    (he : (liveIn p S).card = 6) :
    (∃ v : Fin 5 → Fin n, IsBowtie p S v) ∨
    (∃ v : Fin 5 → Fin n, IsC5Chord p S v) := by
  have hhand := sum_deg_eq_two_edges p S
  have hsum : ∑ i ∈ S, (adjSet p S i).card = 12 := by omega
  have hdeg_le4 (i : Fin n) (hi : i ∈ S) : (adjSet p S i).card ≤ 4 := by
    have hsub : adjSet p S i ⊆ S.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨(mem_adjSet.mp hj).2.ne.symm, (mem_adjSet.mp hj).1⟩
    have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hi, hS] at this; exact this
  have hex_ge3 : ∃ a ∈ S, 3 ≤ (adjSet p S a).card := by
    by_contra! hall
    have hle : ∑ i ∈ S, (adjSet p S i).card ≤ ∑ _i ∈ S, 2 :=
      Finset.sum_le_sum fun i hi => by have := hall i hi; omega
    simp [hS] at hle; omega
  obtain ⟨v0, hv0S, hv0_ge3⟩ := hex_ge3
  by_cases hv0_4 : (adjSet p S v0).card = 4
  · -- Bowtie! All other 4 vertices have degree 2, so in `S \ {v0}` each has degree 1 (a matching!).
    left
    have hrem : ∑ i ∈ S.erase v0, (adjSet p S i).card = 8 := by
      have := Finset.add_sum_erase S (fun i => (adjSet p S i).card) hv0S; omega
    have hdeg2 (i : Fin n) (hi : i ∈ S.erase v0) : (adjSet p S i).card = 2 := by
      have hiS := (Finset.mem_erase.mp hi).2
      by_contra hne
      have hlt : 2 < (adjSet p S i).card := lt_of_le_of_ne (hdeg i hiS) (Ne.symm hne)
      have hgt := Finset.sum_lt_sum (fun j hj => hdeg j (Finset.mem_erase.mp hj).2) ⟨i, hi, hlt⟩
      simp [Finset.card_erase_of_mem hv0S, hS] at hgt; omega
    have hv0_all : ∀ x ∈ S, x ≠ v0 → Adj p v0 x := by
      intro x hx hne
      have heq : adjSet p S v0 = S.erase v0 :=
        Finset.eq_of_subset_of_card_le
          (fun j hj => Finset.mem_erase.mpr ⟨(mem_adjSet.mp hj).2.ne.symm, (mem_adjSet.mp hj).1⟩)
          (by rw [Finset.card_erase_of_mem hv0S, hS, hv0_4])
      have hm : x ∈ adjSet p S v0 := by rw [heq]; exact Finset.mem_erase.mpr ⟨hne, hx⟩
      exact (mem_adjSet.mp hm).2
    have hSe_card : (S.erase v0).card = 4 := by rw [Finset.card_erase_of_mem hv0S, hS]
    obtain ⟨v1, hv1e⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase v0).card)
    have hv1S := (Finset.mem_erase.mp hv1e).2
    have hv1_ne0 := (Finset.mem_erase.mp hv1e).1
    have hc1 : ((adjSet p S v1).erase v0).card = 1 := by
      rw [Finset.card_erase_of_mem (mem_adjSet.mpr ⟨hv0S, (hv0_all v1 hv1S hv1_ne0).symm⟩), hdeg2 v1 hv1e]
    obtain ⟨v2, hv2_eq⟩ := Finset.card_eq_one.mp hc1
    have hv2_mem : v2 ∈ (adjSet p S v1).erase v0 := by rw [hv2_eq]; simp
    obtain ⟨hv2_ne0, hv2_adj⟩ := Finset.mem_erase.mp hv2_mem
    obtain ⟨hv2S, h12⟩ := mem_adjSet.mp hv2_adj
    have hv1_nbr : adjSet p S v1 = {v0, v2} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset (mem_adjSet.mpr ⟨hv0S, (hv0_all v1 hv1S hv1_ne0).symm⟩)
          (Finset.singleton_subset_iff.mpr hv2_adj))
        (by rw [hdeg2 v1 hv1e, Finset.card_pair hv2_ne0.symm])).symm
    have hv2_nbr : adjSet p S v2 = {v0, v1} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset (mem_adjSet.mpr ⟨hv0S, (hv0_all v2 hv2S hv2_ne0).symm⟩)
          (Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨hv1S, h12.symm⟩)))
        (by rw [hdeg2 v2 (Finset.mem_erase.mpr ⟨hv2_ne0, hv2S⟩), Finset.card_pair hv1_ne0.symm])).symm
    let R := S \ {v0, v1, v2}
    have hR2 : R.card = 2 := by
      have hsub : {v0, v1, v2} ⊆ S := Finset.insert_subset hv0S
        (Finset.insert_subset hv1S (Finset.singleton_subset_iff.mpr hv2S))
      have hc3 : ({v0, v1, v2} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hv1_ne0.symm, hv2_ne0.symm]), Finset.card_pair h12.ne]
      have := Finset.card_sdiff_add_card_eq_card hsub; dsimp only [R]; omega
    obtain ⟨v3, v4, hv34, hReq⟩ := Finset.card_eq_two.mp hR2
    have hv3R : v3 ∈ R := by rw [hReq]; simp
    have hv4R : v4 ∈ R := by rw [hReq]; simp
    have hv3S := (Finset.mem_sdiff.mp hv3R).1
    have hv4S := (Finset.mem_sdiff.mp hv4R).1
    have hv3_n := (Finset.mem_sdiff.mp hv3R).2
    have hv4_n := (Finset.mem_sdiff.mp hv4R).2
    have hv3_ne0 : v3 ≠ v0 := fun h => hv3_n (by simp [h])
    have hv3_ne1 : v3 ≠ v1 := fun h => hv3_n (by simp [h])
    have hv3_ne2 : v3 ≠ v2 := fun h => hv3_n (by simp [h])
    have hv4_ne0 : v4 ≠ v0 := fun h => hv4_n (by simp [h])
    have hv4_ne1 : v4 ≠ v1 := fun h => hv4_n (by simp [h])
    have hv4_ne2 : v4 ≠ v2 := fun h => hv4_n (by simp [h])
    have h34 : Adj p v3 v4 := by
      have hc3 : ((adjSet p S v3).erase v0).card = 1 := by
        rw [Finset.card_erase_of_mem (mem_adjSet.mpr ⟨hv0S, (hv0_all v3 hv3S hv3_ne0).symm⟩),
            hdeg2 v3 (Finset.mem_erase.mpr ⟨hv3_ne0, hv3S⟩)]
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((adjSet p S v3).erase v0).card)
      obtain ⟨hw0, hwa⟩ := Finset.mem_erase.mp hw
      obtain ⟨hwS, h3w⟩ := mem_adjSet.mp hwa
      have hw1 : w ≠ v1 := by
        intro heq; subst w
        have : v3 ∈ adjSet p S v1 := mem_adjSet.mpr ⟨hv3S, h3w.symm⟩
        rw [hv1_nbr] at this; simp [hv3_ne0, hv3_ne2] at this
      have hw2 : w ≠ v2 := by
        intro heq; subst w
        have : v3 ∈ adjSet p S v2 := mem_adjSet.mpr ⟨hv3S, h3w.symm⟩
        rw [hv2_nbr] at this; simp [hv3_ne0, hv3_ne1] at this
      have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨hwS, by simp [hw0, hw1, hw2]⟩
      rw [hReq, Finset.mem_insert, Finset.mem_singleton] at hwR
      rcases hwR with rfl | rfl
      · exact (h3w.ne rfl).elim
      · exact h3w
    have hv3_nbr : adjSet p S v3 = {v0, v4} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset (mem_adjSet.mpr ⟨hv0S, (hv0_all v3 hv3S hv3_ne0).symm⟩)
          (Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨hv4S, h34⟩)))
        (by rw [hdeg2 v3 (Finset.mem_erase.mpr ⟨hv3_ne0, hv3S⟩), Finset.card_pair hv4_ne0.symm])).symm
    have hv4_nbr : adjSet p S v4 = {v0, v3} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset (mem_adjSet.mpr ⟨hv0S, (hv0_all v4 hv4S hv4_ne0).symm⟩)
          (Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨hv3S, h34.symm⟩)))
        (by rw [hdeg2 v4 (Finset.mem_erase.mpr ⟨hv4_ne0, hv4S⟩), Finset.card_pair hv3_ne0.symm])).symm
    let v : Fin 5 → Fin n := fun i => match i with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4
    have hv_inj : Function.Injective v := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [v] at hij ⊢
      all_goals first
        | rfl | exact (hv1_ne0 hij.symm).elim | exact (hv2_ne0 hij.symm).elim
        | exact (hv3_ne0 hij.symm).elim | exact (hv4_ne0 hij.symm).elim
        | exact (hv1_ne0 hij).elim | exact (hv2_ne0 hij).elim
        | exact (hv3_ne0 hij).elim | exact (hv4_ne0 hij).elim
        | exact (h12.ne hij).elim | exact (h12.ne hij.symm).elim
        | exact (hv3_ne1 hij).elim | exact (hv3_ne1 hij.symm).elim
        | exact (hv3_ne2 hij).elim | exact (hv3_ne2 hij.symm).elim
        | exact (hv4_ne1 hij).elim | exact (hv4_ne1 hij.symm).elim
        | exact (hv4_ne2 hij).elim | exact (hv4_ne2 hij.symm).elim
        | exact (hv34 hij).elim | exact (hv34 hij.symm).elim
    have hSeq : S = Finset.univ.image v :=
      (Finset.eq_of_subset_of_card_le
        (fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          fin_cases i <;> dsimp only [v] <;> assumption)
        (by rw [Finset.card_image_of_injective _ hv_inj]; simp [hS])).symm
    have hmem_v (i : Fin 5) : v i ∈ S := hSeq ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)
    refine ⟨v, hv_inj, hSeq, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> dsimp only [v]
    all_goals first
      | (exact ⟨fun h => (h.ne rfl).elim, fun h => by exfalso; revert h; decide⟩)
      | (exact ⟨fun _ => by decide, fun _ => by first
          | exact hv0_all v1 hv1S hv1_ne0 | exact hv0_all v2 hv2S hv2_ne0
          | exact hv0_all v3 hv3S hv3_ne0 | exact hv0_all v4 hv4S hv4_ne0
          | exact (hv0_all v1 hv1S hv1_ne0).symm | exact (hv0_all v2 hv2S hv2_ne0).symm
          | exact (hv0_all v3 hv3S hv3_ne0).symm | exact (hv0_all v4 hv4S hv4_ne0).symm
          | exact h12 | exact h12.symm | exact h34 | exact h34.symm⟩)
      | (constructor
         · intro h; exfalso
           have hm := (mem_adjSet (S := S)).mpr ⟨by assumption, h⟩
           first | rw [hv1_nbr] at hm | rw [hv2_nbr] at hm | rw [hv3_nbr] at hm | rw [hv4_nbr] at hm
           simp [hv1_ne0, hv2_ne0, hv3_ne0, hv4_ne0, hv3_ne1, hv3_ne2, hv4_ne1, hv4_ne2,
             hv3_ne1.symm, hv3_ne2.symm, hv4_ne1.symm, hv4_ne2.symm, h12.ne, h12.ne.symm, hv34, hv34.symm] at hm
         · intro h; exfalso; revert h; decide)
  · -- Degree sequence is `(3, 3, 2, 2, 2)` → `IsC5Chord`!
    right
    have hv0_3 : (adjSet p S v0).card = 3 := by have := hdeg_le4 v0 hv0S; omega
    have hrem : ∑ i ∈ S.erase v0, (adjSet p S i).card = 9 := by
      have := Finset.add_sum_erase S (fun i => (adjSet p S i).card) hv0S; omega
    have hex2 : ∃ v2 ∈ S.erase v0, 3 ≤ (adjSet p S v2).card := by
      by_contra! hall
      have hle : ∑ i ∈ S.erase v0, (adjSet p S i).card ≤ ∑ _i ∈ S.erase v0, 2 :=
        Finset.sum_le_sum fun i hi => by have := hall i hi; omega
      simp [Finset.card_erase_of_mem hv0S, hS] at hle; omega
    obtain ⟨v2, hv2e, hv2_ge3⟩ := hex2
    have hv2S := (Finset.mem_erase.mp hv2e).2
    have hv02_ne : v0 ≠ v2 := (Finset.mem_erase.mp hv2e).1.symm
    let D2 := (S.erase v0).erase v2
    have hD2_card : D2.card = 3 := by
      rw [Finset.card_erase_of_mem hv2e, Finset.card_erase_of_mem hv0S, hS]
    have hD2_sum : ∑ i ∈ D2, (adjSet p S i).card ≤ 6 := by
      have h1 := Finset.add_sum_erase (S.erase v0) (fun i => (adjSet p S i).card) hv2e
      have h2 : (adjSet p S v2).card + ∑ i ∈ (S.erase v0).erase v2, (adjSet p S i).card = 9 := h1.trans hrem
      dsimp only [D2]; omega
    have hdeg2_D2 (i : Fin n) (hi : i ∈ D2) : (adjSet p S i).card = 2 := by
      have hiS := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2
      by_contra hne
      have hlt : 2 < (adjSet p S i).card := lt_of_le_of_ne (hdeg i hiS) (Ne.symm hne)
      have hgt := Finset.sum_lt_sum
        (fun j hj => hdeg j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2) ⟨i, hi, hlt⟩
      have hsum' : ∑ j ∈ D2, 2 = 6 := by simp [hD2_card]
      change ∑ j ∈ D2, 2 < ∑ j ∈ D2, (adjSet p S j).card at hgt
      omega
    have hv2_3 : (adjSet p S v2).card = 3 := by
      have h1 := Finset.add_sum_erase (S.erase v0) (fun i => (adjSet p S i).card) hv2e
      have hD2_eq : ∑ i ∈ D2, (adjSet p S i).card = 6 := by
        rw [Finset.sum_congr rfl hdeg2_D2]; simp [hD2_card]
      dsimp only [D2] at hD2_eq; omega
    -- `v0` and `v2` must be adjacent; otherwise `D2` is independent with neighborhood `⊆ {v0, v2}`!
    have h02 : Adj p v0 v2 := by
      by_contra hno
      have hno_in : ∃ x ∈ D2, ∃ y ∈ D2, Adj p x y := by
        by_contra! hall
        exact hh ⟨D2, {v0, v2},
          fun x hx => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2,
          Finset.insert_subset hv0S (Finset.singleton_subset_iff.mpr hv2S),
          Finset.disjoint_left.mpr fun x hx hU => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hU
            rcases hU with rfl | rfl
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 rfl
            · exact (Finset.mem_erase.mp hx).1 rfl,
          by rw [hD2_card, Finset.card_pair hv02_ne]; omega,
          hall,
          fun x hx r hr hxr => by
            by_contra hrU
            simp only [Finset.mem_insert, Finset.mem_singleton] at hrU
            push Not at hrU
            exact hall x hx r (Finset.mem_erase.mpr ⟨hrU.2, Finset.mem_erase.mpr ⟨hrU.1, hr⟩⟩) hxr⟩
      -- If `v0, v2` not adj, then both have ALL 3 vertices of `D2` as neighbors, so each vertex of `D2` has deg ≥ 2 into `{v0, v2}` and thus NO edges in `D2`!
      have hv0_eq : adjSet p S v0 = D2 :=
        Finset.eq_of_subset_of_card_le
          (fun r hr => by
            obtain ⟨hrS, h0r⟩ := mem_adjSet.mp hr
            exact Finset.mem_erase.mpr ⟨fun heq => hno (heq ▸ h0r), Finset.mem_erase.mpr ⟨h0r.ne.symm, hrS⟩⟩)
          (by rw [hD2_card, hv0_3])
      have hv2_eq : adjSet p S v2 = D2 :=
        Finset.eq_of_subset_of_card_le
          (fun r hr => by
            obtain ⟨hrS, h2r⟩ := mem_adjSet.mp hr
            exact Finset.mem_erase.mpr ⟨h2r.ne.symm, Finset.mem_erase.mpr ⟨fun heq => hno (heq ▸ h2r).symm, hrS⟩⟩)
          (by rw [hD2_card, hv2_3])
      obtain ⟨x, hx, y, hy, hxy⟩ := hno_in
      have hx0 : Adj p x v0 := (mem_adjSet.mp (by rw [hv0_eq]; exact hx)).2.symm
      have hx2 : Adj p x v2 := (mem_adjSet.mp (by rw [hv2_eq]; exact hx)).2.symm
      have hsub3 : ({v0, v2, y} : Finset (Fin n)) ⊆ adjSet p S x :=
        Finset.insert_subset (mem_adjSet.mpr ⟨hv0S, hx0⟩)
          (Finset.insert_subset (mem_adjSet.mpr ⟨hv2S, hx2⟩)
            (Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2, hxy⟩)))
      have hc3 : ({v0, v2, y} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hv02_ne, hx0.ne.symm |> fun _ => (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1.symm]),
            Finset.card_pair (Finset.mem_erase.mp hy).1.symm]
      have := Finset.card_le_card hsub3; rw [hc3, hdeg2_D2 x hx] at this; omega
    -- `v0` and `v2` are adjacent, each has 2 neighbors in `D2` (total 4 into `D2` of size 3).
    -- They cannot have the SAME 2 neighbors (else `D2` has a vertex of deg ≤ 1 into `{v0, v2}` and Wait: if same `{a, b}`, then `c` has deg ≤ 2 and `{a, b}` already saturated, so `deg c = 0`!).
    let N0 := (adjSet p S v0).erase v2
    let N2 := (adjSet p S v2).erase v0
    have hN0_sub : N0 ⊆ D2 := fun r hr => by
      obtain ⟨hr2, hra⟩ := Finset.mem_erase.mp hr
      obtain ⟨hrS, h0r⟩ := mem_adjSet.mp hra
      exact Finset.mem_erase.mpr ⟨hr2, Finset.mem_erase.mpr ⟨h0r.ne.symm, hrS⟩⟩
    have hN2_sub : N2 ⊆ D2 := fun r hr => by
      obtain ⟨hr0, hra⟩ := Finset.mem_erase.mp hr
      obtain ⟨hrS, h2r⟩ := mem_adjSet.mp hra
      exact Finset.mem_erase.mpr ⟨h2r.ne.symm, Finset.mem_erase.mpr ⟨hr0, hrS⟩⟩
    have hN0_c : N0.card = 2 := by rw [Finset.card_erase_of_mem (mem_adjSet.mpr ⟨hv2S, h02⟩), hv0_3]
    have hN2_c : N2.card = 2 := by rw [Finset.card_erase_of_mem (mem_adjSet.mpr ⟨hv0S, h02.symm⟩), hv2_3]
    have hne_N : N0 ≠ N2 := by
      intro heq
      have hrem : (D2 \ N0).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hN0_sub; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (D2 \ N0).card)
      obtain ⟨hzD, hzN0⟩ := Finset.mem_sdiff.mp hz
      have hzS := (Finset.mem_erase.mp (Finset.mem_erase.mp hzD).2).2
      have hsub : adjSet p S z ⊆ N0 := by
        intro r hr
        obtain ⟨hrS, hzr⟩ := mem_adjSet.mp hr
        have hr0 : r ≠ v0 := fun h => hzN0 (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzD).1,
          mem_adjSet.mpr ⟨hzS, (h ▸ hzr).symm⟩⟩)
        have hr2 : r ≠ v2 := fun h => hzN0 (heq ▸ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hzD).2).1,
          mem_adjSet.mpr ⟨hzS, (h ▸ hzr).symm⟩⟩)
        have hrD : r ∈ D2 := Finset.mem_erase.mpr ⟨hr2, Finset.mem_erase.mpr ⟨hr0, hrS⟩⟩
        by_contra hrN0
        have : ({z, r} : Finset (Fin n)) ⊆ D2 \ N0 :=
          Finset.insert_subset hz (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hrD, hrN0⟩))
        have := Finset.card_le_card this; rw [Finset.card_pair hzr.ne, hrem] at this; omega
      have hzeq : adjSet p S z = N0 := Finset.eq_of_subset_of_card_le hsub (by rw [hN0_c, hdeg2_D2 z hzD])
      obtain ⟨a, b, hab, hN0eq⟩ := Finset.card_eq_two.mp hN0_c
      have haD : a ∈ D2 := hN0_sub (by rw [hN0eq]; simp)
      have ha_adj_0 : Adj p a v0 := (mem_adjSet.mp (Finset.mem_erase.mp (by rw [hN0eq]; simp : a ∈ N0)).2).2.symm
      have ha_adj_2 : Adj p a v2 := (mem_adjSet.mp (Finset.mem_erase.mp (by rw [heq.symm, hN0eq]; simp : a ∈ N2)).2).2.symm
      have ha_adj_z : Adj p a z := (mem_adjSet.mp (by rw [hzeq, hN0eq]; simp : a ∈ adjSet p S z)).2.symm
      have hsub3 : ({v0, v2, z} : Finset (Fin n)) ⊆ adjSet p S a :=
        Finset.insert_subset (mem_adjSet.mpr ⟨hv0S, ha_adj_0⟩)
          (Finset.insert_subset (mem_adjSet.mpr ⟨hv2S, ha_adj_2⟩)
            (Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨hzS, ha_adj_z⟩)))
      have hc3 : ({v0, v2, z} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hv02_ne, (Finset.mem_erase.mp (Finset.mem_erase.mp hzD).2).1.symm]),
            Finset.card_pair (Finset.mem_erase.mp hzD).1.symm]
      have := Finset.card_le_card hsub3; rw [hc3, hdeg2_D2 a haD] at this; omega
    have hD2_u : N0 ∪ N2 = D2 := by
      have hsub := Finset.union_subset hN0_sub hN2_sub
      have hlt : N0.card < (N0 ∪ N2).card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun h =>
          hne_N (Finset.eq_of_subset_of_card_le (h ▸ Finset.subset_union_right) (by omega)).symm⟩)
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    have hinter_c : (N0 ∩ N2).card = 1 := by
      have := Finset.card_union_add_card_inter N0 N2; rw [hD2_u, hD2_card, hN0_c, hN2_c] at this; omega
    obtain ⟨v1, hv1_eq⟩ := Finset.card_eq_one.mp hinter_c
    have hv1_m : v1 ∈ N0 ∩ N2 := by rw [hv1_eq]; simp
    have hv1_N0 := (Finset.mem_inter.mp hv1_m).1
    have hv1_N2 := (Finset.mem_inter.mp hv1_m).2
    have hv1D := hN0_sub hv1_N0
    have hv1S := (Finset.mem_erase.mp (Finset.mem_erase.mp hv1D).2).2
    have h01 : Adj p v0 v1 := (mem_adjSet.mp (Finset.mem_erase.mp hv1_N0).2).2
    have h12 : Adj p v1 v2 := (mem_adjSet.mp (Finset.mem_erase.mp hv1_N2).2).2.symm
    obtain ⟨v4, hv4_eq⟩ := Finset.card_eq_one.mp (show (N0.erase v1).card = 1 by rw [Finset.card_erase_of_mem hv1_N0, hN0_c])
    obtain ⟨v3, hv3_eq⟩ := Finset.card_eq_one.mp (show (N2.erase v1).card = 1 by rw [Finset.card_erase_of_mem hv1_N2, hN2_c])
    have hv4_m : v4 ∈ N0.erase v1 := by rw [hv4_eq]; simp
    have hv3_m : v3 ∈ N2.erase v1 := by rw [hv3_eq]; simp
    obtain ⟨hv41, hv4_N0⟩ := Finset.mem_erase.mp hv4_m
    obtain ⟨hv31, hv3_N2⟩ := Finset.mem_erase.mp hv3_m
    have hv4D := hN0_sub hv4_N0
    have hv3D := hN2_sub hv3_N2
    have hv4S := (Finset.mem_erase.mp (Finset.mem_erase.mp hv4D).2).2
    have hv3S := (Finset.mem_erase.mp (Finset.mem_erase.mp hv3D).2).2
    have h04 : Adj p v0 v4 := (mem_adjSet.mp (Finset.mem_erase.mp hv4_N0).2).2
    have h23 : Adj p v2 v3 := (mem_adjSet.mp (Finset.mem_erase.mp hv3_N2).2).2
    have hv34 : v3 ≠ v4 := by
      intro heq; subst v3
      have hm : v4 ∈ N0 ∩ N2 := Finset.mem_inter.mpr ⟨hv4_N0, hv3_N2⟩
      rw [hv1_eq, Finset.mem_singleton] at hm; exact hv41 hm
    have hv1_nbr : adjSet p S v1 = {v0, v2} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset (mem_adjSet.mpr ⟨hv0S, h01.symm⟩)
          (Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨hv2S, h12⟩)))
        (by rw [hdeg2_D2 v1 hv1D, Finset.card_pair hv02_ne])).symm
    have hv3_n0 : ¬ Adj p v3 v0 := fun h => by
      have hm : v3 ∈ N0 ∩ N2 := Finset.mem_inter.mpr
        ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv3D).1, mem_adjSet.mpr ⟨hv3S, h.symm⟩⟩, hv3_N2⟩
      rw [hv1_eq, Finset.mem_singleton] at hm; exact hv31 hm
    have hv4_n2 : ¬ Adj p v4 v2 := fun h => by
      have hm : v4 ∈ N0 ∩ N2 := Finset.mem_inter.mpr
        ⟨hv4_N0, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hv4D).2).1, mem_adjSet.mpr ⟨hv4S, h.symm⟩⟩⟩
      rw [hv1_eq, Finset.mem_singleton] at hm; exact hv41 hm
    have hv3_n1 : ¬ Adj p v3 v1 := fun h => by
      have hm : v3 ∈ adjSet p S v1 := mem_adjSet.mpr ⟨hv3S, h.symm⟩
      rw [hv1_nbr, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h'
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hv3D).2).1 h'
      · exact (Finset.mem_erase.mp hv3D).1 h'
    have hv4_n1 : ¬ Adj p v4 v1 := fun h => by
      have hm : v4 ∈ adjSet p S v1 := mem_adjSet.mpr ⟨hv4S, h.symm⟩
      rw [hv1_nbr, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h'
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hv4D).2).1 h'
      · exact (Finset.mem_erase.mp hv4D).1 h'
    have h34 : Adj p v3 v4 := by
      have hc : ((adjSet p S v3).erase v2).card = 1 := by
        rw [Finset.card_erase_of_mem (mem_adjSet.mpr ⟨hv2S, h23.symm⟩), hdeg2_D2 v3 hv3D]
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((adjSet p S v3).erase v2).card)
      obtain ⟨hw2, hwa⟩ := Finset.mem_erase.mp hw
      obtain ⟨hwS, h3w⟩ := mem_adjSet.mp hwa
      have hw0 : w ≠ v0 := fun h => hv3_n0 (h ▸ h3w)
      have hwD : w ∈ D2 := Finset.mem_erase.mpr ⟨hw2, Finset.mem_erase.mpr ⟨hw0, hwS⟩⟩
      rw [← hD2_u, Finset.mem_union] at hwD
      have hw_cases : w = v1 ∨ w = v3 ∨ w = v4 := by
        rcases hwD with h0 | h2
        · by_cases h : w = v1
          · exact .inl h
          · have hm : w ∈ N0.erase v1 := Finset.mem_erase.mpr ⟨h, h0⟩
            rw [hv4_eq, Finset.mem_singleton] at hm; exact .inr (.inr hm)
        · by_cases h : w = v1
          · exact .inl h
          · have hm : w ∈ N2.erase v1 := Finset.mem_erase.mpr ⟨h, h2⟩
            rw [hv3_eq, Finset.mem_singleton] at hm; exact .inr (.inl hm)
      rcases hw_cases with rfl | rfl | rfl
      · exact (hv3_n1 h3w).elim
      · exact (h3w.ne rfl).elim
      · exact h3w
    let v : Fin 5 → Fin n := fun i => match i with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4
    have hv3_ne2 : v3 ≠ v2 := (Finset.mem_erase.mp hv3D).1
    have hv4_ne2 : v4 ≠ v2 := (Finset.mem_erase.mp hv4D).1
    have hv3_ne0 : v3 ≠ v0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv3D).2).1
    have hv4_ne0 : v4 ≠ v0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv4D).2).1
    have hv_inj : Function.Injective v := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [v] at hij ⊢
      all_goals first
        | rfl | exact (h01.ne hij).elim | exact (h01.ne hij.symm).elim
        | exact (hv02_ne hij).elim | exact (hv02_ne hij.symm).elim
        | exact (h04.ne hij).elim | exact (h04.ne hij.symm).elim
        | exact (h12.ne hij).elim | exact (h12.ne hij.symm).elim
        | exact (hv31 hij).elim | exact (hv31 hij.symm).elim
        | exact (hv41 hij).elim | exact (hv41 hij.symm).elim
        | exact (h23.ne hij).elim | exact (h23.ne hij.symm).elim
        | exact (hv34 hij).elim | exact (hv34 hij.symm).elim
        | exact (hv3_ne2 hij).elim | exact (hv3_ne2 hij.symm).elim
        | exact (hv4_ne2 hij).elim | exact (hv4_ne2 hij.symm).elim
        | exact (hv3_ne0 hij).elim | exact (hv3_ne0 hij.symm).elim
    have hSeq : S = Finset.univ.image v :=
      (Finset.eq_of_subset_of_card_le
        (fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          fin_cases i <;> dsimp only [v] <;> assumption)
        (by rw [Finset.card_image_of_injective _ hv_inj]; simp [hS])).symm
    refine ⟨v, hv_inj, hSeq, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> dsimp only [v]
    all_goals first
      | (exact ⟨fun h => (h.ne rfl).elim, fun h => by exfalso; revert h; decide⟩)
      | (exact ⟨fun _ => by decide, fun _ => by first
          | exact h01 | exact h01.symm | exact h02 | exact h02.symm | exact h04 | exact h04.symm
          | exact h12 | exact h12.symm | exact h23 | exact h23.symm | exact h34 | exact h34.symm⟩)
      | (exact ⟨fun h => False.elim (by first
          | exact hv3_n0 h | exact hv3_n0 h.symm | exact hv4_n2 h | exact hv4_n2 h.symm
          | exact hv3_n1 h | exact hv3_n1 h.symm | exact hv4_n1 h | exact hv4_n1 h.symm),
          fun h => by exfalso; revert h; decide⟩)

/-! ## 5. Exhaustive monotone gate elimination for `Bowtie` (20 leaves) and `C₅ + chord` (14 leaves) -/

private def vec6 (a b c d e f : Fin 6) : Fin 6 → Fin 6
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => e
  | ⟨5, _⟩ => f

@[simp] private lemma vec6_0 (a b c d e f : Fin 6) : vec6 a b c d e f 0 = a := rfl
@[simp] private lemma vec6_1 (a b c d e f : Fin 6) : vec6 a b c d e f 1 = b := rfl
@[simp] private lemma vec6_2 (a b c d e f : Fin 6) : vec6 a b c d e f 2 = c := rfl
@[simp] private lemma vec6_3 (a b c d e f : Fin 6) : vec6 a b c d e f 3 = d := rfl
@[simp] private lemma vec6_4 (a b c d e f : Fin 6) : vec6 a b c d e f 4 = e := rfl
@[simp] private lemma vec6_5 (a b c d e f : Fin 6) : vec6 a b c d e f 5 = f := rfl

private def mkPerm6 (a b c d e f : Fin 6) (h : Function.Injective (vec6 a b c d e f)) :
    Fin 6 ≃ Fin 6 :=
  Equiv.ofBijective (vec6 a b c d e f) (Finite.injective_iff_bijective.mp h)

@[simp] private lemma mkPerm6_apply (a b c d e f : Fin 6) (h : Function.Injective (vec6 a b c d e f)) (i : Fin 6) :
    mkPerm6 a b c d e f h i = vec6 a b c d e f i := rfl

private def Mono3 (f : Bool → Bool → Bool → Bool) : Prop :=
  ∀ a a' b b' c c', (a = true → a' = true) → (b = true → b' = true) →
    (c = true → c' = true) → f a b c = true → f a' b' c' = true

private def Mono4 (f : Bool → Bool → Bool → Bool → Bool) : Prop :=
  ∀ a a' b b' c c' d d', (a = true → a' = true) → (b = true → b' = true) →
    (c = true → c' = true) → (d = true → d' = true) → f a b c d = true → f a' b' c' d' = true

private abbrev gate2 (o x y : Bool) : Bool := if o then x || y else x && y

private lemma gate2_comm (o x y : Bool) : gate2 o x y = gate2 o y x := by
  cases o <;> cases x <;> cases y <;> rfl

private lemma gate2_not (o x y : Bool) : gate2 (!o) (!x) (!y) = !gate2 o x y := by
  cases o <;> cases x <;> cases y <;> rfl

private lemma not_gate2_not (o x y : Bool) : (!gate2 (!o) (!x) (!y)) = gate2 o x y := by
  cases o <;> cases x <;> cases y <;> rfl

private abbrev dual4 (f : Bool → Bool → Bool → Bool → Bool) (a b c d : Bool) : Bool :=
  !f (!a) (!b) (!c) (!d)

private abbrev dual3 (f : Bool → Bool → Bool → Bool) (a b c : Bool) : Bool :=
  !f (!a) (!b) (!c)

private lemma bow_tri_t {a b c : Bool} (h1 : (a && c) = false) (h2 : (b && c) = false) :
    (!c || !a && !b) = true := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma dual4_mono {f : Bool → Bool → Bool → Bool → Bool} (hm : Mono4 f) : Mono4 (dual4 f) := by
  intro a a' b b' c c' d d' ha hb hc hd h
  dsimp only [dual4] at h ⊢
  simp only [Bool.not_eq_true'] at h ⊢
  by_contra hne
  have ht : f (!a') (!b') (!c') (!d') = true :=
    Bool.eq_true_of_not_eq_false (fun h' => hne (by simp [h']))
  have := hm (!a') (!a) (!b') (!b) (!c') (!c) (!d') (!d)
    (by cases a <;> cases a' <;> simp_all) (by cases b <;> cases b' <;> simp_all)
    (by cases c <;> cases c' <;> simp_all) (by cases d <;> cases d' <;> simp_all) ht
  simp [h] at this

private lemma dual3_mono {f : Bool → Bool → Bool → Bool} (hm : Mono3 f) : Mono3 (dual3 f) := by
  intro a a' b b' c c' ha hb hc h
  dsimp only [dual3] at h ⊢
  simp only [Bool.not_eq_true'] at h ⊢
  by_contra hne
  have ht : f (!a') (!b') (!c') = true :=
    Bool.eq_true_of_not_eq_false (fun h' => hne (by simp [h']))
  have := hm (!a') (!a) (!b') (!b) (!c') (!c)
    (by cases a <;> cases a' <;> simp_all) (by cases b <;> cases b' <;> simp_all)
    (by cases c <;> cases c' <;> simp_all) ht
  simp [h] at this

private lemma h1q_mem {q : Fin 6 → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i, 1 - q i ∈ Set.Icc (0 : ℝ) 1 :=
  fun i => ⟨sub_nonneg.mpr (hq i).2, sub_le_self _ (hq i).1⟩

private lemma mono4_s12 {f : Bool → Bool → Bool → Bool → Bool} (hm : Mono4 f) :
    Mono4 (fun a b c d => f c d a b) :=
  fun a a' b b' c c' d d' ha hb hc hd => hm c c' d d' a a' b b' hc hd ha hb

private lemma mono4_fA {f : Bool → Bool → Bool → Bool → Bool} (hm : Mono4 f) :
    Mono4 (fun a b c d => f b a c d) :=
  fun a a' b b' c c' d d' ha hb hc hd => hm b b' a a' c c' d d' hb ha hc hd

private lemma mono4_fB {f : Bool → Bool → Bool → Bool → Bool} (hm : Mono4 f) :
    Mono4 (fun a b c d => f a b d c) :=
  fun a a' b b' c c' d d' ha hb hc hd => hm a a' b b' d d' c c' ha hb hd hc

private lemma hpullF {q : Fin 6 → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    {Hq Tq : (Fin 6 → Bool) → Bool}
    (perm : Fin 6 ≃ Fin 6) (fl : Fin 6 → Bool)
    (tH tT : (Fin 6 → Bool) → Bool)
    (hdom : ∀ r, (∀ i, r i ∈ Set.Icc (0 : ℝ) 1) → DomK3 (eval6 r tH) (eval6 r tT))
    (hH : ∀ z, Hq z = true → tH (fun j => xor (z (perm j)) (fl j)) = true)
    (hT : ∀ z, Tq z = true → tT (fun j => xor (z (perm j)) (fl j)) = true) :
    DomK3 (eval6 q Hq) (eval6 q Tq) := by
  let r : Fin 6 → ℝ := fun j => if fl j then 1 - q (perm j) else q (perm j)
  have hr : ∀ j, r j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
    dsimp only [r]; split_ifs
    · exact ⟨sub_nonneg.mpr (hq _).2, sub_le_self _ (hq _).1⟩
    · exact hq _
  exact eval6_pull_domK3 hq perm fl tH tT (hdom r hr) hH hT

private lemma hpullT {q : Fin 6 → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    {Hq Tq : (Fin 6 → Bool) → Bool}
    (perm : Fin 6 ≃ Fin 6) (fl : Fin 6 → Bool)
    (tH tT : (Fin 6 → Bool) → Bool)
    (hdom : ∀ r, (∀ i, r i ∈ Set.Icc (0 : ℝ) 1) → DomK3 (eval6 r tH) (eval6 r tT))
    (hH : ∀ z, Hq z = true → tT (fun j => xor (z (perm j)) (fl j)) = true)
    (hT : ∀ z, Tq z = true → tH (fun j => xor (z (perm j)) (fl j)) = true) :
    DomK3 (eval6 q Hq) (eval6 q Tq) := by
  let r : Fin 6 → ℝ := fun j => if fl j then 1 - q (perm j) else q (perm j)
  have hr : ∀ j, r j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
    dsimp only [r]; split_ifs
    · exact ⟨sub_nonneg.mpr (hq _).2, sub_le_self _ (hq _).1⟩
    · exact hq _
  exact eval6_pull_domK3_swap hq perm fl tH tT (hdom r hr) hH hT

private lemma hbool_false {x : Bool} (h : x = true → False) : x = false := by
  cases x with | false => rfl | true => exact (h rfl).elim

private lemma hbool_true {x : Bool} (h : x = false → False) : x = true := by
  cases x with | false => exact (h rfl).elim | true => rfl

/-- Helper: build a pull-permutation from a push map `em : Fin 6 → Fin 6` (`w (em i) = z i`). -/
private def pushPerm (em : Fin 6 → Fin 6) (h : Function.Injective em) : Fin 6 ≃ Fin 6 :=
  (Equiv.ofBijective em (Finite.injective_iff_bijective.mp h)).symm

/-- Monotone 2-input non-degenerate Boolean gate is either `AND` (`false`) or `OR` (`true`). -/
private lemma mon2_eq_and_or (g : Bool → Bool → Bool)
    (hmono : ∀ a a' b b', (a = true → a' = true) → (b = true → b' = true) → g a b = true → g a' b' = true)
    (hdep0 : ∃ b, g false b ≠ g true b)
    (hdep1 : ∃ a, g a false ≠ g a true) :
    (∀ a b, g a b = (a && b)) ∨ (∀ a b, g a b = (a || b)) := by
  have h00 : g false false = false := by
    by_contra hne; have ht : g false false = true := by cases h : g false false <;> simp_all
    obtain ⟨b, hb⟩ := hdep0
    have h1 := hmono false false false b (fun h => h) (fun h => by cases h) ht
    have h2 := hmono false true false b (fun h => by cases h) (fun h => by cases h) ht
    exact hb (h1.trans h2.symm)
  have h11 : g true true = true := by
    by_contra hne; have hf : g true true = false := by cases h : g true true <;> simp_all
    obtain ⟨b, hb⟩ := hdep0
    have ha : g false b = false := by
      cases h : g false b; · rfl
      exact absurd (hmono false true b true (fun _ => rfl) (fun _ => rfl) h) (by simp [hf])
    have hb' : g true b = false := by
      cases h : g true b; · rfl
      exact absurd (hmono true true b true (fun _ => rfl) (fun _ => rfl) h) (by simp [hf])
    exact hb (ha.trans hb'.symm)
  cases h01 : g false true <;> cases h10 : g true false
  · left; intro a b; cases a <;> cases b <;> simp [h00, h01, h10, h11]
  · exfalso; obtain ⟨a, ha⟩ := hdep1; cases a <;> simp [h00, h01, h10, h11] at ha
  · exfalso; obtain ⟨b, hb⟩ := hdep0; cases b <;> simp [h00, h01, h10, h11] at hb
  · right; intro a b; cases a <;> cases b <;> simp [h00, h01, h10, h11]

private lemma bow_AAAA (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (f : Bool → Bool → Bool → Bool → Bool) (h1 : f true true true true = true) :
    DomK3 (eval6 q fun z => f (z 0) (z 1) (z 3) (z 4) && (z 0 && z 2) && (z 1 && z 2) && (z 3 && z 5) && (z 4 && z 5))
          (eval6 q fun z => (!f (z 0) (z 1) (z 3) (z 4)) && !(z 0 && z 2) && !(z 1 && z 2) && !(z 3 && z 5) && !(z 4 && z 5)) := by
  let perm := mkPerm6 0 1 3 4 2 5 (by decide)
  exact hpullF hq perm (fun _ => false) tplBowAndH tplBowAndT domK3_bowAnd
    (fun z hz => by
      simp only [Bool.and_eq_true] at hz
      rcases hz with ⟨⟨⟨⟨_, ⟨h0, h2⟩⟩, ⟨h1', _⟩⟩, ⟨h3, h5⟩⟩, ⟨h4, _⟩⟩
      simp only [tplBowAndH, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
        Bool.xor_false, h0, h1', h2, h3, h4, h5, Bool.and_true])
    (fun z hz => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz
      rcases hz with ⟨⟨⟨⟨hf, h02⟩, h12⟩, h35⟩, h45⟩
      have hnot4 : (!(z 0 && z 1 && z 3 && z 4)) = true := by
        cases hz0 : z 0 <;> cases hz1 : z 1 <;> cases hz3 : z 3 <;> cases hz4 : z 4
        all_goals first | rfl | (rw [hz0, hz1, hz3, hz4] at hf; rw [h1] at hf; cases hf)
      simp only [tplBowAndT, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
        Bool.xor_false, hnot4, h02, h12, h35, h45, Bool.not_false, Bool.and_true])

private lemma bow_AAAO (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (f : Bool → Bool → Bool → Bool → Bool) (hm : Mono4 f) :
    DomK3 (eval6 q fun z => f (z 0) (z 1) (z 3) (z 4) && (z 0 && z 2) && (z 1 && z 2) && (z 3 && z 5) && (z 4 || z 5))
          (eval6 q fun z => (!f (z 0) (z 1) (z 3) (z 4)) && !(z 0 && z 2) && !(z 1 && z 2) && !(z 3 && z 5) && !(z 4 || z 5)) := by
  cases hb4 : f false false true false <;> cases hb7 : f true true true false
  · let perm := mkPerm6 0 1 2 4 3 5 (by decide)
    exact hpullF hq perm (fun _ => false) tplC5cAndH tplC5cAndT domK3_c5cAnd
      (fun z hz => by
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
        rcases hz with ⟨⟨⟨⟨hf, ⟨h0, h2⟩⟩, ⟨h1, _⟩⟩, ⟨h3, h5⟩⟩, _⟩
        have h4 : z 4 = true := hbool_true fun h4f => by rw [h0, h1, h3, h4f, hb7] at hf; cases hf
        simp only [tplC5cAndH, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
          Bool.xor_false, h0, h1, h2, h3, h4, h5, Bool.and_true])
      (fun z hz => by
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
        rcases hz with ⟨⟨⟨⟨_, h02⟩, h12⟩, h35⟩, ⟨h4, h5⟩⟩
        simp only [tplC5cAndT, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
          Bool.xor_false, h4, h5, Bool.and_false, Bool.not_false, Bool.and_true, Bool.true_and]
        cases h0 : z 0 <;> cases h1 : z 1 <;> cases h2 : z 2 <;>
          simp only [h0, h1, h2, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
            Bool.not_true, Bool.not_false] at h02 h12 ⊢ <;> first | rfl | cases h02 | cases h12)
  · let perm := mkPerm6 5 0 2 1 3 4 (by decide)
    exact hpullF hq perm (fun _ => false) tplK3K2H tplK3K2T domK3_k3k2
      (fun z hz => by
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
        rcases hz with ⟨⟨⟨⟨_, ⟨h0, h2⟩⟩, ⟨h1, _⟩⟩, ⟨h3, h5⟩⟩, _⟩
        simp only [tplK3K2H, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
          Bool.xor_false, h0, h1, h2, h3, h5, Bool.and_true])
      (fun z hz => by
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
        rcases hz with ⟨⟨⟨⟨hf, h02⟩, h12⟩, h35⟩, ⟨h4, h5⟩⟩
        simp only [tplK3K2T, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
          Bool.xor_false, h02, h5, Bool.not_false, Bool.true_and]
        cases h0 : z 0 <;> cases h1 : z 1 <;> cases h2 : z 2 <;> cases h3 : z 3 <;>
          simp only [h0, h1, h2, h3, h4, hb7, Bool.and_true, Bool.true_and, Bool.and_false,
            Bool.false_and, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false] at hf h02 h12 ⊢ <;>
          first | rfl | contradiction)
  · exfalso; exact Bool.false_ne_true (hb7 ▸ hm false true false true true true false false
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => h) hb4)
  · let perm := mkPerm6 4 3 0 5 1 2 (by decide)
    exact hpullF hq perm (fun _ => false) tplC5c0212H tplC5c0212T domK3_c5c0212
      (fun z hz => by
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
        rcases hz with ⟨⟨⟨⟨_, ⟨h0, h2⟩⟩, ⟨h1, _⟩⟩, ⟨h3, h5⟩⟩, _⟩
        simp only [tplC5c0212H, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
          Bool.xor_false, h0, h1, h2, h3, h5, Bool.and_true, Bool.or_true, Bool.true_or])
      (fun z hz => by
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
        rcases hz with ⟨⟨⟨⟨hf, h02⟩, h12⟩, _⟩, ⟨h4, h5⟩⟩
        have h3 : z 3 = false := hbool_false fun h3t => by
          have := hm false (z 0) false (z 1) true (z 3) false (z 4)
            (fun h => by cases h) (fun h => by cases h) (fun _ => h3t) (fun h => by cases h) hb4
          rw [hf] at this; cases this
        simp only [tplC5c0212T, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
          Bool.xor_false, h3, h4, h5, bow_tri_t h02 h12, Bool.not_false, Bool.or_false, Bool.false_or,
          Bool.and_false, Bool.and_true, Bool.true_and])

private lemma bow_AAOO (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (f : Bool → Bool → Bool → Bool → Bool) :
    DomK3 (eval6 q fun z => f (z 0) (z 1) (z 3) (z 4) && (z 0 && z 2) && (z 1 && z 2) && (z 3 || z 5) && (z 4 || z 5))
          (eval6 q fun z => (!f (z 0) (z 1) (z 3) (z 4)) && !(z 0 && z 2) && !(z 1 && z 2) && !(z 3 || z 5) && !(z 4 || z 5)) := by
  cases hb3 : f true true false false
  · cases hb7 : f true true true false <;> cases hb11 : f true true false true
    · let perm := mkPerm6 5 3 0 4 1 2 (by decide)
      exact hpullF hq perm (fun _ => false) tplC5c0212H tplC5c0212T domK3_c5c0212
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
          rcases hz with ⟨⟨⟨⟨hf, ⟨h0, h2⟩⟩, ⟨h1, _⟩⟩, h35⟩, h45⟩
          simp only [tplC5c0212H, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_false, h0, h1, h2]
          cases h3 : z 3 <;> cases h4 : z 4 <;> cases h5 : z 5 <;>
            simp only [h0, h1, h3, h4, h5, hb3, hb7, hb11, Bool.and_true, Bool.true_and,
              Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or, Bool.or_false,
              Bool.false_or, Bool.false_eq_true, Bool.true_eq_false, or_self] at hf h35 h45 ⊢ <;>
            first | rfl | contradiction)
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
          rcases hz with ⟨⟨⟨⟨_, h02⟩, h12⟩, ⟨h3, h5⟩⟩, ⟨h4, _⟩⟩
          simp only [tplC5c0212T, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_false, h3, h4, h5, bow_tri_t h02 h12, Bool.not_false, Bool.or_false, Bool.false_or,
            Bool.and_false, Bool.and_true, Bool.true_and])
    · let perm := mkPerm6 3 5 0 4 1 2 (by decide)
      exact hpullF hq perm (fun _ => false) tplC5c0212H tplC5c0212T domK3_c5c0212
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
          rcases hz with ⟨⟨⟨⟨hf, ⟨h0, h2⟩⟩, ⟨h1, _⟩⟩, h35⟩, h45⟩
          simp only [tplC5c0212H, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_false, h0, h1, h2]
          cases h3 : z 3 <;> cases h4 : z 4 <;> cases h5 : z 5 <;>
            simp only [h0, h1, h3, h4, h5, hb3, hb7, hb11, Bool.and_true, Bool.true_and,
              Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or, Bool.or_false,
              Bool.false_or, Bool.false_eq_true, Bool.true_eq_false, or_self] at hf h35 h45 ⊢ <;>
            first | rfl | contradiction)
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
          rcases hz with ⟨⟨⟨⟨_, h02⟩, h12⟩, ⟨h3, h5⟩⟩, ⟨h4, _⟩⟩
          simp only [tplC5c0212T, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_false, h3, h4, h5, bow_tri_t h02 h12, Bool.not_false, Bool.or_false, Bool.false_or,
            Bool.and_false, Bool.and_true, Bool.true_and])
    · let perm := mkPerm6 4 5 0 3 1 2 (by decide)
      exact hpullF hq perm (fun _ => false) tplC5c0212H tplC5c0212T domK3_c5c0212
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
          rcases hz with ⟨⟨⟨⟨hf, ⟨h0, h2⟩⟩, ⟨h1, _⟩⟩, h35⟩, h45⟩
          simp only [tplC5c0212H, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_false, h0, h1, h2]
          cases h3 : z 3 <;> cases h4 : z 4 <;> cases h5 : z 5 <;>
            simp only [h0, h1, h3, h4, h5, hb3, hb7, hb11, Bool.and_true, Bool.true_and,
              Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or, Bool.or_false,
              Bool.false_or, Bool.false_eq_true, Bool.true_eq_false, or_self] at hf h35 h45 ⊢ <;>
            first | rfl | contradiction)
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
          rcases hz with ⟨⟨⟨⟨_, h02⟩, h12⟩, ⟨h3, h5⟩⟩, ⟨h4, _⟩⟩
          simp only [tplC5c0212T, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_false, h3, h4, h5, bow_tri_t h02 h12, Bool.not_false, Bool.or_false, Bool.false_or,
            Bool.and_false, Bool.and_true, Bool.true_and])
    · let perm := mkPerm6 3 4 0 5 1 2 (by decide)
      exact hpullF hq perm (fun _ => false) tplC5c0212H tplC5c0212T domK3_c5c0212
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
          rcases hz with ⟨⟨⟨⟨hf, ⟨h0, h2⟩⟩, ⟨h1, _⟩⟩, h35⟩, h45⟩
          simp only [tplC5c0212H, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_false, h0, h1, h2]
          cases h3 : z 3 <;> cases h4 : z 4 <;> cases h5 : z 5 <;>
            simp only [h0, h1, h3, h4, h5, hb3, hb7, hb11, Bool.and_true, Bool.true_and,
              Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or, Bool.or_false,
              Bool.false_or, Bool.false_eq_true, Bool.true_eq_false, or_self] at hf h35 h45 ⊢ <;>
            first | rfl | contradiction)
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
          rcases hz with ⟨⟨⟨⟨_, h02⟩, h12⟩, ⟨h3, h5⟩⟩, ⟨h4, _⟩⟩
          simp only [tplC5c0212T, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_false, h3, h4, h5, bow_tri_t h02 h12, Bool.not_false, Bool.or_false, Bool.false_or,
            Bool.and_false, Bool.and_true, Bool.true_and])
  · let perm := mkPerm6 0 1 3 2 4 5 (by decide)
    exact hpullT hq perm (fun _ => true) tplC5c0212H tplC5c0212T domK3_c5c0212
      (fun z hz => by
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
        rcases hz with ⟨⟨⟨⟨_, ⟨h0, h2⟩⟩, ⟨h1, _⟩⟩, h35⟩, h45⟩
        simp only [tplC5c0212T, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
          Bool.xor_true, Bool.not_not, h0, h1, h2]
        cases h3 : z 3 <;> cases h4 : z 4 <;> cases h5 : z 5 <;>
          simp only [h3, h4, h5, Bool.not_true, Bool.not_false, Bool.and_true, Bool.true_and,
            Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or, Bool.or_false,
            Bool.false_or, Bool.false_eq_true, Bool.true_eq_false, or_self] at h35 h45 ⊢ <;>
          first | rfl | contradiction)
      (fun z hz => by
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
        rcases hz with ⟨⟨⟨⟨hf, h02⟩, h12⟩, ⟨h3, h5⟩⟩, ⟨h4, _⟩⟩
        simp only [tplC5c0212H, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
          Bool.xor_true, h3, h4, h5]
        cases h0 : z 0 <;> cases h1 : z 1 <;> cases h2 : z 2 <;>
          simp only [h0, h1, h2, h3, h4, hb3, Bool.not_true, Bool.not_false, Bool.and_true,
            Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or,
            Bool.or_false, Bool.false_or, Bool.false_eq_true, Bool.true_eq_false] at hf h02 h12 ⊢ <;>
          first | rfl | contradiction)

private lemma bow_AOAO (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (f : Bool → Bool → Bool → Bool → Bool) (hm : Mono4 f) :
    DomK3 (eval6 q fun z => f (z 0) (z 1) (z 3) (z 4) && (z 0 && z 2) && (z 1 || z 2) && (z 3 && z 5) && (z 4 || z 5))
          (eval6 q fun z => (!f (z 0) (z 1) (z 3) (z 4)) && !(z 0 && z 2) && !(z 1 || z 2) && !(z 3 && z 5) && !(z 4 || z 5)) := by
  cases hb5 : f true false true false
  · cases hb7 : f true true true false <;> cases hb13 : f true false true true
    · let perm := mkPerm6 0 1 2 4 5 3 (by decide)
      exact hpullF hq perm (fun _ => false) tplC5c0212H tplC5c0212T domK3_c5c0212
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
          rcases hz with ⟨⟨⟨⟨hf, ⟨h0, h2⟩⟩, _⟩, ⟨h3, h5⟩⟩, _⟩
          simp only [tplC5c0212H, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_false, h0, h2, h3, h5]
          cases h1 : z 1 <;> cases h4 : z 4 <;>
            simp only [h0, h1, h3, h4, hb5, hb7, hb13, Bool.and_true, Bool.true_and,
              Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or, Bool.or_false,
              Bool.false_or] at hf ⊢ <;> first | rfl | cases hf)
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
          rcases hz with ⟨⟨⟨⟨_, _⟩, ⟨h1, h2⟩⟩, _⟩, ⟨h4, h5⟩⟩
          simp only [tplC5c0212T, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_false, h1, h2, h4, h5, Bool.not_false, Bool.or_true, Bool.true_or,
            Bool.or_false, Bool.false_or, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and])
    · let perm := mkPerm6 1 2 0 4 3 5 (by decide)
      exact hpullF hq perm (fun _ => false) tplC5c0212H tplC5c0212T domK3_c5c0212
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
          rcases hz with ⟨⟨⟨⟨hf, ⟨h0, h2⟩⟩, _⟩, ⟨h3, h5⟩⟩, _⟩
          simp only [tplC5c0212H, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_false, h0, h2, h3, h5]
          cases h1 : z 1 <;> cases h4 : z 4 <;>
            simp only [h0, h1, h3, h4, hb5, hb7, hb13, Bool.and_true, Bool.true_and,
              Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or, Bool.or_false,
              Bool.false_or] at hf ⊢ <;> first | rfl | cases hf)
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
          rcases hz with ⟨⟨⟨⟨_, _⟩, ⟨h1, h2⟩⟩, _⟩, ⟨h4, h5⟩⟩
          simp only [tplC5c0212T, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_false, h1, h2, h4, h5, Bool.not_false, Bool.or_true, Bool.true_or,
            Bool.or_false, Bool.false_or, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and])
    · let perm := mkPerm6 4 1 0 2 3 5 (by decide)
      exact hpullF hq perm (fun _ => false) tplC5c0212H tplC5c0212T domK3_c5c0212
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
          rcases hz with ⟨⟨⟨⟨hf, ⟨h0, h2⟩⟩, _⟩, ⟨h3, h5⟩⟩, _⟩
          simp only [tplC5c0212H, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_false, h0, h2, h3, h5]
          cases h1 : z 1 <;> cases h4 : z 4 <;>
            simp only [h0, h1, h3, h4, hb5, hb7, hb13, Bool.and_true, Bool.true_and,
              Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or, Bool.or_false,
              Bool.false_or] at hf ⊢ <;> first | rfl | cases hf)
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
          rcases hz with ⟨⟨⟨⟨_, _⟩, ⟨h1, h2⟩⟩, _⟩, ⟨h4, h5⟩⟩
          simp only [tplC5c0212T, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_false, h1, h2, h4, h5, Bool.not_false, Bool.or_true, Bool.true_or,
            Bool.or_false, Bool.false_or, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and])
    · let perm := mkPerm6 1 4 0 2 3 5 (by decide)
      exact hpullF hq perm (fun _ => false) tplC5c0212H tplC5c0212T domK3_c5c0212
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
          rcases hz with ⟨⟨⟨⟨hf, ⟨h0, h2⟩⟩, _⟩, ⟨h3, h5⟩⟩, _⟩
          simp only [tplC5c0212H, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_false, h0, h2, h3, h5]
          cases h1 : z 1 <;> cases h4 : z 4 <;>
            simp only [h0, h1, h3, h4, hb5, hb7, hb13, Bool.and_true, Bool.true_and,
              Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or, Bool.or_false,
              Bool.false_or] at hf ⊢ <;> first | rfl | cases hf)
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
          rcases hz with ⟨⟨⟨⟨_, _⟩, ⟨h1, h2⟩⟩, _⟩, ⟨h4, h5⟩⟩
          simp only [tplC5c0212T, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_false, h1, h2, h4, h5, Bool.not_false, Bool.or_true, Bool.true_or,
            Bool.or_false, Bool.false_or, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and])
  · cases hb1 : f true false false false <;> cases hb4 : f false false true false
    · let perm := mkPerm6 0 3 1 2 4 5 (by decide)
      exact hpullT hq perm (fun _ => true) tplC5c0212H tplC5c0212T domK3_c5c0212
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
          rcases hz with ⟨⟨⟨⟨_, ⟨h0, h2⟩⟩, _⟩, ⟨h3, h5⟩⟩, _⟩
          simp only [tplC5c0212T, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_true, h0, h2, h3, h5, Bool.not_true, Bool.not_false, Bool.or_true, Bool.true_or,
            Bool.or_false, Bool.false_or, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and])
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
          rcases hz with ⟨⟨⟨⟨hf, _⟩, ⟨h1, h2⟩⟩, _⟩, ⟨h4, h5⟩⟩
          simp only [tplC5c0212H, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_true, h1, h2, h4, h5]
          cases h0 : z 0 <;> cases h3 : z 3 <;>
            simp only [h0, h1, h3, h4, hb5, Bool.not_true, Bool.not_false, Bool.and_true,
              Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or,
              Bool.or_false, Bool.false_or] at hf ⊢ <;> first | rfl | cases hf)
    · let perm := mkPerm6 0 2 1 3 4 5 (by decide)
      exact hpullT hq perm (fun _ => true) tplC5c0212H tplC5c0212T domK3_c5c0212
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
          rcases hz with ⟨⟨⟨⟨_, ⟨h0, h2⟩⟩, _⟩, ⟨h3, h5⟩⟩, _⟩
          simp only [tplC5c0212T, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_true, h0, h2, h3, h5, Bool.not_true, Bool.not_false, Bool.or_true, Bool.true_or,
            Bool.or_false, Bool.false_or, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and])
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
          rcases hz with ⟨⟨⟨⟨hf, _⟩, ⟨h1, h2⟩⟩, _⟩, ⟨h4, h5⟩⟩
          have h3 : z 3 = false := hbool_false fun h3t => by
            have := hm false (z 0) false (z 1) true (z 3) false (z 4)
              (fun h => by cases h) (fun h => by cases h) (fun _ => h3t) (fun h => by cases h) hb4
            rw [hf] at this; cases this
          simp only [tplC5c0212H, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_true, h1, h2, h3, h4, h5, Bool.not_false, Bool.and_true, Bool.true_and,
            Bool.or_true, Bool.true_or])
    · let perm := mkPerm6 3 0 1 2 4 5 (by decide)
      exact hpullT hq perm (fun _ => true) tplC5c0212H tplC5c0212T domK3_c5c0212
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
          rcases hz with ⟨⟨⟨⟨_, ⟨h0, h2⟩⟩, _⟩, ⟨h3, h5⟩⟩, _⟩
          simp only [tplC5c0212T, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_true, h0, h2, h3, h5, Bool.not_true, Bool.not_false, Bool.or_true, Bool.true_or,
            Bool.or_false, Bool.false_or, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and])
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
          rcases hz with ⟨⟨⟨⟨hf, _⟩, ⟨h1, h2⟩⟩, _⟩, ⟨h4, h5⟩⟩
          have h0 : z 0 = false := hbool_false fun h0t => by
            have := hm true (z 0) false (z 1) false (z 3) false (z 4)
              (fun _ => h0t) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hb1
            rw [hf] at this; cases this
          simp only [tplC5c0212H, perm, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.xor_true, h0, h1, h2, h4, h5, Bool.not_false, Bool.and_true, Bool.true_and,
            Bool.or_true, Bool.true_or])
    · let perm := mkPerm6 1 0 2 3 5 4 (by decide)
      let fl : Fin 6 → Bool := fun j => decide (j ≠ 0)
      exact hpullT hq perm fl tplC5c0212H tplC5c0212T domK3_c5c0212
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
          rcases hz with ⟨⟨⟨⟨_, ⟨h0, h2⟩⟩, _⟩, ⟨h3, h5⟩⟩, _⟩
          simp only [tplC5c0212T, perm, fl, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            show decide ((0 : Fin 6) ≠ 0) = false by decide,
            show decide ((1 : Fin 6) ≠ 0) = true by decide,
            show decide ((2 : Fin 6) ≠ 0) = true by decide,
            show decide ((3 : Fin 6) ≠ 0) = true by decide,
            show decide ((4 : Fin 6) ≠ 0) = true by decide,
            show decide ((5 : Fin 6) ≠ 0) = true by decide,
            Bool.xor_false, Bool.xor_true, h0, h2, h3, h5, Bool.not_true, Bool.not_false,
            Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, Bool.and_false,
            Bool.false_and, Bool.and_true, Bool.true_and])
        (fun z hz => by
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
          rcases hz with ⟨⟨⟨⟨hf, _⟩, ⟨h1, h2⟩⟩, _⟩, ⟨h4, h5⟩⟩
          have h0 : z 0 = false := hbool_false fun h0t => by
            have := hm true (z 0) false (z 1) false (z 3) false (z 4)
              (fun _ => h0t) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hb1
            rw [hf] at this; cases this
          have h3 : z 3 = false := hbool_false fun h3t => by
            have := hm false (z 0) false (z 1) true (z 3) false (z 4)
              (fun h => by cases h) (fun h => by cases h) (fun _ => h3t) (fun h => by cases h) hb4
            rw [hf] at this; cases this
          simp only [tplC5c0212H, perm, fl, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            show decide ((0 : Fin 6) ≠ 0) = false by decide,
            show decide ((1 : Fin 6) ≠ 0) = true by decide,
            show decide ((2 : Fin 6) ≠ 0) = true by decide,
            show decide ((3 : Fin 6) ≠ 0) = true by decide,
            show decide ((4 : Fin 6) ≠ 0) = true by decide,
            show decide ((5 : Fin 6) ≠ 0) = true by decide,
            Bool.xor_false, Bool.xor_true, h0, h1, h2, h3, h4, h5, Bool.not_false,
            Bool.and_true, Bool.true_and, Bool.or_true, Bool.true_or])

private lemma bow_swap12 (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (f : Bool → Bool → Bool → Bool → Bool) (c1 c2 c3 c4 : Bool)
    (h : DomK3 (eval6 (fun j => q (mkPerm6 3 4 5 0 1 2 (by decide) j)) fun w => f (w 3) (w 4) (w 0) (w 1) && gate2 c3 (w 0) (w 2) && gate2 c4 (w 1) (w 2) && gate2 c1 (w 3) (w 5) && gate2 c2 (w 4) (w 5))
               (eval6 (fun j => q (mkPerm6 3 4 5 0 1 2 (by decide) j)) fun w => (!f (w 3) (w 4) (w 0) (w 1)) && !(gate2 c3 (w 0) (w 2)) && !(gate2 c4 (w 1) (w 2)) && !(gate2 c1 (w 3) (w 5)) && !(gate2 c2 (w 4) (w 5)))) :
    DomK3 (eval6 q fun z => f (z 0) (z 1) (z 3) (z 4) && gate2 c1 (z 0) (z 2) && gate2 c2 (z 1) (z 2) && gate2 c3 (z 3) (z 5) && gate2 c4 (z 4) (z 5))
          (eval6 q fun z => (!f (z 0) (z 1) (z 3) (z 4)) && !(gate2 c1 (z 0) (z 2)) && !(gate2 c2 (z 1) (z 2)) && !(gate2 c3 (z 3) (z 5)) && !(gate2 c4 (z 4) (z 5))) :=
  eval6_pull_domK3 hq (mkPerm6 3 4 5 0 1 2 (by decide)) (fun _ => false) _ _ h
    (fun z hz => by simp only [mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Bool.xor_false, Bool.and_eq_true] at hz ⊢; tauto)
    (fun z hz => by simp only [mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Bool.xor_false, Bool.and_eq_true] at hz ⊢; tauto)

private lemma bow_flipA (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (f : Bool → Bool → Bool → Bool → Bool) (c1 c2 c3 c4 : Bool)
    (h : DomK3 (eval6 (fun j => q (mkPerm6 1 0 2 3 4 5 (by decide) j)) fun w => f (w 1) (w 0) (w 3) (w 4) && gate2 c2 (w 0) (w 2) && gate2 c1 (w 1) (w 2) && gate2 c3 (w 3) (w 5) && gate2 c4 (w 4) (w 5))
               (eval6 (fun j => q (mkPerm6 1 0 2 3 4 5 (by decide) j)) fun w => (!f (w 1) (w 0) (w 3) (w 4)) && !(gate2 c2 (w 0) (w 2)) && !(gate2 c1 (w 1) (w 2)) && !(gate2 c3 (w 3) (w 5)) && !(gate2 c4 (w 4) (w 5)))) :
    DomK3 (eval6 q fun z => f (z 0) (z 1) (z 3) (z 4) && gate2 c1 (z 0) (z 2) && gate2 c2 (z 1) (z 2) && gate2 c3 (z 3) (z 5) && gate2 c4 (z 4) (z 5))
          (eval6 q fun z => (!f (z 0) (z 1) (z 3) (z 4)) && !(gate2 c1 (z 0) (z 2)) && !(gate2 c2 (z 1) (z 2)) && !(gate2 c3 (z 3) (z 5)) && !(gate2 c4 (z 4) (z 5))) :=
  eval6_pull_domK3 hq (mkPerm6 1 0 2 3 4 5 (by decide)) (fun _ => false) _ _ h
    (fun z hz => by simp only [mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Bool.xor_false, Bool.and_eq_true] at hz ⊢; tauto)
    (fun z hz => by simp only [mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Bool.xor_false, Bool.and_eq_true] at hz ⊢; tauto)

private lemma bow_flipB (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (f : Bool → Bool → Bool → Bool → Bool) (c1 c2 c3 c4 : Bool)
    (h : DomK3 (eval6 (fun j => q (mkPerm6 0 1 2 4 3 5 (by decide) j)) fun w => f (w 0) (w 1) (w 4) (w 3) && gate2 c1 (w 0) (w 2) && gate2 c2 (w 1) (w 2) && gate2 c4 (w 3) (w 5) && gate2 c3 (w 4) (w 5))
               (eval6 (fun j => q (mkPerm6 0 1 2 4 3 5 (by decide) j)) fun w => (!f (w 0) (w 1) (w 4) (w 3)) && !(gate2 c1 (w 0) (w 2)) && !(gate2 c2 (w 1) (w 2)) && !(gate2 c4 (w 3) (w 5)) && !(gate2 c3 (w 4) (w 5)))) :
    DomK3 (eval6 q fun z => f (z 0) (z 1) (z 3) (z 4) && gate2 c1 (z 0) (z 2) && gate2 c2 (z 1) (z 2) && gate2 c3 (z 3) (z 5) && gate2 c4 (z 4) (z 5))
          (eval6 q fun z => (!f (z 0) (z 1) (z 3) (z 4)) && !(gate2 c1 (z 0) (z 2)) && !(gate2 c2 (z 1) (z 2)) && !(gate2 c3 (z 3) (z 5)) && !(gate2 c4 (z 4) (z 5))) :=
  eval6_pull_domK3 hq (mkPerm6 0 1 2 4 3 5 (by decide)) (fun _ => false) _ _ h
    (fun z hz => by simp only [mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Bool.xor_false, Bool.and_eq_true] at hz ⊢; tauto)
    (fun z hz => by simp only [mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Bool.xor_false, Bool.and_eq_true] at hz ⊢; tauto)

private lemma bow_dual_ev (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (f : Bool → Bool → Bool → Bool → Bool) (c1 c2 c3 c4 : Bool)
    (h : DomK3 (eval6 (fun j => 1 - q j) fun w => dual4 f (w 0) (w 1) (w 3) (w 4) && gate2 (!c1) (w 0) (w 2) && gate2 (!c2) (w 1) (w 2) && gate2 (!c3) (w 3) (w 5) && gate2 (!c4) (w 4) (w 5))
               (eval6 (fun j => 1 - q j) fun w => (!dual4 f (w 0) (w 1) (w 3) (w 4)) && !(gate2 (!c1) (w 0) (w 2)) && !(gate2 (!c2) (w 1) (w 2)) && !(gate2 (!c3) (w 3) (w 5)) && !(gate2 (!c4) (w 4) (w 5)))) :
    DomK3 (eval6 q fun z => f (z 0) (z 1) (z 3) (z 4) && gate2 c1 (z 0) (z 2) && gate2 c2 (z 1) (z 2) && gate2 c3 (z 3) (z 5) && gate2 c4 (z 4) (z 5))
          (eval6 q fun z => (!f (z 0) (z 1) (z 3) (z 4)) && !(gate2 c1 (z 0) (z 2)) && !(gate2 c2 (z 1) (z 2)) && !(gate2 c3 (z 3) (z 5)) && !(gate2 c4 (z 4) (z 5))) :=
  eval6_pull_domK3_swap hq (Equiv.refl _) (fun _ => true) _ _ h
    (fun z hz => by
      simp only [dual4, gate2_not, not_gate2_not, Equiv.refl_apply, Bool.xor_true, Bool.not_not]
      exact hz)
    (fun z hz => by
      simp only [dual4, gate2_not, not_gate2_not, Equiv.refl_apply, Bool.xor_true, Bool.not_not]
      exact hz)

/-- Exhaustive 20-leaf `Bowtie` dominance theorem for ALL non-constant monotone 4-bit gates
on center `v0` and ALL `(AND/OR)` combinations on `v1, v2, v3, v4`.
Edges: `0:(0,1), 1:(0,2), 2:(1,2), 3:(0,3), 4:(0,4), 5:(3,4)`. -/
lemma bowtie_nc_domK3 (p : Fin 6 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (g0 : Bool → Bool → Bool → Bool → Bool)
    (hm0 : ∀ a a' b b' c c' d d',
      (a = true → a' = true) → (b = true → b' = true) →
      (c = true → c' = true) → (d = true → d' = true) →
      g0 a b c d = true → g0 a' b' c' d' = true)
    (hf0 : g0 false false false false = false)
    (hf1 : g0 true true true true = true)
    (o1 o2 o3 o4 : Bool) :
    let gate2 (o x y : Bool) := if o then x || y else x && y
    let H := fun z : Fin 6 → Bool =>
      g0 (z 0) (z 1) (z 3) (z 4) && gate2 o1 (z 0) (z 2) && gate2 o2 (z 1) (z 2) &&
        gate2 o3 (z 3) (z 5) && gate2 o4 (z 4) (z 5)
    let T := fun z : Fin 6 → Bool =>
      (!g0 (z 0) (z 1) (z 3) (z 4)) && (!gate2 o1 (z 0) (z 2)) && (!gate2 o2 (z 1) (z 2)) &&
        (!gate2 o3 (z 3) (z 5)) && (!gate2 o4 (z 4) (z 5))
    DomK3 (eval6 p H) (eval6 p T) := by
  change DomK3
    (eval6 p fun z => g0 (z 0) (z 1) (z 3) (z 4) && gate2 o1 (z 0) (z 2) && gate2 o2 (z 1) (z 2) && gate2 o3 (z 3) (z 5) && gate2 o4 (z 4) (z 5))
    (eval6 p fun z => (!g0 (z 0) (z 1) (z 3) (z 4)) && !(gate2 o1 (z 0) (z 2)) && !(gate2 o2 (z 1) (z 2)) && !(gate2 o3 (z 3) (z 5)) && !(gate2 o4 (z 4) (z 5)))
  have hm : Mono4 g0 := hm0
  cases o1 <;> cases o2 <;> cases o3 <;> cases o4
  · exact bow_AAAA p hp g0 hf1
  · exact bow_AAAO p hp g0 hm
  · exact bow_flipB p hp g0 false false true false
      (bow_AAAO _ (fun _ => hp _) (fun a b c d => g0 a b d c) (mono4_fB hm))
  · exact bow_AAOO p hp g0
  · exact bow_swap12 p hp g0 false true false false
      (bow_AAAO _ (fun _ => hp _) (fun a b c d => g0 c d a b) (mono4_s12 hm))
  · exact bow_AOAO p hp g0 hm
  · exact bow_flipB p hp g0 false true true false
      (bow_AOAO _ (fun _ => hp _) (fun a b c d => g0 a b d c) (mono4_fB hm))
  · exact bow_dual_ev p hp g0 false true true true
      (bow_swap12 (fun j => 1 - p j) (h1q_mem hp) (dual4 g0) true false false false
        (bow_flipB _ (fun _ => h1q_mem hp _) (fun a b c d => dual4 g0 c d a b) false false true false
          (bow_AAAO _ (fun _ => h1q_mem hp _) (fun a b c d => dual4 g0 d c a b) (mono4_fB (mono4_s12 (dual4_mono hm))))))
  · exact bow_swap12 p hp g0 true false false false
      (bow_flipB _ (fun _ => hp _) (fun a b c d => g0 c d a b) false false true false
        (bow_AAAO _ (fun _ => hp _) (fun a b c d => g0 d c a b) (mono4_fB (mono4_s12 hm))))
  · exact bow_flipA p hp g0 true false false true
      (bow_AOAO _ (fun _ => hp _) (fun a b c d => g0 b a c d) (mono4_fA hm))
  · exact bow_flipA p hp g0 true false true false
      (bow_flipB _ (fun _ => hp _) (fun a b c d => g0 b a c d) false true true false
        (bow_AOAO _ (fun _ => hp _) (fun a b c d => g0 b a d c) (mono4_fB (mono4_fA hm))))
  · exact bow_dual_ev p hp g0 true false true true
      (bow_swap12 (fun j => 1 - p j) (h1q_mem hp) (dual4 g0) false true false false
        (bow_AAAO _ (fun _ => h1q_mem hp _) (fun a b c d => dual4 g0 c d a b) (mono4_s12 (dual4_mono hm))))
  · exact bow_swap12 p hp g0 true true false false
      (bow_AAOO _ (fun _ => hp _) (fun a b c d => g0 c d a b))
  · exact bow_dual_ev p hp g0 true true false true
      (bow_flipB (fun j => 1 - p j) (h1q_mem hp) (dual4 g0) false false true false
        (bow_AAAO _ (fun _ => h1q_mem hp _) (fun a b c d => dual4 g0 a b d c) (mono4_fB (dual4_mono hm))))
  · exact bow_dual_ev p hp g0 true true true false
      (bow_AAAO (fun j => 1 - p j) (h1q_mem hp) (dual4 g0) (dual4_mono hm))
  · exact bow_dual_ev p hp g0 true true true true
      (bow_AAAA (fun j => 1 - p j) (h1q_mem hp) (dual4 g0) (by dsimp only [dual4]; simp [hf0]))

private lemma c5c_cert12 {q : Fin 6 → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    {Hq Tq : (Fin 6 → Bool) → Bool}
    (hH : ∀ z, Hq z = true → tplC5cAndH (fun j => z (mkPerm6 5 0 4 1 2 3 (by decide) j)) = true)
    (hT : ∀ z, Tq z = true → tplC5cAndT (fun j => z (mkPerm6 5 0 4 1 2 3 (by decide) j)) = true) :
    DomK3 (eval6 q Hq) (eval6 q Tq) :=
  hpullF hq (mkPerm6 5 0 4 1 2 3 (by decide)) (fun _ => false) tplC5cAndH tplC5cAndT domK3_c5cAnd
    (by simpa using hH) (by simpa using hT)

private lemma c5c_cert5 {q : Fin 6 → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    {Hq Tq : (Fin 6 → Bool) → Bool}
    (hH : ∀ z, Hq z = true → tplC5AAAAA_H z = true)
    (hT : ∀ z, Tq z = true → tplC5AAAAA_T z = true) :
    DomK3 (eval6 q Hq) (eval6 q Tq) :=
  hpullF hq (Equiv.refl _) (fun _ => false) tplC5AAAAA_H tplC5AAAAA_T domK3_c5AAAAA
    (by simpa using hH) (by simpa using hT)

private lemma c5c_cert0 {q : Fin 6 → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    {Hq Tq : (Fin 6 → Bool) → Bool}
    (hH : ∀ z, Hq z = true → tplAOO1H z = true)
    (hT : ∀ z, Tq z = true → tplAOO1T z = true) :
    DomK3 (eval6 q Hq) (eval6 q Tq) :=
  hpullF hq (Equiv.refl _) (fun _ => false) tplAOO1H tplAOO1T domK3_aoo1
    (by simpa using hH) (by simpa using hT)

private lemma c5c_cert1 {q : Fin 6 → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    {Hq Tq : (Fin 6 → Bool) → Bool}
    (hH : ∀ z, Hq z = true → tplAOO1H (fun j => z (mkPerm6 0 1 4 2 3 5 (by decide) j)) = true)
    (hT : ∀ z, Tq z = true → tplAOO1T (fun j => z (mkPerm6 0 1 4 2 3 5 (by decide) j)) = true) :
    DomK3 (eval6 q Hq) (eval6 q Tq) :=
  hpullF hq (mkPerm6 0 1 4 2 3 5 (by decide)) (fun _ => false) tplAOO1H tplAOO1T domK3_aoo1
    (by simpa using hH) (by simpa using hT)

private lemma c5c_cert2 {q : Fin 6 → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    {Hq Tq : (Fin 6 → Bool) → Bool}
    (hH : ∀ z, Hq z = true → tplAOO2H z = true)
    (hT : ∀ z, Tq z = true → tplAOO2T z = true) :
    DomK3 (eval6 q Hq) (eval6 q Tq) :=
  hpullF hq (Equiv.refl _) (fun _ => false) tplAOO2H tplAOO2T domK3_aoo2
    (by simpa using hH) (by simpa using hT)

private lemma c5c_cert3 {q : Fin 6 → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    {Hq Tq : (Fin 6 → Bool) → Bool}
    (hH : ∀ z, Hq z = true → tplAOO2H (fun j => z (mkPerm6 1 0 4 3 2 5 (by decide) j)) = true)
    (hT : ∀ z, Tq z = true → tplAOO2T (fun j => z (mkPerm6 1 0 4 3 2 5 (by decide) j)) = true) :
    DomK3 (eval6 q Hq) (eval6 q Tq) :=
  hpullF hq (mkPerm6 1 0 4 3 2 5 (by decide)) (fun _ => false) tplAOO2H tplAOO2T domK3_aoo2
    (by simpa using hH) (by simpa using hT)

private lemma c5c_cert4 {q : Fin 6 → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    {Hq Tq : (Fin 6 → Bool) → Bool}
    (hH : ∀ z, Hq z = true → tplAOO2T (fun j => !z (mkPerm6 4 3 2 1 0 5 (by decide) j)) = true)
    (hT : ∀ z, Tq z = true → tplAOO2H (fun j => !z (mkPerm6 4 3 2 1 0 5 (by decide) j)) = true) :
    DomK3 (eval6 q Hq) (eval6 q Tq) :=
  hpullT hq (mkPerm6 4 3 2 1 0 5 (by decide)) (fun _ => true) tplAOO2H tplAOO2T domK3_aoo2
    (by simpa using hH) (by simpa using hT)

private lemma c5c_cert7 {q : Fin 6 → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    {Hq Tq : (Fin 6 → Bool) → Bool}
    (hH : ∀ z, Hq z = true → tplC5AAAAA_T (fun j => xor (z j) (decide (j.val < 5))) = true)
    (hT : ∀ z, Tq z = true → tplC5AAAAA_H (fun j => xor (z j) (decide (j.val < 5))) = true) :
    DomK3 (eval6 q Hq) (eval6 q Tq) :=
  hpullT hq (Equiv.refl _) (fun j => decide (j.val < 5)) tplC5AAAAA_H tplC5AAAAA_T domK3_c5AAAAA
    (by simpa using hH) (by simpa using hT)

private lemma c5c_cert8 {q : Fin 6 → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    {Hq Tq : (Fin 6 → Bool) → Bool}
    (hH : ∀ z, Hq z = true → tplC5AAAOO_H (fun j => z (mkPerm6 1 2 0 4 3 5 (by decide) j)) = true)
    (hT : ∀ z, Tq z = true → tplC5AAAOO_T (fun j => z (mkPerm6 1 2 0 4 3 5 (by decide) j)) = true) :
    DomK3 (eval6 q Hq) (eval6 q Tq) :=
  hpullF hq (mkPerm6 1 2 0 4 3 5 (by decide)) (fun _ => false) tplC5AAAOO_H tplC5AAAOO_T domK3_c5AAAOO
    (by simpa using hH) (by simpa using hT)

private lemma c5c_cert11 {q : Fin 6 → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    {Hq Tq : (Fin 6 → Bool) → Bool}
    (hH : ∀ z, Hq z = true → tplC5c0212T (fun j => !z (mkPerm6 5 0 2 1 4 3 (by decide) j)) = true)
    (hT : ∀ z, Tq z = true → tplC5c0212H (fun j => !z (mkPerm6 5 0 2 1 4 3 (by decide) j)) = true) :
    DomK3 (eval6 q Hq) (eval6 q Tq) :=
  hpullT hq (mkPerm6 5 0 2 1 4 3 (by decide)) (fun _ => true) tplC5c0212H tplC5c0212T domK3_c5c0212
    (by simpa using hH) (by simpa using hT)

private lemma c5c_cert13 {q : Fin 6 → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    {Hq Tq : (Fin 6 → Bool) → Bool}
    (hH : ∀ z, Hq z = true → tplK3K2H (fun j => z (mkPerm6 3 0 1 2 5 4 (by decide) j)) = true)
    (hT : ∀ z, Tq z = true → tplK3K2T (fun j => z (mkPerm6 3 0 1 2 5 4 (by decide) j)) = true) :
    DomK3 (eval6 q Hq) (eval6 q Tq) :=
  hpullF hq (mkPerm6 3 0 1 2 5 4 (by decide)) (fun _ => false) tplK3K2H tplK3K2T domK3_k3k2
    (by simpa using hH) (by simpa using hT)

private lemma c5c_AAA (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (f0 f2 : Bool → Bool → Bool → Bool) (m0 : Mono3 f0) (m2 : Mono3 f2)
    (hf0t : f0 true true true = true) (hf2t : f2 true true true = true) :
    DomK3 (eval6 q fun z => f0 (z 0) (z 4) (z 5) && (z 0 && z 1) && f2 (z 1) (z 2) (z 5) && (z 2 && z 3) && (z 3 && z 4))
          (eval6 q fun z => (!f0 (z 0) (z 4) (z 5)) && !(z 0 && z 1) && (!f2 (z 1) (z 2) (z 5)) && !(z 2 && z 3) && !(z 3 && z 4)) := by
  by_cases h5 : f0 true true false = false ∨ f2 true true false = false
  · refine c5c_cert12 hq (fun z hz => ?_) (fun z hz => ?_)
    · simp only [Bool.and_eq_true] at hz
      rcases hz with ⟨⟨⟨⟨hf0, ⟨h0, h1⟩⟩, hf2⟩, ⟨h2, h3⟩⟩, ⟨_, h4⟩⟩
      have h5t : z 5 = true := by
        cases hz5 : z 5
        · exfalso; rcases h5 with h5 | h5
          · rw [h0, h4, hz5, h5] at hf0; cases hf0
          · rw [h1, h2, hz5, h5] at hf2; cases hf2
        · rfl
      simp only [tplC5cAndH, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
        h0, h1, h2, h3, h4, h5t, Bool.and_true]
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz
      rcases hz with ⟨⟨⟨⟨hf0, h01⟩, hf2⟩, h23⟩, h34⟩
      have h045 : (!(z 5 && z 0 && z 4)) = true := by
        cases h0 : z 0 <;> cases h4 : z 4 <;> cases hz5 : z 5
        all_goals first | rfl | (rw [h0, h4, hz5, hf0t] at hf0; cases hf0)
      have h125 : (!(z 5 && z 1 && z 2)) = true := by
        cases h1 : z 1 <;> cases h2 : z 2 <;> cases hz5 : z 5
        all_goals first | rfl | (rw [h1, h2, hz5, hf2t] at hf2; cases hf2)
      have h43 : (!(z 4 && z 3)) = true := by rw [Bool.and_comm, h34]; rfl
      simp only [tplC5cAndT, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
        h045, h01, h125, h23, h43, Bool.not_false, Bool.and_true]
  · push Not at h5
    have ht0 : f0 true true false = true := Bool.eq_true_of_not_eq_false (fun h => h5.1 (by simp [h]))
    have ht2 : f2 true true false = true := Bool.eq_true_of_not_eq_false (fun h => h5.2 (by simp [h]))
    refine c5c_cert5 hq (fun z hz => ?_) (fun z hz => ?_)
    · simp only [Bool.and_eq_true] at hz
      rcases hz with ⟨⟨⟨⟨_, ⟨h0, h1⟩⟩, _⟩, ⟨h2, h3⟩⟩, ⟨_, h4⟩⟩
      simp only [tplC5AAAAA_H, h0, h1, h2, h3, h4, Bool.and_true]
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz
      rcases hz with ⟨⟨⟨⟨hf0, h01⟩, hf2⟩, h23⟩, h34⟩
      have h40 : (!(z 4 && z 0)) = true := by
        cases h0 : z 0 <;> cases h4 : z 4
        · rfl
        · rfl
        · rfl
        · exfalso
          have := m0 true true true true false (z 5) (fun _ => rfl) (fun _ => rfl) (fun h => by cases h) ht0
          rw [h0, h4] at hf0; rw [hf0] at this; cases this
      have h12 : (!(z 1 && z 2)) = true := by
        cases h1 : z 1 <;> cases h2 : z 2
        · rfl
        · rfl
        · rfl
        · exfalso
          have := m2 true true true true false (z 5) (fun _ => rfl) (fun _ => rfl) (fun h => by cases h) ht2
          rw [h1, h2] at hf2; rw [hf2] at this; cases this
      simp only [tplC5AAAAA_T, h01, h12, h23, h34, h40, Bool.not_false, Bool.and_true, Bool.true_and]

private lemma c5c_AAO (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (f0 f2 : Bool → Bool → Bool → Bool) (m0 : Mono3 f0) (m2 : Mono3 f2)
    (hf2t : f2 true true true = true) :
    DomK3 (eval6 q fun z => f0 (z 0) (z 4) (z 5) && (z 0 && z 1) && f2 (z 1) (z 2) (z 5) && (z 2 && z 3) && (z 3 || z 4))
          (eval6 q fun z => (!f0 (z 0) (z 4) (z 5)) && !(z 0 && z 1) && (!f2 (z 1) (z 2) (z 5)) && !(z 2 && z 3) && !(z 3 || z 4)) := by
  cases hg2_2 : f2 false true false
  · cases hg0_5 : f0 true false true
    · cases hg2_3 : f2 true true false
      · refine c5c_cert12 hq (fun z hz => ?_) (fun z hz => ?_)
        · simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
          rcases hz with ⟨⟨⟨⟨hf0, ⟨h0, h1⟩⟩, hf2⟩, ⟨h2, h3⟩⟩, _⟩
          have h4 : z 4 = true := hbool_true fun h4f => by
            cases h5 : z 5
            · have := m0 true true false false false true (fun _ => rfl) (fun h => h) (fun h => by cases h) (by rwa [h0, h4f, h5] at hf0)
              rw [hg0_5] at this; cases this
            · rw [h0, h4f, h5, hg0_5] at hf0; cases hf0
          have h5 : z 5 = true := hbool_true fun h5f => by rw [h1, h2, h5f, hg2_3] at hf2; cases hf2
          simp only [tplC5cAndH, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            h0, h1, h2, h3, h4, h5, Bool.and_true]
        · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
          rcases hz with ⟨⟨⟨⟨_, h01⟩, hf2⟩, h23⟩, ⟨h3, h4⟩⟩
          have h125 : (!(z 5 && z 1 && z 2)) = true := by
            cases h1 : z 1 <;> cases h2 : z 2 <;> cases h5 : z 5
            all_goals first | rfl | (rw [h1, h2, h5, hf2t] at hf2; cases hf2)
          simp only [tplC5cAndT, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            h01, h23, h3, h4, h125, Bool.and_false, Bool.false_and, Bool.not_false,
            Bool.and_true, Bool.true_and]
      · refine c5c_cert5 hq (fun z hz => ?_) (fun z hz => ?_)
        · simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
          rcases hz with ⟨⟨⟨⟨hf0, ⟨h0, h1⟩⟩, _⟩, ⟨h2, h3⟩⟩, _⟩
          have h4 : z 4 = true := hbool_true fun h4f => by
            cases h5 : z 5
            · have := m0 true true false false false true (fun _ => rfl) (fun h => h) (fun h => by cases h) (by rwa [h0, h4f, h5] at hf0)
              rw [hg0_5] at this; cases this
            · rw [h0, h4f, h5, hg0_5] at hf0; cases hf0
          simp only [tplC5AAAAA_H, h0, h1, h2, h3, h4, Bool.and_true]
        · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
          rcases hz with ⟨⟨⟨⟨_, h01⟩, hf2⟩, h23⟩, ⟨h3, h4⟩⟩
          have h12 : (!(z 1 && z 2)) = true := by
            cases h1 : z 1 <;> cases h2 : z 2
            · rfl
            · rfl
            · rfl
            · exfalso
              have := m2 true true true true false (z 5) (fun _ => rfl) (fun _ => rfl) (fun h => by cases h) hg2_3
              rw [h1, h2] at hf2; rw [hf2] at this; cases this
          simp only [tplC5AAAAA_T, h01, h12, h23, h3, h4, Bool.and_false, Bool.false_and,
            Bool.not_false, Bool.and_true, Bool.true_and]
    · cases hg0_1 : f0 true false false
      · cases hg2_3 : f2 true true false
        · refine c5c_cert13 hq (fun z hz => ?_) (fun z hz => ?_)
          · simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
            rcases hz with ⟨⟨⟨⟨_, ⟨h0, h1⟩⟩, hf2⟩, ⟨h2, h3⟩⟩, _⟩
            have h5 : z 5 = true := hbool_true fun h5f => by rw [h1, h2, h5f, hg2_3] at hf2; cases hf2
            simp only [tplK3K2H, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
              h0, h1, h2, h3, h5, Bool.and_true]
          · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
            rcases hz with ⟨⟨⟨⟨hf0, h01⟩, hf2⟩, h23⟩, ⟨h3, h4⟩⟩
            have h025 : (!(z 0 && z 2 && z 5)) = true := by
              cases h0 : z 0 <;> cases h2 : z 2 <;> cases h5 : z 5
              all_goals first | rfl | (rw [h0, h4, h5, hg0_5] at hf0; cases hf0)
            have h125 : (!(z 1 && z 2 && z 5)) = true := by
              cases h1 : z 1 <;> cases h2 : z 2 <;> cases h5 : z 5
              all_goals first | rfl | (rw [h1, h2, h5, hf2t] at hf2; cases hf2)
            simp only [tplK3K2T, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
              h01, h23, h3, h4, h025, h125, Bool.not_false, Bool.and_true, Bool.true_and]
        · refine c5c_cert4 hq (fun z hz => ?_) (fun z hz => ?_)
          · simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
            rcases hz with ⟨⟨⟨⟨hf0, ⟨h0, h1⟩⟩, _⟩, ⟨h2, h3⟩⟩, _⟩
            have h45 : (!(!z 4 && !z 5)) = true := by
              cases h4 : z 4 <;> cases h5 : z 5
              · exfalso; rw [h0, h4, h5, hg0_1] at hf0; cases hf0
              · rfl
              · rfl
              · rfl
            simp only [tplAOO2T, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
              h0, h1, h2, h3, h45, Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_and,
              Bool.or_false, Bool.false_or, Bool.and_true, Bool.true_and]
          · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
            rcases hz with ⟨⟨⟨⟨hf0, h01⟩, hf2⟩, h23⟩, ⟨h3, h4⟩⟩
            simp only [tplAOO2H, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
              h3, h4, Bool.not_false, Bool.and_true, Bool.true_and]
            cases h0 : z 0 <;> cases h1 : z 1 <;> cases h2 : z 2 <;> cases h5 : z 5 <;>
              simp only [h0, h1, h2, h4, h5, hg0_5, hg2_3, hf2t, Bool.not_true, Bool.not_false,
                Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_true,
                Bool.true_or, Bool.or_false, Bool.false_or, Bool.false_eq_true,
                Bool.true_eq_false] at hf0 hf2 h01 h23 ⊢ <;>
              first | rfl | contradiction
      · cases hg2_3 : f2 true true false
        · refine c5c_cert13 hq (fun z hz => ?_) (fun z hz => ?_)
          · simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
            rcases hz with ⟨⟨⟨⟨_, ⟨h0, h1⟩⟩, hf2⟩, ⟨h2, h3⟩⟩, _⟩
            have h5 : z 5 = true := hbool_true fun h5f => by rw [h1, h2, h5f, hg2_3] at hf2; cases hf2
            simp only [tplK3K2H, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
              h0, h1, h2, h3, h5, Bool.and_true]
          · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
            rcases hz with ⟨⟨⟨⟨hf0, h01⟩, hf2⟩, h23⟩, ⟨h3, h4⟩⟩
            have h0f : z 0 = false := hbool_false fun h0t => by
              have := m0 true true false false false (z 5) (fun _ => rfl) (fun h => h) (fun h => by cases h) hg0_1
              rw [h0t, h4] at hf0; rw [hf0] at this; cases this
            have h125 : (!(z 1 && z 2 && z 5)) = true := by
              cases h1 : z 1 <;> cases h2 : z 2 <;> cases h5 : z 5
              all_goals first | rfl | (rw [h1, h2, h5, hf2t] at hf2; cases hf2)
            simp only [tplK3K2T, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
              h0f, h01, h23, h3, h4, h125, Bool.false_and, Bool.not_false, Bool.and_true, Bool.true_and]
        · refine c5c_cert8 hq (fun z hz => ?_) (fun z hz => ?_)
          · simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
            rcases hz with ⟨⟨⟨⟨_, ⟨h0, h1⟩⟩, _⟩, ⟨h2, h3⟩⟩, _⟩
            simp only [tplC5AAAOO_H, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
              h0, h1, h2, h3, Bool.and_true, Bool.or_true, Bool.true_or]
          · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
            rcases hz with ⟨⟨⟨⟨hf0, _⟩, hf2⟩, h23⟩, ⟨h3, h4⟩⟩
            have h0 : z 0 = false := hbool_false fun h0t => by
              have := m0 true true false false false (z 5) (fun _ => rfl) (fun h => h) (fun h => by cases h) hg0_1
              rw [h0t, h4] at hf0; rw [hf0] at this; cases this
            have h12 : (!(z 1 && z 2)) = true := by
              cases h1 : z 1 <;> cases h2 : z 2
              · rfl
              · rfl
              · rfl
              · exfalso
                have := m2 true true true true false (z 5) (fun _ => rfl) (fun _ => rfl) (fun h => by cases h) hg2_3
                rw [h1, h2] at hf2; rw [hf2] at this; cases this
            simp only [tplC5AAAOO_T, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
              h0, h3, h4, h12, h23, Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false,
              Bool.not_false, Bool.and_true, Bool.true_and]
  · refine c5c_cert0 hq (fun z hz => ?_) (fun z hz => ?_)
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
      rcases hz with ⟨⟨⟨⟨_, ⟨h0, h1⟩⟩, _⟩, ⟨h2, _⟩⟩, h34⟩
      simp only [tplAOO1H, h0, h1, h2, Bool.and_true, Bool.true_and, Bool.or_eq_true]
      exact h34
    · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
      rcases hz with ⟨⟨⟨⟨_, h01⟩, hf2⟩, _⟩, ⟨h3, h4⟩⟩
      have h2 : z 2 = false := hbool_false fun h2t => by
        have := m2 false (z 1) true true false (z 5) (fun h => by cases h) (fun _ => rfl) (fun h => by cases h) hg2_2
        rw [h2t] at hf2; rw [hf2] at this; cases this
      simp only [tplAOO1T, h2, h3, h4, h01, Bool.false_or, Bool.or_false, Bool.not_false,
        Bool.and_true, Bool.true_and]

private lemma c5c_AOO (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (f0 f2 : Bool → Bool → Bool → Bool) (m0 : Mono3 f0) (m2 : Mono3 f2) :
    DomK3 (eval6 q fun z => f0 (z 0) (z 4) (z 5) && (z 0 && z 1) && f2 (z 1) (z 2) (z 5) && (z 2 || z 3) && (z 3 || z 4))
          (eval6 q fun z => (!f0 (z 0) (z 4) (z 5)) && !(z 0 && z 1) && (!f2 (z 1) (z 2) (z 5)) && !(z 2 || z 3) && !(z 3 || z 4)) := by
  cases hg2_5 : f2 true false true
  · refine c5c_cert0 hq (fun z hz => ?_) (fun z hz => ?_)
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
      rcases hz with ⟨⟨⟨⟨_, ⟨h0, h1⟩⟩, hf2⟩, _⟩, h34⟩
      have h2 : z 2 = true := hbool_true fun h2f => by
        cases h5 : z 5
        · have := m2 true true false false false true (fun _ => rfl) (fun h => h) (fun h => by cases h) (by rwa [h1, h2f, h5] at hf2)
          rw [hg2_5] at this; cases this
        · rw [h1, h2f, h5, hg2_5] at hf2; cases hf2
      simp only [tplAOO1H, h0, h1, h2, Bool.and_true, Bool.true_and, Bool.or_eq_true]
      exact h34
    · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
      rcases hz with ⟨⟨⟨⟨_, h01⟩, _⟩, ⟨h2, h3⟩⟩, ⟨_, h4⟩⟩
      simp only [tplAOO1T, h2, h3, h4, h01, Bool.false_or, Bool.or_false, Bool.not_false,
        Bool.and_true, Bool.true_and]
  · cases hg0_5 : f0 true false true
    · refine c5c_cert1 hq (fun z hz => ?_) (fun z hz => ?_)
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
        rcases hz with ⟨⟨⟨⟨hf0, ⟨h0, h1⟩⟩, _⟩, h23⟩, _⟩
        have h4 : z 4 = true := hbool_true fun h4f => by
          cases h5 : z 5
          · have := m0 true true false false false true (fun _ => rfl) (fun h => h) (fun h => by cases h) (by rwa [h0, h4f, h5] at hf0)
            rw [hg0_5] at this; cases this
          · rw [h0, h4f, h5, hg0_5] at hf0; cases hf0
        simp only [tplAOO1H, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
          h0, h1, h4, Bool.and_true, Bool.true_and, Bool.or_eq_true]
        exact h23
      · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
        rcases hz with ⟨⟨⟨⟨_, h01⟩, _⟩, ⟨h2, h3⟩⟩, ⟨_, h4⟩⟩
        simp only [tplAOO1T, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
          h2, h3, h4, h01, Bool.false_or, Bool.or_false, Bool.not_false, Bool.and_true, Bool.true_and]
    · cases hg0_1 : f0 true false false <;> cases hg2_1 : f2 true false false
      · refine c5c_cert11 hq (fun z hz => ?_) (fun z hz => ?_)
        · simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
          rcases hz with ⟨⟨⟨⟨hf0, ⟨h0, h1⟩⟩, hf2⟩, h23⟩, h34⟩
          simp only [tplC5c0212T, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            Bool.not_not, h0, h1]
          cases h2 : z 2 <;> cases h3 : z 3 <;> cases h4 : z 4 <;> cases h5 : z 5 <;>
            simp only [h0, h1, h2, h3, h4, h5, hg0_1, hg2_1, Bool.not_true, Bool.not_false,
              Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_true,
              Bool.true_or, Bool.or_false, Bool.false_or, Bool.false_eq_true,
              Bool.true_eq_false, or_self] at hf0 hf2 h23 h34 ⊢ <;>
            first | rfl | contradiction
        · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
          rcases hz with ⟨⟨⟨⟨hf0, h01⟩, hf2⟩, ⟨h2, h3⟩⟩, ⟨_, h4⟩⟩
          simp only [tplC5c0212H, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            h2, h3, h4, Bool.not_false, Bool.and_true, Bool.true_and]
          cases h0 : z 0 <;> cases h1 : z 1 <;> cases h5 : z 5 <;>
            simp only [h0, h1, h2, h4, h5, hg0_5, hg2_5, Bool.not_true, Bool.not_false,
              Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_true,
              Bool.true_or, Bool.or_false, Bool.false_or, Bool.false_eq_true,
              Bool.true_eq_false] at hf0 hf2 h01 ⊢ <;>
            first | rfl | contradiction
      · refine c5c_cert2 hq (fun z hz => ?_) (fun z hz => ?_)
        · simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
          rcases hz with ⟨⟨⟨⟨hf0, ⟨h0, h1⟩⟩, _⟩, h23⟩, h34⟩
          simp only [tplAOO2H, h0, h1]
          cases h2 : z 2 <;> cases h3 : z 3 <;> cases h4 : z 4 <;> cases h5 : z 5 <;>
            simp only [h0, h2, h3, h4, h5, hg0_1, Bool.and_true, Bool.true_and, Bool.and_false,
              Bool.false_and, Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or,
              Bool.false_eq_true, Bool.true_eq_false, or_self] at hf0 h23 h34 ⊢ <;>
            first | rfl | contradiction
        · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
          rcases hz with ⟨⟨⟨⟨hf0, _⟩, hf2⟩, ⟨h2, h3⟩⟩, ⟨_, h4⟩⟩
          have h1 : z 1 = false := hbool_false fun h1t => by
            have := m2 true true false false false (z 5) (fun _ => rfl) (fun h => h) (fun h => by cases h) hg2_1
            rw [h1t, h2] at hf2; rw [hf2] at this; cases this
          have h05 : (!(z 0 && z 5)) = true := by
            cases h0 : z 0 <;> cases h5 : z 5
            · rfl
            · rfl
            · rfl
            · exfalso; rw [h0, h4, h5, hg0_5] at hf0; cases hf0
          simp only [tplAOO2T, h1, h2, h3, h4, h05, Bool.false_and, Bool.and_false,
            Bool.false_or, Bool.or_false, Bool.not_false, Bool.and_true, Bool.true_and]
      · refine c5c_cert3 hq (fun z hz => ?_) (fun z hz => ?_)
        · simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
          rcases hz with ⟨⟨⟨⟨_, ⟨h0, h1⟩⟩, hf2⟩, h23⟩, h34⟩
          simp only [tplAOO2H, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, h0, h1]
          cases h2 : z 2 <;> cases h3 : z 3 <;> cases h4 : z 4 <;> cases h5 : z 5 <;>
            simp only [h1, h2, h3, h4, h5, hg2_1, Bool.and_true, Bool.true_and, Bool.and_false,
              Bool.false_and, Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or,
              Bool.false_eq_true, Bool.true_eq_false, or_self] at hf2 h23 h34 ⊢ <;>
            first | rfl | contradiction
        · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
          rcases hz with ⟨⟨⟨⟨hf0, _⟩, hf2⟩, ⟨h2, h3⟩⟩, ⟨_, h4⟩⟩
          have h0 : z 0 = false := hbool_false fun h0t => by
            have := m0 true true false false false (z 5) (fun _ => rfl) (fun h => h) (fun h => by cases h) hg0_1
            rw [h0t, h4] at hf0; rw [hf0] at this; cases this
          have h15 : (!(z 1 && z 5)) = true := by
            cases h1 : z 1 <;> cases h5 : z 5
            · rfl
            · rfl
            · rfl
            · exfalso; rw [h1, h2, h5, hg2_5] at hf2; cases hf2
          simp only [tplAOO2T, mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
            h0, h2, h3, h4, h15, Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false,
            Bool.not_false, Bool.and_true, Bool.true_and]
      · refine c5c_cert7 hq (fun z hz => ?_) (fun z hz => ?_)
        · simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
          rcases hz with ⟨⟨⟨⟨_, ⟨h0, h1⟩⟩, _⟩, h23⟩, h34⟩
          simp only [tplC5AAAAA_T,
            show decide ((0 : Fin 6).val < 5) = true by decide,
            show decide ((1 : Fin 6).val < 5) = true by decide,
            show decide ((2 : Fin 6).val < 5) = true by decide,
            show decide ((3 : Fin 6).val < 5) = true by decide,
            show decide ((4 : Fin 6).val < 5) = true by decide,
            Bool.xor_true, h0, h1]
          cases h2 : z 2 <;> cases h3 : z 3 <;> cases h4 : z 4 <;>
            simp only [h2, h3, h4, Bool.not_true, Bool.not_false, Bool.and_true, Bool.true_and,
              Bool.and_false, Bool.false_and, Bool.false_eq_true, Bool.true_eq_false, or_self] at h23 h34 ⊢ <;>
            first | rfl | contradiction
        · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
          rcases hz with ⟨⟨⟨⟨hf0, _⟩, hf2⟩, ⟨h2, h3⟩⟩, ⟨_, h4⟩⟩
          have h0 : z 0 = false := hbool_false fun h0t => by
            have := m0 true true false false false (z 5) (fun _ => rfl) (fun h => h) (fun h => by cases h) hg0_1
            rw [h0t, h4] at hf0; rw [hf0] at this; cases this
          have h1 : z 1 = false := hbool_false fun h1t => by
            have := m2 true true false false false (z 5) (fun _ => rfl) (fun h => h) (fun h => by cases h) hg2_1
            rw [h1t, h2] at hf2; rw [hf2] at this; cases this
          simp only [tplC5AAAAA_H,
            show decide ((0 : Fin 6).val < 5) = true by decide,
            show decide ((1 : Fin 6).val < 5) = true by decide,
            show decide ((2 : Fin 6).val < 5) = true by decide,
            show decide ((3 : Fin 6).val < 5) = true by decide,
            show decide ((4 : Fin 6).val < 5) = true by decide,
            Bool.xor_true, h0, h1, h2, h3, h4, Bool.not_false, Bool.and_true]

private lemma c5c_swap (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (f0 f2 : Bool → Bool → Bool → Bool) (c1 c3 c4 : Bool)
    (h : DomK3 (eval6 (fun j => q (mkPerm6 1 0 4 3 2 5 (by decide) j)) fun w => f2 (w 0) (w 4) (w 5) && gate2 c1 (w 0) (w 1) && f0 (w 1) (w 2) (w 5) && gate2 c4 (w 2) (w 3) && gate2 c3 (w 3) (w 4))
               (eval6 (fun j => q (mkPerm6 1 0 4 3 2 5 (by decide) j)) fun w => (!f2 (w 0) (w 4) (w 5)) && !(gate2 c1 (w 0) (w 1)) && (!f0 (w 1) (w 2) (w 5)) && !(gate2 c4 (w 2) (w 3)) && !(gate2 c3 (w 3) (w 4)))) :
    DomK3 (eval6 q fun z => f0 (z 0) (z 4) (z 5) && gate2 c1 (z 0) (z 1) && f2 (z 1) (z 2) (z 5) && gate2 c3 (z 2) (z 3) && gate2 c4 (z 3) (z 4))
          (eval6 q fun z => (!f0 (z 0) (z 4) (z 5)) && !(gate2 c1 (z 0) (z 1)) && (!f2 (z 1) (z 2) (z 5)) && !(gate2 c3 (z 2) (z 3)) && !(gate2 c4 (z 3) (z 4))) :=
  eval6_pull_domK3 hq (mkPerm6 1 0 4 3 2 5 (by decide)) (fun _ => false) _ _ h
    (fun z hz => by
      simp only [mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Bool.xor_false,
        Bool.and_eq_true] at hz ⊢
      rw [gate2_comm c1 (z 1) (z 0), gate2_comm c4 (z 4) (z 3), gate2_comm c3 (z 3) (z 2)]
      tauto)
    (fun z hz => by
      simp only [mkPerm6_apply, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Bool.xor_false,
        Bool.and_eq_true] at hz ⊢
      rw [gate2_comm c1 (z 1) (z 0), gate2_comm c4 (z 4) (z 3), gate2_comm c3 (z 3) (z 2)]
      tauto)

private lemma c5c_dual_ev (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (f0 f2 : Bool → Bool → Bool → Bool) (c1 c3 c4 : Bool)
    (h : DomK3 (eval6 (fun j => 1 - q j) fun w => dual3 f0 (w 0) (w 4) (w 5) && gate2 (!c1) (w 0) (w 1) && dual3 f2 (w 1) (w 2) (w 5) && gate2 (!c3) (w 2) (w 3) && gate2 (!c4) (w 3) (w 4))
               (eval6 (fun j => 1 - q j) fun w => (!dual3 f0 (w 0) (w 4) (w 5)) && !(gate2 (!c1) (w 0) (w 1)) && (!dual3 f2 (w 1) (w 2) (w 5)) && !(gate2 (!c3) (w 2) (w 3)) && !(gate2 (!c4) (w 3) (w 4)))) :
    DomK3 (eval6 q fun z => f0 (z 0) (z 4) (z 5) && gate2 c1 (z 0) (z 1) && f2 (z 1) (z 2) (z 5) && gate2 c3 (z 2) (z 3) && gate2 c4 (z 3) (z 4))
          (eval6 q fun z => (!f0 (z 0) (z 4) (z 5)) && !(gate2 c1 (z 0) (z 1)) && (!f2 (z 1) (z 2) (z 5)) && !(gate2 c3 (z 2) (z 3)) && !(gate2 c4 (z 3) (z 4))) :=
  eval6_pull_domK3_swap hq (Equiv.refl _) (fun _ => true) _ _ h
    (fun z hz => by
      simp only [dual3, gate2_not, not_gate2_not, Equiv.refl_apply, Bool.xor_true, Bool.not_not]
      exact hz)
    (fun z hz => by
      simp only [dual3, gate2_not, not_gate2_not, Equiv.refl_apply, Bool.xor_true, Bool.not_not]
      exact hz)

/-- Exhaustive 14-leaf `C₅ + chord` dominance theorem for ALL monotone 3-bit gates on `v0, v2`
and ALL `(AND/OR)` combinations on `v1, v3, v4`.
Edges: `0:(0,1), 1:(1,2), 2:(2,3), 3:(3,4), 4:(4,0), 5:(0,2)`. -/
lemma c5c_nc_domK3 (p : Fin 6 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (g0 g2 : Bool → Bool → Bool → Bool)
    (hm0 : ∀ a a' b b' c c', (a = true → a' = true) → (b = true → b' = true) →
      (c = true → c' = true) → g0 a b c = true → g0 a' b' c' = true)
    (hm2 : ∀ a a' b b' c c', (a = true → a' = true) → (b = true → b' = true) →
      (c = true → c' = true) → g2 a b c = true → g2 a' b' c' = true)
    (hf0_0 : g0 false false false = false) (hf0_1 : g0 true true true = true)
    (hf2_0 : g2 false false false = false) (hf2_1 : g2 true true true = true)
    (o1 o3 o4 : Bool) :
    let gate2 (o x y : Bool) := if o then x || y else x && y
    let H := fun z : Fin 6 → Bool =>
      g0 (z 0) (z 4) (z 5) && gate2 o1 (z 0) (z 1) && g2 (z 1) (z 2) (z 5) &&
        gate2 o3 (z 2) (z 3) && gate2 o4 (z 3) (z 4)
    let T := fun z : Fin 6 → Bool =>
      (!g0 (z 0) (z 4) (z 5)) && (!gate2 o1 (z 0) (z 1)) && (!g2 (z 1) (z 2) (z 5)) &&
        (!gate2 o3 (z 2) (z 3)) && (!gate2 o4 (z 3) (z 4))
    DomK3 (eval6 p H) (eval6 p T) := by
  change DomK3
    (eval6 p fun z => g0 (z 0) (z 4) (z 5) && gate2 o1 (z 0) (z 1) && g2 (z 1) (z 2) (z 5) && gate2 o3 (z 2) (z 3) && gate2 o4 (z 3) (z 4))
    (eval6 p fun z => (!g0 (z 0) (z 4) (z 5)) && !(gate2 o1 (z 0) (z 1)) && (!g2 (z 1) (z 2) (z 5)) && !(gate2 o3 (z 2) (z 3)) && !(gate2 o4 (z 3) (z 4)))
  have m0 : Mono3 g0 := hm0
  have m2 : Mono3 g2 := hm2
  cases o1 <;> cases o3 <;> cases o4
  · exact c5c_AAA p hp g0 g2 m0 m2 hf0_1 hf2_1
  · exact c5c_AAO p hp g0 g2 m0 m2 hf2_1
  · exact c5c_swap p hp g0 g2 false true false (c5c_AAO _ (fun _ => hp _) g2 g0 m2 m0 hf0_1)
  · exact c5c_AOO p hp g0 g2 m0 m2
  · exact c5c_dual_ev p hp g0 g2 true false false (c5c_AOO _ (h1q_mem hp) _ _ (dual3_mono m0) (dual3_mono m2))
  · exact c5c_dual_ev p hp g0 g2 true false true (c5c_swap _ (h1q_mem hp) _ _ false true false (c5c_AAO _ (fun _ => h1q_mem hp _) _ _ (dual3_mono m2) (dual3_mono m0) (by dsimp only [dual3]; simp [hf0_0])))
  · exact c5c_dual_ev p hp g0 g2 true true false (c5c_AAO _ (h1q_mem hp) _ _ (dual3_mono m0) (dual3_mono m2) (by dsimp only [dual3]; simp [hf2_0]))
  · exact c5c_dual_ev p hp g0 g2 true true true (c5c_AAA _ (h1q_mem hp) _ _ (dual3_mono m0) (dual3_mono m2) (by dsimp only [dual3]; simp [hf0_0]) (by dsimp only [dual3]; simp [hf2_0]))

/-- Helper: any 6-edge binary profile on `Bowtie` either peels to `≤ 5` live edges or satisfies `DomK3`. -/
lemma bowtie_floorPay_le {n k : ℕ} (hmk : (n - 3) / 2 = k + 1) (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) {v : Fin 5 → Fin n} (hb : IsBowtie p S v) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    floorPay p t S k a ≤ w := by
  have hm_pos : 0 < (n - 3) / 2 := by omega
  obtain ⟨hv_inj, hSeq, hadj⟩ := hb
  let pair (x y : Fin 5) (h : x ≠ y) : Die 5 := ⟨{x, y}, Finset.card_pair h⟩
  let e : Fin 6 → Die 5 := ![pair 0 1 (by decide), pair 0 2 (by decide), pair 1 2 (by decide),
    pair 0 3 (by decide), pair 0 4 (by decide), pair 3 4 (by decide)]
  have he_inj : Function.Injective e := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)
  let E : Finset (Die 5) := Finset.univ.image e
  have hcovE : BinaryReduction.Sparse.Covers E := fun i => by
    fin_cases i
    · exact ⟨e 0, Finset.mem_image_of_mem e (Finset.mem_univ 0), by simp [e, pair]⟩
    · exact ⟨e 0, Finset.mem_image_of_mem e (Finset.mem_univ 0), by simp [e, pair]⟩
    · exact ⟨e 1, Finset.mem_image_of_mem e (Finset.mem_univ 1), by simp [e, pair]⟩
    · exact ⟨e 3, Finset.mem_image_of_mem e (Finset.mem_univ 3), by simp [e, pair]⟩
    · exact ⟨e 4, Finset.mem_image_of_mem e (Finset.mem_univ 4), by simp [e, pair]⟩
  have hcov_in : ∀ d ∈ liveIn p S, ∃ dm ∈ E, dm.val.image v = d.val := by
    intro d hd
    have hdl := (Finset.mem_filter.mp hd).1
    have hds := (Finset.mem_filter.mp hd).2
    obtain ⟨x, y, hxy, hdeq⟩ := Finset.card_eq_two.mp d.property
    have hxS : x ∈ S := hds (by rw [hdeq]; simp)
    have hyS : y ∈ S := hds (by rw [hdeq]; simp)
    rw [hSeq] at hxS hyS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyS
    have hij : Adj p (v i) (v j) := ⟨d, hdl, by rw [hdeq]; simp, by rw [hdeq]; simp, hxy⟩
    have hadj' := (hadj i j).mp hij
    have hmk_e (k' : Fin 6) (h : (e k').val = {i, j} ∨ (e k').val = {j, i}) :
        ∃ dm ∈ E, dm.val.image v = d.val :=
      ⟨e k', Finset.mem_image_of_mem e (Finset.mem_univ k'), by
        rcases h with h | h
        · rw [h, hdeq, Finset.image_insert, Finset.image_singleton]
        · rw [h, hdeq, Finset.image_insert, Finset.image_singleton, Finset.pair_comm]⟩
    fin_cases i <;> fin_cases j <;> simp at hadj'
    · exact hmk_e 0 (.inl rfl)
    · exact hmk_e 1 (.inl rfl)
    · exact hmk_e 3 (.inl rfl)
    · exact hmk_e 4 (.inl rfl)
    · exact hmk_e 0 (.inr rfl)
    · exact hmk_e 2 (.inl rfl)
    · exact hmk_e 1 (.inr rfl)
    · exact hmk_e 2 (.inr rfl)
    · exact hmk_e 3 (.inr rfl)
    · exact hmk_e 5 (.inl rfl)
    · exact hmk_e 4 (.inr rfl)
    · exact hmk_e 5 (.inr rfl)
  obtain ⟨q5, t5, ht5, hlive5, hH_le, hT_le⟩ := reduce_to_binK p t v hv_inj hSeq E hcovE hcov_in
  obtain ⟨g, hg_mono, hg_seen, hH_eq, hT_eq⟩ := bin5_to_eval6 q5 t5 ht5 e he_inj hlive5
  let pr : Fin 6 → ℝ := fun j => (q5 (e j) : ℝ)
  have hpr (j : Fin 6) : pr j ∈ Set.Icc (0 : ℝ) 1 := (q5 (e j)).property
  have hfin_le (hdom : DomK3 (eval6 pr (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z))
                              (eval6 pr (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)))) :
      floorPay p t S k a ≤ w := by
    have hd := DomK3_floorPay_le hmk hm_pos hw (eval6_nn hpr _) (eval6_nn hpr _) hdom (b := a)
    have hf : floorPay p t S k a ≤ min ((a : ℝ) ^ k * headPoly q5 t5) ((1 - (a : ℝ)) ^ k * tailPoly q5 t5) :=
      min_le_min (mul_le_mul_of_nonneg_left hH_le (pow_nonneg a.property.1 k))
        (mul_le_mul_of_nonneg_left hT_le (pow_nonneg (sub_nonneg.mpr a.property.2) k))
    rw [hH_eq, hT_eq] at hf; exact hf.trans hd
  have hpeel (i0 k0 : Fin 5) (hik : i0 ≠ k0) (j0 : Fin 6) (hpair : (e j0).val = {i0, k0})
      (hign : ∀ z, g i0 (Function.update z j0 false) = g i0 (Function.update z j0 true)) :
      floorPay p t S k a ≤ w := by
    have hcov' : BinaryReduction.Sparse.Covers (E.erase (e j0)) := fun i => by
      have hall : ∀ (j : Fin 6) (x : Fin 5), ∃ k : Fin 6, k ≠ j ∧ x ∈ (e k).val := by decide
      obtain ⟨k, hk, hi⟩ := hall j0 i
      exact ⟨e k, Finset.mem_erase.mpr ⟨fun h => hk (he_inj h), Finset.mem_image_of_mem e (Finset.mem_univ k)⟩, hi⟩
    obtain ⟨q', t', _, hc5, hH', hT'⟩ := peel_eval6_edge pr hpr e he_inj g hg_seen i0 k0 hik j0 hpair hign hcov'
    have hfl := floorPay_le_of_live_le_five hmk hw q' t' hc5 a
    have h1 := min_le_min (mul_le_mul_of_nonneg_left (hH_le.trans (hH_eq ▸ hH')) (pow_nonneg a.property.1 k))
      (mul_le_mul_of_nonneg_left (hT_le.trans (hT_eq ▸ hT')) (pow_nonneg (sub_nonneg.mpr a.property.2) k))
    exact h1.trans hfl
  -- Check degree-2 vertex gates `g 1, g 2, g 3, g 4`: either degenerate (peel!) or AND/OR!
  let gv2 (i : Fin 5) (j1 j2 : Fin 6) (x y : Bool) : Bool :=
    g i (Function.update (Function.update (fun _ => false) j1 x) j2 y)
  have hgv2_eq (i : Fin 5) (j1 j2 : Fin 6) (h12 : j1 ≠ j2)
      (hinc : ∀ j, i ∈ (e j).val → j = j1 ∨ j = j2) (z : Fin 6 → Bool) :
      g i z = gv2 i j1 j2 (z j1) (z j2) :=
    hg_seen i z _ fun j hj => by
      rcases hinc j hj with rfl | rfl
      · simp [Function.update_of_ne h12]
      · simp
  have hgv2_mono (i : Fin 5) (j1 j2 : Fin 6) (h12 : j1 ≠ j2) :
      ∀ a a' b b', (a = true → a' = true) → (b = true → b' = true) →
        gv2 i j1 j2 a b = true → gv2 i j1 j2 a' b' = true := fun a a' b b' ha hb =>
    hg_mono i _ _ fun j hj => by
      by_cases hj2 : j = j2
      · subst j; simp at hj ⊢; exact hb hj
      · by_cases hj1 : j = j1
        · subst j; simp [Function.update_of_ne h12] at hj ⊢; exact ha hj
        · simp [Function.update_of_ne hj2, Function.update_of_ne hj1] at hj
  have hdep2 (i k1 k2 : Fin 5) (j1 j2 : Fin 6) (h12 : j1 ≠ j2)
      (hinc : ∀ j, i ∈ (e j).val → j = j1 ∨ j = j2)
      (hpair1 : (e j1).val = {i, k1}) (hpair2 : (e j2).val = {i, k2})
      (hik1 : i ≠ k1) (hik2 : i ≠ k2) :
      floorPay p t S k a ≤ w ∨
      ∃ o : Bool, ∀ z, g i z = if o then z j1 || z j2 else z j1 && z j2 := by
    by_cases d1 : ∃ y, gv2 i j1 j2 false y ≠ gv2 i j1 j2 true y
    · by_cases d2 : ∃ x, gv2 i j1 j2 x false ≠ gv2 i j1 j2 x true
      · right
        rcases mon2_eq_and_or (gv2 i j1 j2) (hgv2_mono i j1 j2 h12) d1 d2 with hA | hO
        · exact ⟨false, fun z => by rw [hgv2_eq i j1 j2 h12 hinc z, hA]; simp⟩
        · exact ⟨true, fun z => by rw [hgv2_eq i j1 j2 h12 hinc z, hO]; simp⟩
      · left; push Not at d2
        exact hpeel i k2 hik2 j2 hpair2 fun z => by
          rw [hgv2_eq i j1 j2 h12 hinc, hgv2_eq i j1 j2 h12 hinc]
          simp [Function.update_of_ne h12, d2]
    · left; push Not at d1
      exact hpeel i k1 hik1 j1 hpair1 fun z => by
        rw [hgv2_eq i j1 j2 h12 hinc, hgv2_eq i j1 j2 h12 hinc]
        simp [Function.update_of_ne h12.symm, d1]
  have hi1 : ∀ j, (1 : Fin 5) ∈ (e j).val → j = 0 ∨ j = 2 := by intro j h; fin_cases j <;> simp [e, pair] at h ⊢
  have hi2 : ∀ j, (2 : Fin 5) ∈ (e j).val → j = 1 ∨ j = 2 := by intro j h; fin_cases j <;> simp [e, pair] at h ⊢
  have hi3 : ∀ j, (3 : Fin 5) ∈ (e j).val → j = 3 ∨ j = 5 := by intro j h; fin_cases j <;> simp [e, pair] at h ⊢
  have hi4 : ∀ j, (4 : Fin 5) ∈ (e j).val → j = 4 ∨ j = 5 := by intro j h; fin_cases j <;> simp [e, pair] at h ⊢
  rcases hdep2 1 0 2 0 2 (by decide) hi1 (by simp [e, pair, Finset.pair_comm]) (by simp [e, pair]) (by decide) (by decide) with h | ⟨o1, ho1⟩
  · exact h
  rcases hdep2 2 0 1 1 2 (by decide) hi2 (by simp [e, pair, Finset.pair_comm]) (by simp [e, pair, Finset.pair_comm]) (by decide) (by decide) with h | ⟨o2, ho2⟩
  · exact h
  rcases hdep2 3 0 4 3 5 (by decide) hi3 (by simp [e, pair, Finset.pair_comm]) (by simp [e, pair]) (by decide) (by decide) with h | ⟨o3, ho3⟩
  · exact h
  rcases hdep2 4 0 3 4 5 (by decide) hi4 (by simp [e, pair, Finset.pair_comm]) (by simp [e, pair, Finset.pair_comm]) (by decide) (by decide) with h | ⟨o4, ho4⟩
  · exact h
  let f0 (x0 x1 x3 x4 : Bool) : Bool := g 0 ![x0, x1, false, x3, x4, false]
  have hf0_eq (z : Fin 6 → Bool) : g 0 z = f0 (z 0) (z 1) (z 3) (z 4) :=
    hg_seen 0 z _ fun j hj => by fin_cases j <;> simp [e, pair] at hj ⊢
  have hf0_mono : ∀ a a' b b' c c' d d',
      (a = true → a' = true) → (b = true → b' = true) →
      (c = true → c' = true) → (d = true → d' = true) →
      f0 a b c d = true → f0 a' b' c' d' = true := fun a a' b b' c c' d d' ha hb hc hd =>
    hg_mono 0 _ _ fun j hj => by fin_cases j <;> simp at hj ⊢ <;> tauto
  by_cases hc0 : f0 false false false false = true
  · apply hfin_le; left
    have hT0 : eval6 pr (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) = 0 := by
      unfold eval6; apply Finset.sum_eq_zero; intro z _
      have ht : g 0 z = true := by
        rw [hf0_eq]; exact hf0_mono false _ false _ false _ false _ (by simp) (by simp) (by simp) (by simp) hc0
      simp [ht]
    rw [hT0, mul_zero]; norm_num
  by_cases hc1 : f0 true true true true = false
  · apply hfin_le; left
    have hH0 : eval6 pr (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) = 0 := by
      unfold eval6; apply Finset.sum_eq_zero; intro z _
      have hf : g 0 z = false := by
        rw [hf0_eq]; cases h : f0 (z 0) (z 1) (z 3) (z 4)
        · rfl
        · exfalso; have := hf0_mono _ true _ true _ true _ true (by simp) (by simp) (by simp) (by simp) h; simp [hc1] at this
      simp [hf]
    rw [hH0, zero_mul]; norm_num
  have h0f : f0 false false false false = false := Bool.eq_false_iff.mpr hc0
  have h1t : f0 true true true true = true := Bool.eq_true_of_not_eq_false (by intro h; exact hc1 h)
  apply hfin_le
  have heqH : (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) =
      (fun z => f0 (z 0) (z 1) (z 3) (z 4) && (if o1 then z 0 || z 2 else z 0 && z 2) &&
        (if o2 then z 1 || z 2 else z 1 && z 2) && (if o3 then z 3 || z 5 else z 3 && z 5) &&
        (if o4 then z 4 || z 5 else z 4 && z 5)) := funext fun z => by rw [hf0_eq, ho1, ho2, ho3, ho4]
  have heqT : (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) =
      (fun z => (!f0 (z 0) (z 1) (z 3) (z 4)) && !(if o1 then z 0 || z 2 else z 0 && z 2) &&
        !(if o2 then z 1 || z 2 else z 1 && z 2) && !(if o3 then z 3 || z 5 else z 3 && z 5) &&
        !(if o4 then z 4 || z 5 else z 4 && z 5)) := funext fun z => by rw [hf0_eq, ho1, ho2, ho3, ho4]
  rw [heqH, heqT]
  exact bowtie_nc_domK3 pr hpr f0 hf0_mono h0f h1t o1 o2 o3 o4

/-- Helper: any 6-edge binary profile on `C₅ + chord` either peels to `≤ 5` live edges or satisfies `DomK3`. -/
lemma c5c_floorPay_le {n k : ℕ} (hmk : (n - 3) / 2 = k + 1) (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) {v : Fin 5 → Fin n} (hc : IsC5Chord p S v) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    floorPay p t S k a ≤ w := by
  have hm_pos : 0 < (n - 3) / 2 := by omega
  obtain ⟨hv_inj, hSeq, hadj⟩ := hc
  let pair (x y : Fin 5) (h : x ≠ y) : Die 5 := ⟨{x, y}, Finset.card_pair h⟩
  let e : Fin 6 → Die 5 := ![pair 0 1 (by decide), pair 1 2 (by decide), pair 2 3 (by decide),
    pair 3 4 (by decide), pair 4 0 (by decide), pair 0 2 (by decide)]
  have he_inj : Function.Injective e := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)
  let E : Finset (Die 5) := Finset.univ.image e
  have hcovE : BinaryReduction.Sparse.Covers E := fun i => by
    fin_cases i
    · exact ⟨e 0, Finset.mem_image_of_mem e (Finset.mem_univ 0), by simp [e, pair]⟩
    · exact ⟨e 0, Finset.mem_image_of_mem e (Finset.mem_univ 0), by simp [e, pair]⟩
    · exact ⟨e 1, Finset.mem_image_of_mem e (Finset.mem_univ 1), by simp [e, pair]⟩
    · exact ⟨e 2, Finset.mem_image_of_mem e (Finset.mem_univ 2), by simp [e, pair]⟩
    · exact ⟨e 3, Finset.mem_image_of_mem e (Finset.mem_univ 3), by simp [e, pair]⟩
  have hcov_in : ∀ d ∈ liveIn p S, ∃ dm ∈ E, dm.val.image v = d.val := by
    intro d hd
    have hdl := (Finset.mem_filter.mp hd).1
    have hds := (Finset.mem_filter.mp hd).2
    obtain ⟨x, y, hxy, hdeq⟩ := Finset.card_eq_two.mp d.property
    have hxS : x ∈ S := hds (by rw [hdeq]; simp)
    have hyS : y ∈ S := hds (by rw [hdeq]; simp)
    rw [hSeq] at hxS hyS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyS
    have hij : Adj p (v i) (v j) := ⟨d, hdl, by rw [hdeq]; simp, by rw [hdeq]; simp, hxy⟩
    have hadj' := (hadj i j).mp hij
    have hmk_e (k' : Fin 6) (h : (e k').val = {i, j} ∨ (e k').val = {j, i}) :
        ∃ dm ∈ E, dm.val.image v = d.val :=
      ⟨e k', Finset.mem_image_of_mem e (Finset.mem_univ k'), by
        rcases h with h | h
        · rw [h, hdeq, Finset.image_insert, Finset.image_singleton]
        · rw [h, hdeq, Finset.image_insert, Finset.image_singleton, Finset.pair_comm]⟩
    fin_cases i <;> fin_cases j <;> simp at hadj'
    · exact hmk_e 0 (.inl rfl)
    · exact hmk_e 5 (.inl rfl)
    · exact hmk_e 4 (.inr rfl)
    · exact hmk_e 0 (.inr rfl)
    · exact hmk_e 1 (.inl rfl)
    · exact hmk_e 5 (.inr rfl)
    · exact hmk_e 1 (.inr rfl)
    · exact hmk_e 2 (.inl rfl)
    · exact hmk_e 2 (.inr rfl)
    · exact hmk_e 3 (.inl rfl)
    · exact hmk_e 4 (.inl rfl)
    · exact hmk_e 3 (.inr rfl)
  obtain ⟨q5, t5, ht5, hlive5, hH_le, hT_le⟩ := reduce_to_binK p t v hv_inj hSeq E hcovE hcov_in
  obtain ⟨g, hg_mono, hg_seen, hH_eq, hT_eq⟩ := bin5_to_eval6 q5 t5 ht5 e he_inj hlive5
  let pr : Fin 6 → ℝ := fun j => (q5 (e j) : ℝ)
  have hpr (j : Fin 6) : pr j ∈ Set.Icc (0 : ℝ) 1 := (q5 (e j)).property
  have hfin_le (hdom : DomK3 (eval6 pr (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z))
                              (eval6 pr (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)))) :
      floorPay p t S k a ≤ w := by
    have hd := DomK3_floorPay_le hmk hm_pos hw (eval6_nn hpr _) (eval6_nn hpr _) hdom (b := a)
    have hf : floorPay p t S k a ≤ min ((a : ℝ) ^ k * headPoly q5 t5) ((1 - (a : ℝ)) ^ k * tailPoly q5 t5) :=
      min_le_min (mul_le_mul_of_nonneg_left hH_le (pow_nonneg a.property.1 k))
        (mul_le_mul_of_nonneg_left hT_le (pow_nonneg (sub_nonneg.mpr a.property.2) k))
    rw [hH_eq, hT_eq] at hf; exact hf.trans hd
  have hpeel (i0 k0 : Fin 5) (hik : i0 ≠ k0) (j0 : Fin 6) (hpair : (e j0).val = {i0, k0})
      (hign : ∀ z, g i0 (Function.update z j0 false) = g i0 (Function.update z j0 true)) :
      floorPay p t S k a ≤ w := by
    have hcov' : BinaryReduction.Sparse.Covers (E.erase (e j0)) := fun i => by
      have hall : ∀ (j : Fin 6) (x : Fin 5), ∃ k : Fin 6, k ≠ j ∧ x ∈ (e k).val := by decide
      obtain ⟨k, hk, hi⟩ := hall j0 i
      exact ⟨e k, Finset.mem_erase.mpr ⟨fun h => hk (he_inj h), Finset.mem_image_of_mem e (Finset.mem_univ k)⟩, hi⟩
    obtain ⟨q', t', _, hc5, hH', hT'⟩ := peel_eval6_edge pr hpr e he_inj g hg_seen i0 k0 hik j0 hpair hign hcov'
    have hfl := floorPay_le_of_live_le_five hmk hw q' t' hc5 a
    have h1 := min_le_min (mul_le_mul_of_nonneg_left (hH_le.trans (hH_eq ▸ hH')) (pow_nonneg a.property.1 k))
      (mul_le_mul_of_nonneg_left (hT_le.trans (hT_eq ▸ hT')) (pow_nonneg (sub_nonneg.mpr a.property.2) k))
    exact h1.trans hfl
  let gv2 (i : Fin 5) (j1 j2 : Fin 6) (x y : Bool) : Bool :=
    g i (Function.update (Function.update (fun _ => false) j1 x) j2 y)
  have hgv2_eq (i : Fin 5) (j1 j2 : Fin 6) (h12 : j1 ≠ j2)
      (hinc : ∀ j, i ∈ (e j).val → j = j1 ∨ j = j2) (z : Fin 6 → Bool) :
      g i z = gv2 i j1 j2 (z j1) (z j2) :=
    hg_seen i z _ fun j hj => by
      rcases hinc j hj with rfl | rfl
      · simp [Function.update_of_ne h12]
      · simp
  have hgv2_mono (i : Fin 5) (j1 j2 : Fin 6) (h12 : j1 ≠ j2) :
      ∀ a a' b b', (a = true → a' = true) → (b = true → b' = true) →
        gv2 i j1 j2 a b = true → gv2 i j1 j2 a' b' = true := fun a a' b b' ha hb =>
    hg_mono i _ _ fun j hj => by
      by_cases hj2 : j = j2
      · subst j; simp at hj ⊢; exact hb hj
      · by_cases hj1 : j = j1
        · subst j; simp [Function.update_of_ne h12] at hj ⊢; exact ha hj
        · simp [Function.update_of_ne hj2, Function.update_of_ne hj1] at hj
  have hdep2 (i k1 k2 : Fin 5) (j1 j2 : Fin 6) (h12 : j1 ≠ j2)
      (hinc : ∀ j, i ∈ (e j).val → j = j1 ∨ j = j2)
      (hpair1 : (e j1).val = {i, k1}) (hpair2 : (e j2).val = {i, k2})
      (hik1 : i ≠ k1) (hik2 : i ≠ k2) :
      floorPay p t S k a ≤ w ∨
      ∃ o : Bool, ∀ z, g i z = if o then z j1 || z j2 else z j1 && z j2 := by
    by_cases d1 : ∃ y, gv2 i j1 j2 false y ≠ gv2 i j1 j2 true y
    · by_cases d2 : ∃ x, gv2 i j1 j2 x false ≠ gv2 i j1 j2 x true
      · right
        rcases mon2_eq_and_or (gv2 i j1 j2) (hgv2_mono i j1 j2 h12) d1 d2 with hA | hO
        · exact ⟨false, fun z => by rw [hgv2_eq i j1 j2 h12 hinc z, hA]; simp⟩
        · exact ⟨true, fun z => by rw [hgv2_eq i j1 j2 h12 hinc z, hO]; simp⟩
      · left; push Not at d2
        exact hpeel i k2 hik2 j2 hpair2 fun z => by
          rw [hgv2_eq i j1 j2 h12 hinc, hgv2_eq i j1 j2 h12 hinc]
          simp [Function.update_of_ne h12, d2]
    · left; push Not at d1
      exact hpeel i k1 hik1 j1 hpair1 fun z => by
        rw [hgv2_eq i j1 j2 h12 hinc, hgv2_eq i j1 j2 h12 hinc]
        simp [Function.update_of_ne h12.symm, d1]
  have hi1 : ∀ j, (1 : Fin 5) ∈ (e j).val → j = 0 ∨ j = 1 := by intro j h; fin_cases j <;> simp [e, pair] at h ⊢
  have hi3 : ∀ j, (3 : Fin 5) ∈ (e j).val → j = 2 ∨ j = 3 := by intro j h; fin_cases j <;> simp [e, pair] at h ⊢
  have hi4 : ∀ j, (4 : Fin 5) ∈ (e j).val → j = 3 ∨ j = 4 := by intro j h; fin_cases j <;> simp [e, pair] at h ⊢
  rcases hdep2 1 0 2 0 1 (by decide) hi1 (by simp [e, pair, Finset.pair_comm]) (by simp [e, pair]) (by decide) (by decide) with h | ⟨o1, ho1⟩
  · exact h
  rcases hdep2 3 2 4 2 3 (by decide) hi3 (by simp [e, pair, Finset.pair_comm]) (by simp [e, pair]) (by decide) (by decide) with h | ⟨o3, ho3⟩
  · exact h
  rcases hdep2 4 3 0 3 4 (by decide) hi4 (by simp [e, pair, Finset.pair_comm]) (by simp [e, pair]) (by decide) (by decide) with h | ⟨o4, ho4⟩
  · exact h
  let f0 (x0 x4 x5 : Bool) : Bool := g 0 ![x0, false, false, false, x4, x5]
  let f2 (x1 x2 x5 : Bool) : Bool := g 2 ![false, x1, x2, false, false, x5]
  have hf0_eq (z : Fin 6 → Bool) : g 0 z = f0 (z 0) (z 4) (z 5) :=
    hg_seen 0 z _ fun j hj => by fin_cases j <;> simp [e, pair] at hj ⊢
  have hf2_eq (z : Fin 6 → Bool) : g 2 z = f2 (z 1) (z 2) (z 5) :=
    hg_seen 2 z _ fun j hj => by fin_cases j <;> simp [e, pair] at hj ⊢
  have hf0_mono : ∀ a a' b b' c c', (a = true → a' = true) → (b = true → b' = true) →
      (c = true → c' = true) → f0 a b c = true → f0 a' b' c' = true := fun a a' b b' c c' ha hb hc =>
    hg_mono 0 _ _ fun j hj => by fin_cases j <;> simp at hj ⊢ <;> tauto
  have hf2_mono : ∀ a a' b b' c c', (a = true → a' = true) → (b = true → b' = true) →
      (c = true → c' = true) → f2 a b c = true → f2 a' b' c' = true := fun a a' b b' c c' ha hb hc =>
    hg_mono 2 _ _ fun j hj => by fin_cases j <;> simp at hj ⊢ <;> tauto
  by_cases hc0_0 : f0 false false false = true
  · apply hfin_le; left
    have hT0 : eval6 pr (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) = 0 := by
      unfold eval6; apply Finset.sum_eq_zero; intro z _
      have ht : g 0 z = true := by rw [hf0_eq]; exact hf0_mono false _ false _ false _ (by simp) (by simp) (by simp) hc0_0
      simp [ht]
    rw [hT0, mul_zero]; norm_num
  by_cases hc0_1 : f0 true true true = false
  · apply hfin_le; left
    have hH0 : eval6 pr (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) = 0 := by
      unfold eval6; apply Finset.sum_eq_zero; intro z _
      have hf : g 0 z = false := by
        rw [hf0_eq]; cases h : f0 (z 0) (z 4) (z 5)
        · rfl
        · exfalso; have := hf0_mono _ true _ true _ true (by simp) (by simp) (by simp) h; simp [hc0_1] at this
      simp [hf]
    rw [hH0, zero_mul]; norm_num
  by_cases hc2_0 : f2 false false false = true
  · apply hfin_le; left
    have hT0 : eval6 pr (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) = 0 := by
      unfold eval6; apply Finset.sum_eq_zero; intro z _
      have ht : g 2 z = true := by rw [hf2_eq]; exact hf2_mono false _ false _ false _ (by simp) (by simp) (by simp) hc2_0
      simp [ht]
    rw [hT0, mul_zero]; norm_num
  by_cases hc2_1 : f2 true true true = false
  · apply hfin_le; left
    have hH0 : eval6 pr (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) = 0 := by
      unfold eval6; apply Finset.sum_eq_zero; intro z _
      have hf : g 2 z = false := by
        rw [hf2_eq]; cases h : f2 (z 1) (z 2) (z 5)
        · rfl
        · exfalso; have := hf2_mono _ true _ true _ true (by simp) (by simp) (by simp) h; simp [hc2_1] at this
      simp [hf]
    rw [hH0, zero_mul]; norm_num
  apply hfin_le
  have heqH : (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) =
      (fun z => f0 (z 0) (z 4) (z 5) && (if o1 then z 0 || z 1 else z 0 && z 1) &&
        f2 (z 1) (z 2) (z 5) && (if o3 then z 2 || z 3 else z 2 && z 3) &&
        (if o4 then z 3 || z 4 else z 3 && z 4)) := funext fun z => by rw [hf0_eq, ho1, hf2_eq, ho3, ho4]
  have heqT : (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) =
      (fun z => (!f0 (z 0) (z 4) (z 5)) && !(if o1 then z 0 || z 1 else z 0 && z 1) &&
        (!f2 (z 1) (z 2) (z 5)) && !(if o3 then z 2 || z 3 else z 2 && z 3) &&
        !(if o4 then z 3 || z 4 else z 3 && z 4)) := funext fun z => by rw [hf0_eq, ho1, hf2_eq, ho3, ho4]
  rw [heqH, heqT]
  exact c5c_nc_domK3 pr hpr f0 f2 hf0_mono hf2_mono
    (Bool.eq_false_iff.mpr hc0_0) (Bool.eq_true_of_not_eq_false (by intro h; exact hc0_1 h))
    (Bool.eq_false_iff.mpr hc2_0) (Bool.eq_true_of_not_eq_false (by intro h; exact hc2_1 h))
    o1 o3 o4

/-- **Main 5-player theorem** for ALL odd `n = 5 + 2k ≥ 5`:
every 5-player witness beating `max groupPairsValues ((n - 3) / 2)` is Hall-free,
has minimum live degree ≥ 2, and has **at least 7 live internal edges**! -/
theorem five_liveIn_ge_seven {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (hS : S.card = 5) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w)
    (hgt : w < floorPay p t S k a) :
    HallFree p S ∧ (∀ i ∈ S, 2 ≤ (adjSet p S i).card) ∧ 7 ≤ (liveIn p S).card := by
  obtain ⟨hh, hdeg, h6⟩ := five_liveIn_ge_six ho hn p t hs hS a hw hgt
  refine ⟨hh, hdeg, ?_⟩
  by_contra! hlt
  have he6 : (liveIn p S).card = 6 := by omega
  have hmk : (n - 3) / 2 = k + 1 := by omega
  rcases five_eq_six_classify p hS hh hdeg he6 with ⟨v, hb⟩ | ⟨v, hc⟩
  · exact (bowtie_floorPay_le hmk ho hn p t hs hb a hw).not_gt hgt
  · exact (c5c_floorPay_le hmk ho hn p t hs hc a hw).not_gt hgt


end
end OMA.S_matching_pennies_pairwise_shared_dice.SixEdge
