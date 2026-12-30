import OMAReductions.R_cut_valuation_three_agent_ef1_transfer_stability_complexity_R1

/-!
# Local Characterization of 3-Agent EF1 and Transfer-Stable Cut Allocations

Proves Lemma 1 of Hosseini, Pathak, and Zhou (arXiv:2511.03629 / AAAI 2026)
for finite simple undirected graphs with `|V| ≥ 3` and `δ(G) ≥ 1`:
a 3-agent allocation is simultaneously EF1 and transfer stable under graph cut
valuations if and only if every vertex has strictly fewer than half of its
neighbors in its own bundle and the three bundle values admit a common lower
bound `t` matching the marginal-removal EF1 condition.
-/

namespace CutValR1H1

open OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity Finset

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : p x <;> simp [hx]

private lemma cutVal_eq_sum (n : ℕ) (G : Fin n → Fin n → Bool) (S : Finset (Fin n)) :
    cutVal n G S = ∑ u : Fin n,
      if u ∈ S then ((univ.filter fun w => G u w = true).filter fun w => w ∉ S).card else 0 := by
  unfold cutVal
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u ∈ S
  · simp only [hu, true_and, if_true, Finset.filter_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : G u w = true <;> by_cases hws : w ∉ S <;> simp [hw, hws]
  · simp [hu]

private lemma cutVal_bundle_eq (n : ℕ) (G : Fin n → Fin n → Bool)
    (a : Fin n → Fin 3) (i : Fin 3) :
    cutVal n G (bundle a i) =
      ∑ v : Fin n, if a v = i then
        (univ.filter fun y => G v y = true).card -
          ((univ.filter fun y => G v y = true).filter fun y => a y = a v).card
      else 0 := by
  rw [cutVal_eq_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hmem : v ∈ bundle a i ↔ a v = i := by simp [bundle]
  by_cases hv : a v = i
  · simp only [hmem, hv, if_true]
    have hsplit := card_filter_add_not (univ.filter fun y => G v y = true) (fun y => a y = i)
    have heq : ((univ.filter fun y => G v y = true).filter fun w => w ∉ bundle a i) =
        ((univ.filter fun y => G v y = true).filter fun w => ¬ a w = i) := by
      ext w
      simp [bundle]
    rw [heq]
    omega
  · simp [hmem, hv]

private lemma cutVal_erase (n : ℕ) (G : Fin n → Fin n → Bool)
    (hsym : ∀ u v, G u v = G v u) (hirr : ∀ u, G u u = false)
    (S : Finset (Fin n)) (v : Fin n) (hv : v ∈ S) :
    cutVal n G (S.erase v) + (univ.filter fun y => G v y = true).card =
      cutVal n G S + 2 * ((univ.filter fun y => G v y = true).filter fun y => y ∈ S).card := by
  let A : Finset (Fin n × Fin n) :=
    univ.filter fun p => p.1 ∈ S.erase v ∧ p.2 ∉ S.erase v ∧ G p.1 p.2 = true
  let B : Finset (Fin n × Fin n) :=
    univ.filter fun p => p.1 ∈ S ∧ p.2 ∉ S ∧ G p.1 p.2 = true
  have hA : A.card = cutVal n G (S.erase v) := rfl
  have hB : B.card = cutVal n G S := rfl
  have hbal : A.card + (B \ A).card = B.card + (A \ B).card := by
    have h1 := Finset.card_sdiff_add_card_inter B A
    have h2 := Finset.card_sdiff_add_card_inter A B
    rw [Finset.inter_comm] at h2
    omega
  have hBA : B \ A =
      ((univ.filter fun y => G v y = true).filter fun y => y ∉ S).image (fun y => (v, y)) := by
    ext ⟨u, w⟩
    simp only [B, A, mem_sdiff, mem_filter, mem_univ, true_and, mem_image, mem_erase, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, hw, hguw⟩, hnot⟩
      have huv : u = v := by
        by_contra hne
        apply hnot
        refine ⟨⟨hne, hu⟩, ?_, hguw⟩
        intro hwe
        exact hw hwe.2
      subst u
      exact ⟨w, ⟨hguw, hw⟩, rfl, rfl⟩
    · rintro ⟨y, ⟨hgvy, hyS⟩, rfl, rfl⟩
      refine ⟨⟨hv, hyS, hgvy⟩, ?_⟩
      rintro ⟨⟨hvv, _⟩, _, _⟩
      exact hvv rfl
  have hAB : A \ B =
      ((univ.filter fun y => G v y = true).filter fun y => y ∈ S).image (fun y => (y, v)) := by
    ext ⟨u, w⟩
    simp only [A, B, mem_sdiff, mem_filter, mem_univ, true_and, mem_image, mem_erase, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨huv, huS⟩, hwne, hguw⟩, hnot⟩
      have hwS : w ∈ S := by
        by_contra hwns
        exact hnot ⟨huS, hwns, hguw⟩
      have hwv : w = v := by
        by_contra hne
        exact hwne ⟨hne, hwS⟩
      subst w
      exact ⟨u, ⟨(hsym v u).trans hguw, huS⟩, rfl, rfl⟩
    · rintro ⟨y, ⟨hgvy, hyS⟩, rfl, rfl⟩
      have hyv : y ≠ v := by
        intro h
        subst y
        rw [hirr] at hgvy
        exact Bool.noConfusion hgvy
      refine ⟨⟨⟨hyv, hyS⟩, ?_, (hsym y v).trans hgvy⟩, ?_⟩
      · rintro ⟨hvv, _⟩
        exact hvv rfl
      · rintro ⟨_, hvnS, _⟩
        exact hvnS hv
  have hcardBA : (B \ A).card =
      ((univ.filter fun y => G v y = true).filter fun y => y ∉ S).card := by
    rw [hBA, Finset.card_image_of_injective]
    intro x y h
    exact (Prod.mk.inj h).2
  have hcardAB : (A \ B).card =
      ((univ.filter fun y => G v y = true).filter fun y => y ∈ S).card := by
    rw [hAB, Finset.card_image_of_injective]
    intro x y h
    exact (Prod.mk.inj h).1
  have hsplit := card_filter_add_not (univ.filter fun y => G v y = true) (fun y => y ∈ S)
  rw [← hA, ← hB]
  omega

private lemma cutVal_insert (n : ℕ) (G : Fin n → Fin n → Bool)
    (hsym : ∀ u v, G u v = G v u) (hirr : ∀ u, G u u = false)
    (S : Finset (Fin n)) (v : Fin n) (hv : v ∉ S) :
    cutVal n G (insert v S) + 2 * ((univ.filter fun y => G v y = true).filter fun y => y ∈ S).card =
      cutVal n G S + (univ.filter fun y => G v y = true).card := by
  have h := cutVal_erase n G hsym hirr (insert v S) v (Finset.mem_insert_self v S)
  rw [Finset.erase_insert hv] at h
  have hfilt : ((univ.filter fun y => G v y = true).filter fun y => y ∈ insert v S) =
      ((univ.filter fun y => G v y = true).filter fun y => y ∈ S) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨hg, rfl | hyS⟩
      · rw [hirr] at hg
        exact Bool.noConfusion hg
      · exact ⟨hg, hyS⟩
    · rintro ⟨hg, hyS⟩
      exact ⟨hg, Or.inr hyS⟩
  rw [hfilt] at h
  omega

private lemma sum_color_deg (n : ℕ) (G : Fin n → Fin n → Bool)
    (a : Fin n → Fin 3) (v : Fin n) :
    ((univ.filter fun y => G v y = true).filter fun y => a y = 0).card +
      ((univ.filter fun y => G v y = true).filter fun y => a y = 1).card +
      ((univ.filter fun y => G v y = true).filter fun y => a y = 2).card =
      (univ.filter fun y => G v y = true).card := by
  let N : Finset (Fin n) := univ.filter fun y => G v y = true
  change (N.filter fun y => a y = 0).card + (N.filter fun y => a y = 1).card +
      (N.filter fun y => a y = 2).card = N.card
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hc : a y = 0 ∨ a y = 1 ∨ a y = 2 := by
    rcases a y with ⟨val, hval⟩
    have : val = 0 ∨ val = 1 ∨ val = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hc with h | h | h <;> simp [h]

private lemma isTS_iff (n : ℕ) (G : Fin n → Fin n → Bool)
    (hg : IsValidGraph n G) (a : Fin n → Fin 3) :
    IsTS n G a ↔
      ∀ v : Fin n, 2 * ((univ.filter fun y => G v y = true).filter fun y => a y = a v).card <
        (univ.filter fun y => G v y = true).card := by
  rcases hg with ⟨_, hsym, hirr, hdeg⟩
  let N (v : Fin n) := univ.filter fun y => G v y = true
  have hbundle_filt (v : Fin n) (j : Fin 3) :
      ((N v).filter fun y => y ∈ bundle a j) = ((N v).filter fun y => a y = j) := by
    ext y
    simp [bundle]
  constructor
  · intro hts v
    by_contra hnot
    have hge : (N v).card ≤ 2 * ((N v).filter fun y => a y = a v).card := Nat.le_of_not_lt hnot
    have hpos : 0 < (N v).card := by
      obtain ⟨w, hw⟩ := hdeg v
      exact Finset.card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
    have hsum : ((N v).filter fun y => a y = 0).card + ((N v).filter fun y => a y = 1).card +
        ((N v).filter fun y => a y = 2).card = (N v).card := sum_color_deg n G a v
    have hav_cases : a v = 0 ∨ a v = 1 ∨ a v = 2 := by
      rcases a v with ⟨val, hval⟩
      have : val = 0 ∨ val = 1 ∨ val = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have htransfer : ∃ j : Fin 3, a v ≠ j ∧ 2 * ((N v).filter fun y => a y = j).card < (N v).card := by
      rcases hav_cases with hav | hav | hav
      · rw [hav] at hge ⊢
        by_cases h12 : ((N v).filter fun y => a y = 1).card ≤ ((N v).filter fun y => a y = 2).card
        · exact ⟨1, by decide, by omega⟩
        · exact ⟨2, by decide, by omega⟩
      · rw [hav] at hge ⊢
        by_cases h02 : ((N v).filter fun y => a y = 0).card ≤ ((N v).filter fun y => a y = 2).card
        · exact ⟨0, by decide, by omega⟩
        · exact ⟨2, by decide, by omega⟩
      · rw [hav] at hge ⊢
        by_cases h01 : ((N v).filter fun y => a y = 0).card ≤ ((N v).filter fun y => a y = 1).card
        · exact ⟨0, by decide, by omega⟩
        · exact ⟨1, by decide, by omega⟩
    obtain ⟨j, hij, hjlt⟩ := htransfer
    have hvi : v ∈ bundle a (a v) := mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hvj : v ∉ bundle a j := by
      simp [bundle, hij]
    have her := cutVal_erase n G hsym hirr (bundle a (a v)) v hvi
    have hin := cutVal_insert n G hsym hirr (bundle a j) v hvj
    change cutVal n G ((bundle a (a v)).erase v) + (N v).card =
      cutVal n G (bundle a (a v)) + 2 * ((N v).filter fun y => y ∈ bundle a (a v)).card at her
    change cutVal n G (insert v (bundle a j)) + 2 * ((N v).filter fun y => y ∈ bundle a j).card =
      cutVal n G (bundle a j) + (N v).card at hin
    rw [hbundle_filt v (a v)] at her
    rw [hbundle_filt v j] at hin
    apply hts
    refine ⟨a v, j, v, hij, hvi, ?_, ?_, Or.inr ?_⟩ <;> omega
  · intro hlt
    rintro ⟨i, j, v, _, hvi, hdrop, _, _⟩
    have hav : a v = i := (mem_filter.mp hvi).2
    have her := cutVal_erase n G hsym hirr (bundle a i) v hvi
    change cutVal n G ((bundle a i).erase v) + (N v).card =
      cutVal n G (bundle a i) + 2 * ((N v).filter fun y => y ∈ bundle a i).card at her
    rw [hbundle_filt v i] at her
    have hvlt : 2 * ((N v).filter fun y => a y = a v).card < (N v).card := hlt v
    rw [hav] at hvlt
    omega

end CutValR1H1

theorem OMA.solution : OMA.R_cut_valuation_three_agent_ef1_transfer_stability_complexity_R1.H1 := by
  intro n G hg a N m V
  have hts_iff : OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity.IsTS n G a ↔
      ∀ v : Fin n, 2 * m v < (N v).card :=
    CutValR1H1.isTS_iff n G hg a
  have hval (i : Fin 3) :
      OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity.cutVal n G
        (OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity.bundle a i) = V i :=
    CutValR1H1.cutVal_bundle_eq n G a i
  have herase_val (i : Fin 3) (v : Fin n) (hav : a v = i) :
      OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity.cutVal n G
        ((OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity.bundle a i).erase v) +
        (N v).card = V i + 2 * m v := by
    have hvi : v ∈ OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity.bundle a i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav⟩
    have h := CutValR1H1.cutVal_erase n G hg.2.1 hg.2.2.1
      (OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity.bundle a i) v hvi
    have hfilt : ((N v).filter fun y =>
        y ∈ OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity.bundle a i) =
        ((N v).filter fun y => a y = a v) := by
      ext y
      simp [OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity.bundle, hav]
    rw [hval i] at h
    change OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity.cutVal n G
        ((OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity.bundle a i).erase v) +
        (N v).card =
      V i + 2 * ((N v).filter fun y =>
        y ∈ OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity.bundle a i).card at h
    rw [hfilt] at h
    exact h
  constructor
  · rintro ⟨hef1, hts⟩
    have hts' : ∀ v : Fin n, 2 * m v < (N v).card := hts_iff.mp hts
    refine ⟨hts', min (V 0) (min (V 1) (V 2)), fun i => ?_⟩
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by
      rcases i with ⟨val, hval⟩
      have : val = 0 ∨ val = 1 ∨ val = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hti : min (V 0) (min (V 1) (V 2)) ≤ V i := by
      rcases hi_cases with rfl | rfl | rfl <;> omega
    refine ⟨hti, ?_⟩
    by_cases heq : V i = min (V 0) (min (V 1) (V 2))
    · exact Or.inl (by omega)
    · have hex0 : ∃ i0 : Fin 3, V i0 = min (V 0) (min (V 1) (V 2)) := by
        by_cases h01 : V 0 ≤ V 1
        · by_cases h02 : V 0 ≤ V 2
          · exact ⟨0, by omega⟩
          · exact ⟨2, by omega⟩
        · by_cases h12 : V 1 ≤ V 2
          · exact ⟨1, by omega⟩
          · exact ⟨2, by omega⟩
      obtain ⟨i0, hi0⟩ := hex0
      have hlt : OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity.cutVal n G
            (OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity.bundle a i0) <
          OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity.cutVal n G
            (OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity.bundle a i) := by
        rw [hval i0, hval i]
        omega
      obtain ⟨v, hvi, hvle⟩ := hef1 i0 i hlt
      have hav : a v = i := (Finset.mem_filter.mp hvi).2
      have her := herase_val i v hav
      rw [hval i0, hi0] at hvle
      exact Or.inr ⟨v, hav, by omega⟩
  · rintro ⟨hts', t, ht⟩
    refine ⟨?_, hts_iff.mpr hts'⟩
    intro i j hij
    rw [hval i, hval j] at hij
    have hti : t ≤ V i := (ht i).1
    rcases (ht j).2 with hsmall | ⟨v, hav, hvle⟩
    · have hVj_pos : 0 < V j := by omega
      have hexv : ∃ v : Fin n, a v = j := by
        by_contra hno
        push Not at hno
        have hzero : V j = 0 := by
          dsimp only [V]
          exact Finset.sum_eq_zero fun v _ => if_neg (hno v)
        omega
      obtain ⟨v, hav⟩ := hexv
      have hvi : v ∈ OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity.bundle a j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav⟩
      have her := herase_val j v hav
      have hdeg := hts' v
      refine ⟨v, hvi, ?_⟩
      rw [hval i]
      omega
    · have hvi : v ∈ OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity.bundle a j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav⟩
      have her := herase_val j v hav
      refine ⟨v, hvi, ?_⟩
      rw [hval i]
      omega
