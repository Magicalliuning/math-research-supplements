import JoinObstruction
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! Non-half-connectedness of every complete split graph K_{2^s} ∨ I_k
for all s ≥ 2 and all k ≥ 0. For k ≥ 2^s, Legendre's binary-digit-sum formula
shows that the partition shape (2, 1^{2^s - 2}) is the unique odd-block shape
minimizing the 2-adic valuation of its coefficient, pinning v_2(C) = 2^s - 1
strictly below |E| - 1. For s ≥ 3 and k < 2^s, an elementary cut union bound
gives reliability > 1/2. For s = 2 and k < 4, the exact 5-term formula excludes
half directly. -/
namespace OMA.S_half_connected_spanning_subgraphs.SplitClique
open SimpleGraph Finset Colors Stars Joins
open scoped Classical

/-- Binary digit sum (popcount). -/
def bitSum : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + bitSum ((n + 1) / 2)

lemma bitSum_zero : bitSum 0 = 0 := by rw [bitSum]

lemma bitSum_one : bitSum 1 = 1 := by rw [bitSum, bitSum_zero]

lemma bitSum_two : bitSum 2 = 1 := by
  change bitSum (1 + 1) = 1
  rw [bitSum]; simp [bitSum_one]

lemma bitSum_three : bitSum 3 = 2 := by
  change bitSum (2 + 1) = 2
  rw [bitSum]; simp [bitSum_one]

lemma bitSum_even (t : ℕ) : bitSum (2 * t) = bitSum t := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, bitSum]
    simp [show (2 * t + 1 + 1) % 2 = 0 by omega, show (2 * t + 1 + 1) / 2 = t + 1 by omega]

lemma bitSum_odd (t : ℕ) : bitSum (2 * t + 1) = 1 + bitSum t := by
  rw [bitSum]
  simp [show (2 * t + 1) % 2 = 1 by omega, show (2 * t + 1) / 2 = t by omega]

lemma bitSum_pos {n : ℕ} (hn : 0 < n) : 0 < bitSum n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [show t + t = 2 * t by omega, bitSum_even]
      exact ih t (by omega) (by omega)
    · rw [bitSum_odd]; omega

lemma bitSum_ge_two_of_odd_ge_three {n : ℕ} (ho : Odd n) (h3 : 3 ≤ n) : 2 ≤ bitSum n := by
  obtain ⟨t, rfl⟩ := ho
  rw [bitSum_odd]
  have := bitSum_pos (show 0 < t by omega); omega

lemma bitSum_succ_le (z : ℕ) : bitSum (z + 1) ≤ bitSum z + 1 := by
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    rcases Nat.even_or_odd z with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [show u + u = 2 * u by omega, bitSum_odd, bitSum_even]; omega
    · rw [show (2 * u + 1) + 1 = 2 * (u + 1) by omega, bitSum_even, bitSum_odd]
      have := ih u (by omega); omega

lemma cost_add_bitSum (n : ℕ) : cost n + bitSum n = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · cases t with
      | zero => simp [cost, bitSum_zero]
      | succ t =>
        rw [show (t + 1) + (t + 1) = 2 * (t + 1) by omega, cost_even, bitSum_even]
        have := ih (t + 1) (by omega); omega
    · rw [cost_odd, bitSum_odd]
      cases t with
      | zero => simp [cost, bitSum_zero]
      | succ t =>
        have := ih (t + 1) (by omega); omega

lemma bitSum_add_le (a b : ℕ) : bitSum (a + b) ≤ bitSum a + bitSum b := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    rcases Nat.even_or_odd a with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · cases x with
      | zero => simp [bitSum_zero]
      | succ x =>
        rcases Nat.even_or_odd b with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · rw [show (x + 1) + (x + 1) = 2 * (x + 1) by omega,
              show y + y = 2 * y by omega,
              show 2 * (x + 1) + 2 * y = 2 * ((x + 1) + y) by omega,
              bitSum_even, bitSum_even, bitSum_even]
          exact ih (x + 1) (by omega) y
        · rw [show (x + 1) + (x + 1) = 2 * (x + 1) by omega,
              show 2 * (x + 1) + (2 * y + 1) = 2 * ((x + 1) + y) + 1 by omega,
              bitSum_odd, bitSum_even, bitSum_odd]
          have := ih (x + 1) (by omega) y; omega
    · rcases Nat.even_or_odd b with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · rw [show y + y = 2 * y by omega,
            show (2 * x + 1) + 2 * y = 2 * (x + y) + 1 by omega,
            bitSum_odd, bitSum_odd, bitSum_even]
        have := ih x (by omega) y; omega
      · rw [show (2 * x + 1) + (2 * y + 1) = 2 * ((x + y) + 1) by omega,
            bitSum_even, bitSum_odd, bitSum_odd]
        have h1 := bitSum_succ_le (x + y)
        have h2 := ih x (by omega) y
        omega

lemma bitSum_finset_sum_le {ι : Type} (s : Finset ι) (g : ι → ℕ) :
    bitSum (∑ i ∈ s, g i) ≤ ∑ i ∈ s, bitSum (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [bitSum_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (bitSum_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma bitSum_pow2 (s : ℕ) : bitSum (2 ^ s) = 1 := by
  induction s with
  | zero => simp [bitSum_one]
  | succ s ih => rw [pow_succ', bitSum_even, ih]

lemma bitSum_pow2_sub_one (s : ℕ) : bitSum (2 ^ s - 1) = s := by
  induction s with
  | zero => simp [bitSum_zero]
  | succ s ih =>
    have hp := Nat.two_pow_pos s
    rw [pow_succ', show 2 * 2 ^ s - 1 = 2 * (2 ^ s - 1) + 1 by omega, bitSum_odd, ih]
    omega

lemma bitSum_compl {s j : ℕ} (hj : j < 2 ^ s) :
    bitSum j + bitSum (2 ^ s - 1 - j) = s := by
  induction s generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j; simp [bitSum_zero]
  | succ s ih =>
    have hp := Nat.two_pow_pos s
    rw [pow_succ'] at hj ⊢
    rcases Nat.even_or_odd j with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [show u + u = 2 * u by omega, bitSum_even,
          show 2 * 2 ^ s - 1 - 2 * u = 2 * (2 ^ s - 1 - u) + 1 by omega, bitSum_odd]
      have := ih (show u < 2 ^ s by omega); omega
    · rw [bitSum_odd, show 2 * 2 ^ s - 1 - (2 * u + 1) = 2 * (2 ^ s - 1 - u) by omega,
          bitSum_even]
      have := ih (show u < 2 ^ s by omega); omega

lemma block_excess_nonneg (x : ℕ) (hx : 1 ≤ x) :
    x ≤ x * (x - 1) / 2 + bitSum x := by
  rcases x with _ | _ | _ | x
  · omega
  · simp [bitSum_one]
  · simp [bitSum_two]
  · have hmul : 2 * (x + 3) ≤ (x + 3) * (x + 2) := by nlinarith
    have hdiv : x + 3 ≤ (x + 3) * (x + 2) / 2 := by omega
    simpa only [Nat.add_sub_cancel] using hdiv.trans (Nat.le_add_right _ _)

lemma block_excess_ge_two (x : ℕ) (hx : 3 ≤ x) :
    x + 2 ≤ x * (x - 1) / 2 + bitSum x := by
  rcases x with _ | _ | _ | _ | x
  · omega
  · omega
  · omega
  · simp [bitSum_three]
  · have hmul : 2 * (x + 4 + 2) ≤ (x + 4) * (x + 3) := by nlinarith
    have hdiv : x + 4 + 2 ≤ (x + 4) * (x + 3) / 2 := by omega
    simpa only [Nat.add_sub_cancel] using hdiv.trans (Nat.le_add_right _ _)

/-- Block-size multiset of a partition of Fin r. -/
noncomputable def blockCard {r : ℕ} (p : Partition r) (z : Quotient p) : ℕ :=
  (univ.filter (fun x : Fin r => Quotient.mk p x = z)).card

noncomputable def shape {r : ℕ} (p : Partition r) : Multiset ℕ :=
  letI : Fintype (Quotient p) := Fintype.ofFinite _
  (univ : Finset (Quotient p)).val.map (blockCard p)

lemma shape_card {r : ℕ} (p : Partition r) : (shape p).card = blocks p := by
  let : Fintype (Quotient p) := Fintype.ofFinite _
  unfold shape blocks
  simp [Nat.card_eq_fintype_card]

lemma shape_sum {r : ℕ} (p : Partition r) : (shape p).sum = r := by
  let : Fintype (Quotient p) := Fintype.ofFinite _
  unfold shape
  change ∑ z : Quotient p, blockCard p z = r
  unfold blockCard
  have he := card_eq_sum_card_fiberwise (s:=(univ : Finset (Fin r)))
    (t:=(univ : Finset (Quotient p))) (f:=Quotient.mk p) (fun _ _ => mem_univ _)
  simpa using he.symm

lemma shape_pos {r : ℕ} (p : Partition r) : ∀ x ∈ shape p, 0 < x := by
  let : Fintype (Quotient p) := Fintype.ofFinite _
  intro x hx
  unfold shape at hx
  obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨i, rfl⟩ := Quotient.mk_surjective z
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

lemma internal_top_eq {r : ℕ} (p : Partition r) :
    internal (⊤ : SimpleGraph (Fin r)) p =
    ((shape p).map (fun x => x * (x - 1) / 2)).sum := by
  let : Fintype (Quotient p) := Fintype.ofFinite _
  unfold shape
  have hsum : (((univ : Finset (Quotient p)).val.map (blockCard p)).map
      (fun x => x * (x - 1) / 2)).sum =
      ∑ z : Quotient p, blockCard p z * (blockCard p z - 1) / 2 := by
    rw [Multiset.map_map]; rfl
  rw [hsum]
  have hdeg (x : Fin r) : (samePart (⊤ : SimpleGraph (Fin r)) p).degree x =
      blockCard p (Quotient.mk p x) - 1 := by
    rw [← card_neighborFinset_eq_degree]
    have hs : (samePart (⊤ : SimpleGraph (Fin r)) p).neighborFinset x =
        (univ.filter (fun y : Fin r => Quotient.mk p y = Quotient.mk p x)).erase x := by
      ext y
      simp only [mem_neighborFinset, mem_erase, mem_filter, mem_univ, true_and]
      constructor
      · intro ⟨hne, hr⟩; exact ⟨hne.symm, Quotient.sound (p.symm hr)⟩
      · intro ⟨hne, hq⟩; exact ⟨hne.symm, p.symm (Quotient.exact hq)⟩
    have hmemx : x ∈ univ.filter (fun y : Fin r => Quotient.mk p y = Quotient.mk p x) :=
      mem_filter.mpr ⟨mem_univ _, rfl⟩
    rw [hs, card_erase_of_mem hmemx]; rfl
  have hhand := (samePart (⊤ : SimpleGraph (Fin r)) p).sum_degrees_eq_twice_card_edges
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hhand
  have hgrp : ∑ x : Fin r, (samePart (⊤ : SimpleGraph (Fin r)) p).degree x =
      ∑ z : Quotient p, blockCard p z * (blockCard p z - 1) := by
    rw [← Finset.sum_fiberwise univ (Quotient.mk p)]
    apply sum_congr rfl
    intro z _
    have hc : ∀ x ∈ univ.filter (fun x : Fin r => Quotient.mk p x = z),
        (samePart (⊤ : SimpleGraph (Fin r)) p).degree x = blockCard p z - 1 := by
      intro x hx; rw [hdeg, (mem_filter.mp hx).2]
    rw [sum_congr rfl hc, sum_const, smul_eq_mul]; rfl
  rw [hgrp] at hhand
  unfold internal
  have htwo : 2 * (∑ z : Quotient p, blockCard p z * (blockCard p z - 1) / 2) =
      ∑ z : Quotient p, blockCard p z * (blockCard p z - 1) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    have hev : Even (blockCard p z * (blockCard p z - 1)) := by
      rcases Nat.even_or_odd (blockCard p z) with ⟨u, hu⟩ | ⟨u, hu⟩
      · rw [hu]; exact ⟨u * (u + u - 1), by ring⟩
      · rw [hu, show 2 * u + 1 - 1 = 2 * u by omega]; exact ⟨(2 * u + 1) * u, by ring⟩
    obtain ⟨w, hw⟩ := hev; omega
  omega

lemma weight_top_eq {r : ℕ} (p : Partition r) :
    weight p (univ : Finset (Fin r)) = ((shape p).map (fun x => 2 ^ x - 1)).sum := by
  let : Fintype (Quotient p) := Fintype.ofFinite _
  unfold shape
  have hrhs : (((univ : Finset (Quotient p)).val.map (blockCard p)).map (fun x => 2 ^ x - 1)).sum =
      ∑ z : Quotient p, (2 ^ blockCard p z - 1) := by
    rw [Multiset.map_map]; rfl
  rw [hrhs]
  unfold weight
  rw [← Finset.sum_fiberwise univ (Quotient.mk p)]
  apply sum_congr rfl
  intro z _
  let B := univ.filter (fun x : Fin r => Quotient.mk p x = z)
  have hcongr (x : Fin r) (hx : x ∈ B) :
      (univ.filter (fun y : Fin r => y < x ∧ p.r y x)).card =
      (B.filter (fun y : Fin r => y < x)).card := by
    apply congrArg Finset.card
    ext y
    simp only [mem_filter, mem_univ, true_and, B]
    have hxz := (mem_filter.mp hx).2
    constructor
    · intro ⟨h1, h2⟩; exact ⟨(Quotient.sound h2).trans hxz, h1⟩
    · intro ⟨h1, h2⟩; exact ⟨h2, Quotient.exact (h1.trans hxz.symm)⟩
  change ∑ x ∈ B, (2 : ℕ) ^ (univ.filter (fun y : Fin r => y < x ∧ p.r y x)).card = 2 ^ B.card - 1
  rw [sum_congr rfl (fun x hx => by rw [hcongr x hx])]
  have hgeom : ∀ (S : Finset (Fin r)),
      ∑ x ∈ S, (2 : ℕ) ^ (S.filter (fun y => y < x)).card = 2 ^ S.card - 1 := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      by_cases hne : S.Nonempty
      · let m := S.max' hne
        let T := S.erase m
        have hcard : S.card = T.card + 1 := (card_erase_add_one (max'_mem S hne)).symm
        have hsplit := sum_erase_add S (fun x => (2 : ℕ) ^ (S.filter (fun y => y < x)).card) (max'_mem S hne)
        rw [← hsplit]
        have hT (x : Fin r) (hx : x ∈ T) :
            (S.filter (fun y => y < x)).card = (T.filter (fun y => y < x)).card := by
          apply congrArg Finset.card; ext y
          simp only [mem_filter, T, mem_erase]
          constructor
          · rintro ⟨hy, hlt⟩
            refine ⟨⟨fun h => ?_, hy⟩, hlt⟩
            have hle : x ≤ m := le_max' S x (mem_of_mem_erase hx)
            rw [h] at hlt; exact not_lt_of_ge hle hlt
          · rintro ⟨⟨_, hy⟩, hlt⟩; exact ⟨hy, hlt⟩
        have hm : S.filter (fun y => y < m) = T := by
          ext y; simp only [mem_filter, T, mem_erase]
          constructor
          · rintro ⟨hy, hlt⟩; exact ⟨hlt.ne, hy⟩
          · rintro ⟨hne', hy⟩; exact ⟨hy, lt_of_le_of_ne (le_max' S y hy) hne'⟩
        rw [show (∑ x ∈ T, 2 ^ (S.filter (fun y => y < x)).card) =
              ∑ x ∈ T, 2 ^ (T.filter (fun y => y < x)).card from
            sum_congr rfl (fun x hx => by rw [hT x hx]),
          ih T (erase_ssubset (max'_mem S hne)), hm, hcard, pow_succ']
        have := Nat.two_pow_pos T.card; omega
      · simp [not_nonempty_iff_eq_empty.mp hne]
  exact hgeom B

lemma weight_top_parity {r : ℕ} (p : Partition r) :
    weight p (univ : Finset (Fin r)) ≡ blocks p [MOD 2] := by
  rw [weight_top_eq, ← shape_card]
  have hpos := shape_pos p
  generalize shape p = s at hpos
  induction s using Multiset.induction_on with
  | empty => simp [Nat.ModEq]
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have hx : 0 < x := hpos x (Multiset.mem_cons_self _ _)
    have hp2 : 2 ∣ 2 ^ x := dvd_pow_self 2 (by omega)
    have hxmod : 2 ^ x - 1 ≡ 1 [MOD 2] := by
      unfold Nat.ModEq
      have hp1 : 1 ≤ 2 ^ x := Nat.two_pow_pos x
      obtain ⟨u, hu⟩ := hp2
      omega
    have ih' := ih (fun y hy => hpos y (Multiset.mem_cons_of_mem hy))
    rw [add_comm s.card 1]
    exact hxmod.add ih'

lemma list_count_eq_card (L : List ℕ) (t : ℕ) :
    (univ.filter (fun i : Fin L.length => L.get i = t)).card = L.count t := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hsplit : (univ.filter (fun i : Fin (a :: L).length => (a :: L).get i = t)).card =
        (if a = t then 1 else 0) +
        (univ.filter (fun i : Fin L.length => L.get i = t)).card := by
      have h1 : (univ.filter (fun i : Fin (a :: L).length => (a :: L).get i = t)).card =
          ∑ i : Fin (L.length + 1), if (a :: L).get i = t then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
      have h2 : (univ.filter (fun i : Fin L.length => L.get i = t)).card =
          ∑ i : Fin L.length, if L.get i = t then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]
      rw [h1, h2, Fin.sum_univ_succ]
      rfl
    rw [hsplit, ih, List.count_cons]
    split_ifs with h <;> simp_all [beq_iff_eq, add_comm]

/-- Number of functions `c : Fin r → Fin L.length` with prescribed fiber sizes `L`. -/
noncomputable def ordCount (r : ℕ) (L : List ℕ) : ℕ :=
  (univ.filter (fun c : Fin r → Fin L.length =>
    ∀ i : Fin L.length, (univ.filter (fun x : Fin r => c x = i)).card = L.get i)).card

lemma ordCount_mul_prod (L : List ℕ) :
    ∀ (r : ℕ), L.sum = r →
      ordCount r L * (L.map Nat.factorial).prod = r.factorial := by
  induction L with
  | nil =>
    intro r hr; subst hr
    change (univ.filter (fun c : Fin 0 → Fin 0 =>
      ∀ i : Fin 0, (univ.filter (fun x : Fin 0 => c x = i)).card = [].get i)).card * 1 = 1
    rw [mul_one, show (univ.filter (fun c : Fin 0 → Fin 0 =>
      ∀ i : Fin 0, (univ.filter (fun x : Fin 0 => c x = i)).card = [].get i)) = univ from
      by ext c; simp, card_univ]
    exact Fintype.card_unique
  | cons a L ih =>
    intro r hr
    simp only [List.sum_cons] at hr
    let S := univ.filter (fun c : Fin r → Fin (a :: L).length =>
      ∀ i : Fin (a :: L).length, (univ.filter (fun x : Fin r => c x = i)).card = (a :: L).get i)
    let firstBlock (c : Fin r → Fin (a :: L).length) : Finset (Fin r) :=
      univ.filter (fun x : Fin r => c x = ⟨0, by simp⟩)
    let setsA := (univ : Finset (Fin r)).powersetCard a
    have hfib_card (A : Finset (Fin r)) (hA : A ∈ setsA) :
        (S.filter (fun c => firstBlock c = A)).card = ordCount L.sum L := by
      have hAcard : A.card = a := (mem_powersetCard.mp hA).2
      have hCcard : (univ \ A).card = L.sum := by
        rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hAcard]; omega
      let eC : {x : Fin r // x ∉ A} ≃ Fin L.sum :=
        Fintype.equivFinOfCardEq (by
          have : Fintype.card {x : Fin r // x ∉ A} = (univ \ A).card := by
            rw [Fintype.card_subtype]; congr 1; ext x; simp
          rw [this, hCcard])
      let T := univ.filter (fun d : Fin L.sum → Fin L.length =>
        ∀ j : Fin L.length, (univ.filter (fun y : Fin L.sum => d y = j)).card = L.get j)
      change (S.filter (fun c => firstBlock c = A)).card = T.card
      refine Finset.card_bij
        (fun c hc => fun y : Fin L.sum =>
          let x := (eC.symm y).val
          have hne0 : c x ≠ ⟨0, by simp⟩ := by
            intro h0
            have hmem : x ∈ firstBlock c := mem_filter.mpr ⟨mem_univ _, h0⟩
            rw [(mem_filter.mp hc).2] at hmem
            exact (eC.symm y).property hmem
          ⟨(c x).val - 1, by
            have hlt : (c x).val < L.length + 1 := (c x).isLt
            have hne' : (c x).val ≠ 0 := fun h => hne0 (Fin.ext h)
            omega⟩)
        ?_ ?_ ?_
      · intro c hc
        have hcS := (mem_filter.mp (mem_filter.mp hc).1).2
        have hcA := (mem_filter.mp hc).2
        have hne0_all (y : Fin L.sum) : c (eC.symm y).val ≠ ⟨0, by simp⟩ := by
          intro h0
          have hmem : (eC.symm y).val ∈ firstBlock c := mem_filter.mpr ⟨mem_univ _, h0⟩
          rw [hcA] at hmem
          exact (eC.symm y).property hmem
        refine mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩
        have hfib_eq : (univ.filter (fun y : Fin L.sum =>
            (⟨(c (eC.symm y).val).val - 1, by
              have hlt : (c (eC.symm y).val).val < L.length + 1 := (c (eC.symm y).val).isLt
              have hv0 : (c (eC.symm y).val).val ≠ 0 := fun h => hne0_all y (Fin.ext h)
              omega⟩ : Fin L.length) = j)).card =
            (univ.filter (fun x : Fin r => c x = j.succ)).card := by
          refine Finset.card_bij (fun y _ => (eC.symm y).val) ?_ ?_ ?_
          · intro y hy
            have he := congrArg Fin.val (mem_filter.mp hy).2
            dsimp only at he
            have hv0 : (c (eC.symm y).val).val ≠ 0 := fun h => hne0_all y (Fin.ext h)
            exact mem_filter.mpr ⟨mem_univ _, Fin.ext (by change _ = j.val + 1; omega)⟩
          · intro y1 y2 _ _ he
            exact eC.symm.injective (Subtype.ext he)
          · intro x hx
            have hcx : c x = j.succ := (mem_filter.mp hx).2
            have hxnA : x ∉ A := by
              intro hmem
              have := (mem_filter.mp (hcA.symm ▸ hmem)).2
              rw [hcx] at this; exact Fin.succ_ne_zero j this
            refine ⟨eC ⟨x, hxnA⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
            · apply Fin.ext; dsimp only; rw [Equiv.symm_apply_apply]; simp [hcx]
            · simp
        rw [hfib_eq, hcS j.succ]; rfl
      · intro c1 hc1 c2 hc2 heq
        have hA1 := (mem_filter.mp hc1).2
        have hA2 := (mem_filter.mp hc2).2
        have hne_c1 (x : Fin r) (hx : x ∉ A) : (c1 x).val ≠ 0 := fun h => hx (by
          rw [← hA1]; exact mem_filter.mpr ⟨mem_univ _, Fin.ext h⟩)
        have hne_c2 (x : Fin r) (hx : x ∉ A) : (c2 x).val ≠ 0 := fun h => hx (by
          rw [← hA2]; exact mem_filter.mpr ⟨mem_univ _, Fin.ext h⟩)
        funext x
        by_cases hx : x ∈ A
        · have h1 : c1 x = ⟨0, by simp⟩ := (mem_filter.mp (show x ∈ firstBlock c1 by rwa [hA1])).2
          have h2 : c2 x = ⟨0, by simp⟩ := (mem_filter.mp (show x ∈ firstBlock c2 by rwa [hA2])).2
          exact h1.trans h2.symm
        · have hy := congrArg Fin.val (congrFun heq (eC ⟨x, hx⟩))
          dsimp only at hy; rw [Equiv.symm_apply_apply] at hy
          change (c1 x).val - 1 = (c2 x).val - 1 at hy
          have h1 := hne_c1 x hx; have h2 := hne_c2 x hx
          exact Fin.ext (by omega)
      · intro d hd
        have hdT := (mem_filter.mp hd).2
        let c : Fin r → Fin (a :: L).length := fun x =>
          if hx : x ∈ A then ⟨0, by simp⟩ else (d (eC ⟨x, hx⟩)).succ
        have hcA : firstBlock c = A := by
          ext x; simp only [firstBlock, mem_filter, mem_univ, true_and, c]
          by_cases hx : x ∈ A
          · simp [hx]
          · simp [hx, Fin.succ_ne_zero]
        have hcS : c ∈ S := by
          refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
          cases i using Fin.cases with
          | zero =>
            change (firstBlock c).card = a
            rw [hcA, hAcard]
          | succ j =>
            have hfib_eq : (univ.filter (fun x : Fin r => c x = j.succ)).card =
                (univ.filter (fun y : Fin L.sum => d y = j)).card := by
              refine Finset.card_bij
                (fun x hx => eC ⟨x, fun hmem => by
                  have := (mem_filter.mp hx).2; simp [c, hmem] at this; exact Fin.succ_ne_zero j this.symm⟩)
                ?_ ?_ ?_
              · intro x hx
                have hcx := (mem_filter.mp hx).2
                have hxA : x ∉ A := fun hmem => by simp [c, hmem] at hcx; exact Fin.succ_ne_zero j hcx.symm
                simp only [c, hxA, ↓reduceDIte, Fin.succ_inj] at hcx
                exact mem_filter.mpr ⟨mem_univ _, hcx⟩
              · intro x1 x2 _ _ he
                exact congrArg Subtype.val (eC.injective he)
              · intro y hy
                refine ⟨(eC.symm y).val, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
                · simp only [c, (eC.symm y).property, ↓reduceDIte]
                  rw [show (⟨(eC.symm y).val, (eC.symm y).property⟩ : {x // x ∉ A}) = eC.symm y from rfl,
                    eC.apply_symm_apply, (mem_filter.mp hy).2]
                · simp
            rw [hfib_eq, hdT j]; rfl
        refine ⟨c, mem_filter.mpr ⟨hcS, hcA⟩, ?_⟩
        funext y; apply Fin.ext; dsimp only
        simp [c, (eC.symm y).property]
    have hmaps : ∀ c ∈ S, firstBlock c ∈ setsA := by
      intro c hc
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hc).2 ⟨0, by simp⟩⟩
    have hsplit : ordCount r (a :: L) = r.choose a * ordCount L.sum L := by
      change S.card = _
      rw [Finset.card_eq_sum_card_fiberwise (f:=firstBlock) (t:=setsA) hmaps]
      rw [sum_congr rfl hfib_card, sum_const, smul_eq_mul]
      congr 1; simp [setsA]
    have hch : r.choose a * a.factorial * L.sum.factorial = r.factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show a ≤ r by omega)
      rwa [show r - a = L.sum by omega] at h
    rw [hsplit, List.map_cons, List.prod_cons]
    calc
      r.choose a * ordCount L.sum L * (a.factorial * (L.map Nat.factorial).prod)
        = r.choose a * a.factorial * (ordCount L.sum L * (L.map Nat.factorial).prod) := by ring
      _ = r.choose a * a.factorial * L.sum.factorial := by rw [ih L.sum rfl]
      _ = r.factorial := hch

noncomputable def shapeCount (r : ℕ) (lam : Multiset ℕ) : ℕ :=
  (univ.filter (fun p : Partition r => shape p = lam)).card

noncomputable def shapeDenom (lam : Multiset ℕ) : ℕ :=
  (lam.map Nat.factorial).prod * ∏ t ∈ lam.toFinset, (lam.count t).factorial

lemma shapeCount_mul_denom {r : ℕ} (lam : Multiset ℕ)
    (hsum : lam.sum = r) (hpos : ∀ x ∈ lam, 0 < x) :
    shapeCount r lam * shapeDenom lam = r.factorial := by
  obtain ⟨L, hL⟩ := Quotient.exists_rep lam
  have hLeq : (L : Multiset ℕ) = lam := hL
  subst hLeq
  have hLsum : L.sum = r := by simpa using hsum
  have hLpos : ∀ i : Fin L.length, 0 < L.get i :=
    fun i => hpos (L.get i) (Multiset.mem_coe.mpr (List.get_mem L i))
  let S := univ.filter (fun c : Fin r → Fin L.length =>
    ∀ i : Fin L.length, (univ.filter (fun x : Fin r => c x = i)).card = L.get i)
  let P := univ.filter (fun p : Partition r => shape p = (L : Multiset ℕ))
  have hker_mem (c : Fin r → Fin L.length) (hc : c ∈ S) : Setoid.ker c ∈ P := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hcS := (mem_filter.mp hc).2
    let p := Setoid.ker c
    let : Fintype (Quotient p) := Fintype.ofFinite _
    have hsurj : Function.Surjective c := by
      intro i
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [hcS i]; exact hLpos i)
      exact ⟨x, (mem_filter.mp hx).2⟩
    let qE : Quotient p ≃ Fin L.length :=
      Equiv.ofBijective (Quotient.lift c (fun _ _ h => h)) ⟨
        fun a b h => by
          obtain ⟨x, rfl⟩ := Quotient.mk_surjective a
          obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
          exact Quotient.sound h,
        fun i => let ⟨x, hx⟩ := hsurj i; ⟨Quotient.mk p x, hx⟩⟩
    unfold shape
    have hbc (z : Quotient p) : blockCard p z = L.get (qE z) := by
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
      change blockCard p (Quotient.mk p x) = L.get (c x)
      unfold blockCard; rw [← hcS (c x)]
      congr 1; ext y; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => Quotient.exact (s:=p) h, fun h => Quotient.sound (s:=p) h⟩
    have hmap : (univ : Finset (Quotient p)).val.map (blockCard p) =
        (univ : Finset (Fin L.length)).val.map (fun i => L.get i) := by
      calc
        (univ : Finset (Quotient p)).val.map (blockCard p)
          = (univ : Finset (Quotient p)).val.map (fun z => L.get (qE z)) :=
            Multiset.map_congr rfl (fun z _ => hbc z)
        _ = ((univ : Finset (Quotient p)).val.map qE).map L.get := by
            rw [Multiset.map_map]; rfl
        _ = (univ : Finset (Fin L.length)).val.map L.get := by
            congr 1
            have : univ.map qE.toEmbedding = (univ : Finset (Fin L.length)) := by
              ext i; simp
            simpa only [Finset.map_val, Equiv.coe_toEmbedding] using congrArg Finset.val this
    rw [hmap]
    have hfin : (univ : Finset (Fin L.length)).val.map L.get = Multiset.ofList L := by
      have hlist : (List.finRange L.length).map L.get = L := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp
      change Multiset.ofList ((List.finRange L.length).map L.get) = Multiset.ofList L
      exact congrArg Multiset.ofList hlist
    exact hfin
  have hfib_card (p : Partition r) (hp : p ∈ P) :
      (S.filter (fun c => Setoid.ker c = p)).card =
      ∏ t ∈ (L : Multiset ℕ).toFinset, ((L : Multiset ℕ).count t).factorial := by
    let : Fintype (Quotient p) := Fintype.ofFinite _
    have hpL : shape p = (L : Multiset ℕ) := (mem_filter.mp hp).2
    let E := {e : Quotient p ≃ Fin L.length // ∀ z, blockCard p z = L.get (e z)}
    let : Fintype E := Fintype.ofFinite _
    have hbij_card : (S.filter (fun c => Setoid.ker c = p)).card = Fintype.card E := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact {
        toFun := fun ⟨c, hc⟩ =>
          have hcS := (mem_filter.mp (mem_filter.mp hc).1).2
          have hker := (mem_filter.mp hc).2
          have heq (x y : Fin r) : p.r x y ↔ c x = c y := by rw [← hker]; rfl
          have hsurj : Function.Surjective c := fun i => by
            obtain ⟨x, hx⟩ := card_pos.mp (by rw [hcS i]; exact hLpos i)
            exact ⟨x, (mem_filter.mp hx).2⟩
          let e : Quotient p ≃ Fin L.length :=
            Equiv.ofBijective (Quotient.lift c (fun _ _ h => (heq _ _).mp h)) ⟨
              fun a b h => by
                obtain ⟨x, rfl⟩ := Quotient.mk_surjective a
                obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
                exact Quotient.sound ((heq x y).mpr h),
              fun i => let ⟨x, hx⟩ := hsurj i; ⟨Quotient.mk p x, hx⟩⟩
          ⟨e, fun z => by
            obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
            change blockCard p (Quotient.mk p x) = L.get (c x)
            unfold blockCard; rw [← hcS (c x)]
            congr 1; ext y; simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun h => (heq y x).mp (Quotient.exact h),
              fun h => Quotient.sound ((heq y x).mpr h)⟩⟩
        invFun := fun ⟨e, he⟩ =>
          let c : Fin r → Fin L.length := fun x => e (Quotient.mk p x)
          ⟨c, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun i => by
            have hi : L.get i = blockCard p (e.symm i) := by
              have h0 := he (e.symm i); rw [e.apply_symm_apply] at h0; exact h0.symm
            rw [hi]; unfold blockCard
            have hset : univ.filter (fun x : Fin r => c x = i) =
                univ.filter (fun x : Fin r => Quotient.mk p x = e.symm i) := by
              ext x; simp only [mem_filter, mem_univ, true_and, c]
              exact ⟨fun h => e.injective (h.trans (e.apply_symm_apply i).symm),
                fun h => by rw [h, e.apply_symm_apply]⟩
            exact congrArg Finset.card hset⟩, by
            apply Setoid.ext; intro x y
            change e (Quotient.mk p x) = e (Quotient.mk p y) ↔ p.r x y
            rw [e.injective.eq_iff]; exact ⟨Quotient.exact, Quotient.sound⟩⟩⟩
        left_inv := fun ⟨c, _⟩ => Subtype.ext (funext fun _ => rfl)
        right_inv := fun ⟨e, _⟩ => Subtype.ext (Equiv.ext fun z => by
          obtain ⟨x, rfl⟩ := Quotient.mk_surjective z; rfl)
      }
    have hcnt_p (t : ℕ) : (univ.filter (fun z : Quotient p => blockCard p z = t)).card =
        (L : Multiset ℕ).count t := by
      have hm := congrArg (Multiset.count t) hpL
      unfold shape at hm
      rw [← hm, Multiset.count_map]
      change ((univ.filter (fun z : Quotient p => blockCard p z = t)).val).card =
        (Multiset.filter (fun z : Quotient p => t = blockCard p z) univ.val).card
      congr 1; rw [Finset.filter_val]; congr 1; funext z; exact propext eq_comm
    have hcnt_L (t : ℕ) : (univ.filter (fun i : Fin L.length => L.get i = t)).card =
        (L : Multiset ℕ).count t := by
      rw [Multiset.coe_count]; exact list_count_eq_card L t
    let eT (t : ℕ) : {z : Quotient p // blockCard p z = t} ≃ {i : Fin L.length // L.get i = t} :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype, Fintype.card_subtype, hcnt_p, hcnt_L])
    let memT_p (z : Quotient p) : blockCard p z ∈ (L : Multiset ℕ).toFinset := by
      rw [Multiset.mem_toFinset, ← hpL]; unfold shape
      exact Multiset.mem_map_of_mem _ (mem_univ z)
    let memT_L (i : Fin L.length) : L.get i ∈ (L : Multiset ℕ).toFinset :=
      Multiset.mem_toFinset.mpr (Multiset.mem_coe.mpr (List.get_mem L i))
    let eE : E ≃ ∀ t : (L : Multiset ℕ).toFinset,
        Equiv.Perm {i : Fin L.length // L.get i = t.val} :=
      { toFun := fun ⟨e, he⟩ t =>
          (eT t.val).symm.trans
            ({ toFun := fun ⟨z, hz⟩ => ⟨e z, (he z).symm.trans hz⟩
               invFun := fun ⟨i, hi⟩ => ⟨e.symm i, by
                 have := he (e.symm i); rw [e.apply_symm_apply] at this; exact this.trans hi⟩
               left_inv := fun ⟨z, _⟩ => Subtype.ext (e.symm_apply_apply z)
               right_inv := fun ⟨i, _⟩ => Subtype.ext (e.apply_symm_apply i) })
        invFun := fun g =>
          let fn : Quotient p → Fin L.length := fun z =>
            (g ⟨blockCard p z, memT_p z⟩ (eT (blockCard p z) ⟨z, rfl⟩)).val
          let gn : Fin L.length → Quotient p := fun i =>
            ((eT (L.get i)).symm ((g ⟨L.get i, memT_L i⟩).symm ⟨i, rfl⟩)).val
          have hfn (z) : L.get (fn z) = blockCard p z :=
            (g ⟨blockCard p z, memT_p z⟩ _).property
          have hgn (i) : blockCard p (gn i) = L.get i :=
            ((eT (L.get i)).symm _).property
          have hstepL (t1 t2 : (L : Multiset ℕ).toFinset) (he : t1.val = t2.val) (i : Fin L.length)
              (hi1 : L.get i = t1.val) (hi2 : L.get i = t2.val) :
              ((eT t1.val).symm ((g t1).symm ⟨i, hi1⟩)).val =
              ((eT t2.val).symm ((g t2).symm ⟨i, hi2⟩)).val := by
            have : t1 = t2 := Subtype.ext he; subst this; rfl
          have hstepR (t1 t2 : (L : Multiset ℕ).toFinset) (he : t1.val = t2.val) (z : Quotient p)
              (hz1 : blockCard p z = t1.val) (hz2 : blockCard p z = t2.val) :
              (g t1 (eT t1.val ⟨z, hz1⟩)).val = (g t2 (eT t2.val ⟨z, hz2⟩)).val := by
            have : t1 = t2 := Subtype.ext he; subst this; rfl
          ⟨{ toFun := fn
             invFun := gn
             left_inv := fun z => by
               change ((eT (L.get (fn z))).symm ((g ⟨L.get (fn z), memT_L (fn z)⟩).symm ⟨fn z, rfl⟩)).val = z
               rw [hstepL ⟨L.get (fn z), memT_L (fn z)⟩ ⟨blockCard p z, memT_p z⟩ (hfn z) (fn z) rfl (hfn z)]
               exact congrArg Subtype.val (show (eT (blockCard p z)).symm
                 ((g ⟨blockCard p z, memT_p z⟩).symm
                   (g ⟨blockCard p z, memT_p z⟩ (eT (blockCard p z) ⟨z, rfl⟩))) = ⟨z, rfl⟩ by
                 rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])
             right_inv := fun i => by
               change (g ⟨blockCard p (gn i), memT_p (gn i)⟩ (eT (blockCard p (gn i)) ⟨gn i, rfl⟩)).val = i
               rw [hstepR ⟨blockCard p (gn i), memT_p (gn i)⟩ ⟨L.get i, memT_L i⟩ (hgn i) (gn i) rfl (hgn i)]
               exact congrArg Subtype.val (show g ⟨L.get i, memT_L i⟩
                 (eT (L.get i) ((eT (L.get i)).symm
                   ((g ⟨L.get i, memT_L i⟩).symm ⟨i, rfl⟩))) = ⟨i, rfl⟩ by
                 rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]) }, fun z => (hfn z).symm⟩
        left_inv := fun ⟨e, he⟩ => Subtype.ext (Equiv.ext fun z => by
          dsimp only
          change e ((eT (blockCard p z)).symm (eT (blockCard p z) ⟨z, rfl⟩)).val = e z
          rw [Equiv.symm_apply_apply])
        right_inv := fun g => funext fun t => Equiv.ext fun ⟨i, hi⟩ => by
          apply Subtype.ext; dsimp only [Equiv.trans_apply]
          let z := ((eT t.val).symm ⟨i, hi⟩).val
          have hz : blockCard p z = t.val := ((eT t.val).symm ⟨i, hi⟩).property
          have hstepR : ∀ (t1 t2 : (L : Multiset ℕ).toFinset) (he : t1.val = t2.val) (w : Quotient p)
              (hw1 : blockCard p w = t1.val) (hw2 : blockCard p w = t2.val),
              (g t1 (eT t1.val ⟨w, hw1⟩)).val = (g t2 (eT t2.val ⟨w, hw2⟩)).val := by
            intro _ _ he _ _ _; have := Subtype.ext he; subst this; rfl
          change (g ⟨blockCard p z, memT_p z⟩ (eT (blockCard p z) ⟨z, rfl⟩)).val =
            (g t ⟨i, hi⟩).val
          rw [hstepR ⟨blockCard p z, memT_p z⟩ t hz z rfl hz]
          exact congrArg (fun x => (g t x).val) (show eT t.val ⟨z, hz⟩ = ⟨i, hi⟩ by
            exact (eT t.val).apply_symm_apply ⟨i, hi⟩) }
    let : ∀ t : (L : Multiset ℕ).toFinset,
        Fintype (Equiv.Perm {i : Fin L.length // L.get i = t.val}) :=
      fun _ => Fintype.ofFinite _
    rw [hbij_card, Fintype.card_congr eE, Fintype.card_pi]
    rw [show (∏ i : (L : Multiset ℕ).toFinset,
          Fintype.card (Equiv.Perm {i_1 : Fin L.length // L.get i_1 = i.val})) =
        ∏ i : (L : Multiset ℕ).toFinset, ((L : Multiset ℕ).count i.val).factorial from
      prod_congr rfl (fun i _ => by
        calc Fintype.card (Equiv.Perm {i_1 : Fin L.length // L.get i_1 = i.val})
            = (Fintype.card {i_1 : Fin L.length // L.get i_1 = i.val}).factorial := by
                convert Fintype.card_perm (α := {i_1 : Fin L.length // L.get i_1 = i.val})
          _ = ((L : Multiset ℕ).count i.val).factorial := by
                rw [Fintype.card_subtype, hcnt_L])]
    exact Finset.prod_coe_sort (L : Multiset ℕ).toFinset
      (fun t => ((L : Multiset ℕ).count t).factorial)
  have hsum_eq : ordCount r L = shapeCount r (L : Multiset ℕ) *
      ∏ t ∈ (L : Multiset ℕ).toFinset, ((L : Multiset ℕ).count t).factorial := by
    change S.card = _
    rw [Finset.card_eq_sum_card_fiberwise (f:=Setoid.ker) (t:=P) hker_mem]
    rw [sum_congr rfl hfib_card, sum_const, smul_eq_mul]; rfl
  have hprod_eq : ((L : Multiset ℕ).map Nat.factorial).prod = (L.map Nat.factorial).prod := by
    simp
  unfold shapeDenom
  rw [hprod_eq, mul_comm (L.map Nat.factorial).prod, ← mul_assoc, ← hsum_eq]
  exact ordCount_mul_prod L r hLsum

def v2 (m : ℕ) : ℕ := m.factorization 2

lemma v2_multiset_prod (s : Multiset ℕ) (h : ∀ x ∈ s, x ≠ 0) :
    v2 s.prod = (s.map v2).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [v2]
  | cons a s ih =>
    simp only [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    have ha : a ≠ 0 := h a (Multiset.mem_cons_self _ _)
    have hs : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => h 0 (Multiset.mem_cons_of_mem h0) rfl)
    have hih := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    unfold v2 at hih ⊢
    rw [Nat.factorization_mul ha hs, Finsupp.add_apply, hih]

lemma v2_finset_prod {ι : Type} (s : Finset ι) (g : ι → ℕ) (h : ∀ i ∈ s, g i ≠ 0) :
    v2 (∏ i ∈ s, g i) = ∑ i ∈ s, v2 (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [v2]
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have h1 : g i ≠ 0 := h i (mem_insert_self _ _)
    have h2 : ∏ j ∈ s, g j ≠ 0 := prod_ne_zero_iff.mpr (fun j hj => h j (mem_insert_of_mem hj))
    have hih := ih (fun j hj => h j (mem_insert_of_mem hj))
    unfold v2 at hih ⊢
    rw [Nat.factorization_mul h1 h2, Finsupp.add_apply, hih]

/-- Key formula relating `v2` of a shape's total coefficient to binary digit sums. -/
lemma v2_shape_coeff {r : ℕ} (hr : 1 ≤ r) (lam : Multiset ℕ)
    (hsum : lam.sum = r) (hpos : ∀ x ∈ lam, 0 < x) :
    v2 (shapeCount r lam * (lam.card - 1).factorial *
      2 ^ (lam.map (fun x => x * (x - 1) / 2)).sum) + bitSum r + bitSum (lam.card - 1) =
    (r - 1) + ((lam.map (fun x => x * (x - 1) / 2 + bitSum x)).sum - r) +
      ∑ t ∈ lam.toFinset, bitSum (lam.count t) := by
  have hmul := shapeCount_mul_denom lam hsum hpos
  have hsc_ne : shapeCount r lam ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact Nat.factorial_ne_zero r hmul.symm
  have hd_ne : shapeDenom lam ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact Nat.factorial_ne_zero r hmul.symm
  have hfac_ne : (lam.card - 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  let e := (lam.map (fun x => x * (x - 1) / 2)).sum
  have h2e_ne : 2 ^ e ≠ 0 := pow_ne_zero _ (by decide)
  have hv_prod : v2 (shapeCount r lam * (lam.card - 1).factorial * 2 ^ e) =
      v2 (shapeCount r lam) + cost (lam.card - 1) + e := by
    have hf1 : v2 (shapeCount r lam * (lam.card - 1).factorial * 2 ^ e) =
        v2 (shapeCount r lam * (lam.card - 1).factorial) + v2 (2 ^ e) := by
      unfold v2; rw [Nat.factorization_mul (mul_ne_zero hsc_ne hfac_ne) h2e_ne, Finsupp.add_apply]
    have hf2 : v2 (shapeCount r lam * (lam.card - 1).factorial) =
        v2 (shapeCount r lam) + v2 (lam.card - 1).factorial := by
      unfold v2; rw [Nat.factorization_mul hsc_ne hfac_ne, Finsupp.add_apply]
    have hf3 : v2 (2 ^ e) = e := by
      unfold v2; rw [Nat.factorization_pow]; simp [Nat.Prime.factorization_self Nat.prime_two]
    rw [hf1, hf2, hf3]; rfl
  have hv_eq : v2 (shapeCount r lam) + v2 (shapeDenom lam) = cost r := by
    have h1 := congrArg v2 hmul
    have h2 : v2 (shapeCount r lam * shapeDenom lam) = v2 (shapeCount r lam) + v2 (shapeDenom lam) := by
      unfold v2; rw [Nat.factorization_mul hsc_ne hd_ne, Finsupp.add_apply]
    exact h2.symm.trans h1
  have hsum_split : (lam.map (fun x => x - bitSum x)).sum + (lam.map bitSum).sum = r := by
    rw [← hsum]
    clear hmul hsc_ne hd_ne hfac_ne h2e_ne hv_prod hv_eq hsum hpos hr
    induction lam using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      have ha := cost_add_bitSum a; omega
  have hcnt_split : (∑ t ∈ lam.toFinset, (lam.count t - bitSum (lam.count t))) +
      ∑ t ∈ lam.toFinset, bitSum (lam.count t) = lam.card := by
    rw [← sum_add_distrib]
    have hle (t : ℕ) : bitSum (lam.count t) ≤ lam.count t := by
      have := cost_add_bitSum (lam.count t); omega
    rw [sum_congr rfl (fun t _ => Nat.sub_add_cancel (hle t))]
    exact Multiset.toFinset_sum_count_eq lam
  have h1 : v2 (lam.map Nat.factorial).prod = (lam.map (fun x => x - bitSum x)).sum := by
    rw [v2_multiset_prod _ (by
      intro y hy; obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hy; exact Nat.factorial_ne_zero x)]
    rw [Multiset.map_map]; congr 1
    apply Multiset.map_congr rfl; intro x _
    change cost x = x - bitSum x
    have := cost_add_bitSum x; omega
  have h2 : v2 (∏ t ∈ lam.toFinset, (lam.count t).factorial) =
      ∑ t ∈ lam.toFinset, (lam.count t - bitSum (lam.count t)) := by
    rw [v2_finset_prod _ _ (fun t _ => Nat.factorial_ne_zero _)]
    apply sum_congr rfl; intro t _
    change cost (lam.count t) = lam.count t - bitSum (lam.count t)
    have := cost_add_bitSum (lam.count t); omega
  have hd_v : v2 (shapeDenom lam) =
      (lam.map (fun x => x - bitSum x)).sum +
      ∑ t ∈ lam.toFinset, (lam.count t - bitSum (lam.count t)) := by
    unfold shapeDenom
    have ha : (lam.map Nat.factorial).prod ≠ 0 :=
      Multiset.prod_ne_zero (fun h0 => by
        obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp h0; exact Nat.factorial_ne_zero x hx)
    have hb : (∏ t ∈ lam.toFinset, (lam.count t).factorial) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun _ _ => Nat.factorial_ne_zero _)
    have hm : v2 ((lam.map Nat.factorial).prod * ∏ t ∈ lam.toFinset, (lam.count t).factorial) =
        v2 (lam.map Nat.factorial).prod + v2 (∏ t ∈ lam.toFinset, (lam.count t).factorial) := by
      unfold v2; rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    rw [hm, h1, h2]
  have hex_split : (lam.map (fun x => x * (x - 1) / 2 + bitSum x)).sum =
      e + (lam.map bitSum).sum := by
    dsimp only [e]
    clear hmul hsc_ne hd_ne hfac_ne h2e_ne hv_prod hv_eq hsum_split hcnt_split h1 h2 hd_v hsum hpos hr
    induction lam using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons]; rw [ih]; omega
  have hex_ge : r ≤ (lam.map (fun x => x * (x - 1) / 2 + bitSum x)).sum := by
    rw [← hsum]
    clear hmul hsc_ne hd_ne hfac_ne h2e_ne hv_prod hv_eq hsum_split hcnt_split h1 h2 hd_v hex_split hsum hr
    induction lam using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      have := block_excess_nonneg a (hpos a (Multiset.mem_cons_self _ _))
      have := ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
      omega
  have hcard_pos : 1 ≤ lam.card := by
    by_contra h0; push Not at h0
    have : lam = 0 := Multiset.card_eq_zero.mp (by omega)
    subst this; simp at hsum; omega
  have hr_c := cost_add_bitSum r
  have hb_c := cost_add_bitSum (lam.card - 1)
  rw [hv_prod]
  omega

def canonShape (s : ℕ) : Multiset ℕ :=
  2 ::ₘ Multiset.replicate (2 ^ s - 2) 1

theorem unique_pow2_shape {s : ℕ} (hs : 2 ≤ s) (lam : Multiset ℕ)
    (hsum : lam.sum = 2 ^ s) (hpos : ∀ x ∈ lam, 0 < x) (hodd : Odd lam.card) :
    let v := v2 (shapeCount (2 ^ s) lam * (lam.card - 1).factorial *
      2 ^ (lam.map (fun x => x * (x - 1) / 2)).sum)
    (lam = canonShape s → v = 2 ^ s - 1) ∧
    (lam ≠ canonShape s → 2 ^ s ≤ v) := by
  have hp4 : 4 ≤ 2 ^ s := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hs)
  have hkey := v2_shape_coeff (show 1 ≤ 2 ^ s by omega) lam hsum hpos
  rw [bitSum_pow2 s] at hkey
  have hcard_odd : bitSum lam.card = bitSum (lam.card - 1) + 1 := by
    obtain ⟨u, hu⟩ := hodd
    rw [hu, show 2 * u + 1 - 1 = 2 * u by omega, bitSum_odd, bitSum_even]; omega
  have hcnt_sum : ∑ t ∈ lam.toFinset, lam.count t = lam.card :=
    Multiset.toFinset_sum_count_eq lam
  have hsub : bitSum lam.card ≤ ∑ t ∈ lam.toFinset, bitSum (lam.count t) := by
    rw [← hcnt_sum]; exact bitSum_finset_sum_le lam.toFinset (fun t => lam.count t)
  constructor
  · intro hlam
    subst hlam
    unfold canonShape at hkey ⊢
    have hcard : (2 ::ₘ Multiset.replicate (2 ^ s - 2) 1).card = 2 ^ s - 1 := by simp; omega
    have hexc : ((2 ::ₘ Multiset.replicate (2 ^ s - 2) 1).map
        (fun x => x * (x - 1) / 2 + bitSum x)).sum = 2 ^ s := by
      simp only [Multiset.map_cons, Multiset.map_replicate, Multiset.sum_cons,
        Multiset.sum_replicate, smul_eq_mul,
        show 2 * (2 - 1) / 2 + bitSum 2 = 2 by simp [bitSum_two],
        show 1 * (1 - 1) / 2 + bitSum 1 = 1 by simp [bitSum_one]]
      omega
    have htf : (2 ::ₘ Multiset.replicate (2 ^ s - 2) 1).toFinset = {1, 2} := by
      ext t; simp only [Multiset.mem_toFinset, Multiset.mem_cons, Multiset.mem_replicate,
        mem_insert, mem_singleton]
      constructor
      · rintro (rfl | ⟨_, rfl⟩) <;> simp
      · rintro (rfl | rfl)
        · exact Or.inr ⟨by omega, rfl⟩
        · exact Or.inl rfl
    have hsum_cnt : ∑ t ∈ (2 ::ₘ Multiset.replicate (2 ^ s - 2) 1).toFinset,
        bitSum ((2 ::ₘ Multiset.replicate (2 ^ s - 2) 1).count t) = s := by
      rw [htf, sum_pair (by decide : (1 : ℕ) ≠ 2)]
      simp only [Multiset.count_cons, Multiset.count_replicate,
        show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
        zero_add, add_zero, bitSum_one]
      have h2eq : 2 ^ s - 2 = 2 * (2 ^ (s - 1) - 1) := by
        have hp : 2 ^ s = 2 * 2 ^ (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
        have := Nat.two_pow_pos (s - 1); omega
      rw [h2eq, bitSum_even, bitSum_pow2_sub_one]; omega
    have hbs_b : bitSum ((2 ::ₘ Multiset.replicate (2 ^ s - 2) 1).card - 1) = s - 1 := by
      rw [hcard, show 2 ^ s - 1 - 1 = 2 * (2 ^ (s - 1) - 1) by
        have hp : 2 ^ s = 2 * 2 ^ (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
        have := Nat.two_pow_pos (s - 1); omega, bitSum_even, bitSum_pow2_sub_one]
    rw [hexc, hsum_cnt, hbs_b] at hkey
    omega
  · intro hne
    by_cases hbig : ∃ x ∈ lam, 3 ≤ x
    · obtain ⟨x0, hx0, hx3⟩ := hbig
      have hex2 : 2 ^ s + 2 ≤ (lam.map (fun x => x * (x - 1) / 2 + bitSum x)).sum := by
        obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hx0
        rw [hrest] at hsum hpos ⊢
        simp only [Multiset.sum_cons, Multiset.map_cons] at hsum ⊢
        have h1 := block_excess_ge_two x0 hx3
        have h2 : rest.sum ≤ (rest.map (fun x => x * (x - 1) / 2 + bitSum x)).sum := by
          have hrp : ∀ y ∈ rest, 0 < y := fun y hy => hpos y (Multiset.mem_cons_of_mem hy)
          clear hsum hpos h1 hx3 hrest hx0 hkey hcard_odd hcnt_sum hsub hne hp4 hodd hs
          induction rest using Multiset.induction_on with
          | empty => simp
          | cons a t ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons]
            have ha := block_excess_nonneg a (hrp a (Multiset.mem_cons_self _ _))
            have ih' := ih (fun y hy => hrp y (Multiset.mem_cons_of_mem hy))
            omega
        omega
      omega
    · push Not at hbig
      have hall12 : ∀ x ∈ lam, x = 1 ∨ x = 2 := fun x hx => by
        have := hpos x hx; have := hbig x hx; omega
      let j := lam.count 2
      let m1 := lam.count 1
      have hlam_eq : lam = Multiset.replicate m1 1 + Multiset.replicate j 2 := by
        ext x
        rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
        by_cases hx1 : x = 1
        · subst hx1; simp [m1]
        · by_cases hx2 : x = 2
          · subst hx2; simp [j]
          · simp only [Ne.symm hx1, Ne.symm hx2, ↓reduceIte, add_zero]
            by_contra hc; rcases hall12 x (Multiset.count_pos.mp (Nat.pos_of_ne_zero hc)) with rfl | rfl <;> contradiction
      have hsum_jm : m1 + 2 * j = 2 ^ s := by
        have h1 := congrArg Multiset.sum hlam_eq
        rw [hsum, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
          smul_eq_mul, smul_eq_mul, mul_one] at h1
        omega
      have hcard_jm : lam.card = m1 + j := by
        have h1 := congrArg Multiset.card hlam_eq
        simpa only [Multiset.card_add, Multiset.card_replicate] using h1
      have hj_odd : Odd j := by
        obtain ⟨u, hu⟩ := hodd
        rw [hcard_jm] at hu
        have hev : Even (2 ^ s) := ⟨2 ^ (s - 1), by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
          ring⟩
        obtain ⟨w, hw⟩ := hev
        exact ⟨w - u - 1, by omega⟩
      have hj_ne_one : j ≠ 1 := by
        intro hj1; apply hne
        rw [hlam_eq, hj1, show m1 = 2 ^ s - 2 by omega]
        unfold canonShape
        rw [Multiset.replicate_one, add_comm]
        rfl
      have hj_ge3 : 3 ≤ j := by obtain ⟨u, hu⟩ := hj_odd; omega
      have hsub_tf : lam.toFinset ⊆ {1, 2} := fun x hx => by
        rcases hall12 x (Multiset.mem_toFinset.mp hx) with rfl | rfl <;> simp
      have hcnt_jm : ∑ t ∈ lam.toFinset, bitSum (lam.count t) = bitSum m1 + bitSum j := by
        calc
          ∑ t ∈ lam.toFinset, bitSum (lam.count t)
            = ∑ t ∈ ({1, 2} : Finset ℕ), bitSum (lam.count t) :=
              sum_subset hsub_tf (fun t _ ht => by
                rw [Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using ht), bitSum_zero])
          _ = bitSum m1 + bitSum j := by rw [sum_pair (by decide : (1 : ℕ) ≠ 2)]
      have hcard_sub : lam.card - 1 = 2 ^ s - 1 - j := by omega
      have hbs_j_ge2 : 2 ≤ bitSum j := bitSum_ge_two_of_odd_ge_three hj_odd hj_ge3
      have hdiff : bitSum m1 + bitSum j ≥ bitSum (lam.card - 1) + 2 := by
        obtain ⟨u, hu⟩ := hj_odd
        have hp : 2 ^ s = 2 * 2 ^ (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
        by_cases hm0 : m1 = 0
        · have hj_eq : j = 2 ^ (s - 1) := by omega
          have : 2 ∣ 2 ^ (s - 1) := dvd_pow_self 2 (by omega)
          obtain ⟨w, hw⟩ := this; omega
        · have h2u_lt : 2 * u < 2 ^ (s - 1) := by omega
          have hm1_2 : m1 = 2 * (2 ^ (s - 1) - 1 - 2 * u) := by omega
          have hc1 := bitSum_compl (s:=s - 1) (j:=2 * u) h2u_lt
          have hc2 := bitSum_compl (s:=s) (j:=j) (by omega)
          rw [bitSum_even] at hc1
          rw [hm1_2, bitSum_even, hcard_sub]
          have hbj : bitSum j = 1 + bitSum u := by rw [hu, bitSum_odd]
          omega
      rw [hcnt_jm] at hkey
      omega

/-- Exact 2-adic valuation of `connectingCount (K_{2^s} ∨ I_k)` for all `s ≥ 2` and `k ≥ 2^s`. -/
theorem split_pow2_v2 {s k : ℕ} (hs : 2 ≤ s) (hk : 2 ^ s ≤ k) :
    2 ^ (2 ^ s - 1) ∣ connectingCount (joinInd (⊤ : SimpleGraph (Fin (2 ^ s))) k) ∧
    ¬ 2 ^ (2 ^ s) ∣ connectingCount (joinInd (⊤ : SimpleGraph (Fin (2 ^ s))) k) := by
  let r := 2 ^ s
  have hr_pos : 0 < r := Nat.two_pow_pos s
  let o : Fin r := ⟨0, hr_pos⟩
  have hf := Stars.formula o (⊤ : SimpleGraph (Fin r)) (fun _ : Fin k => (univ : Finset (Fin r)))
  have hterm_eq (p : Partition r) :
      term (⊤ : SimpleGraph (Fin r)) (fun _ : Fin k => (univ : Finset (Fin r))) p =
      (-1 : ℤ) ^ (blocks p - 1) * (blocks p - 1).factorial *
        (2 : ℤ) ^ internal (⊤ : SimpleGraph (Fin r)) p * (weight p univ : ℤ) ^ k := by
    unfold term; simp [prod_const, card_univ, Fintype.card_fin]
  let shapes : Finset (Multiset ℕ) := (univ : Finset (Partition r)).image (shape (r:=r))
  have hgrp : (connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) : ℤ) =
      ∑ lam ∈ shapes,
        (-1 : ℤ) ^ (lam.card - 1) *
          (((shapeCount r lam * (lam.card - 1).factorial *
            2 ^ (lam.map (fun x => x * (x - 1) / 2)).sum : ℕ) : ℤ)) *
          ((((lam.map (fun x => 2 ^ x - 1)).sum : ℕ) : ℤ)) ^ k := by
    rw [show joinInd (⊤ : SimpleGraph (Fin r)) k =
      Stars.attach (⊤ : SimpleGraph (Fin r)) (fun _ : Fin k => univ) from rfl, hf]
    rw [← Finset.sum_fiberwise_of_maps_to (g:=shape (r:=r)) (t:=shapes)
      (fun p _ => mem_image_of_mem (shape (r:=r)) (mem_univ p))]
    apply sum_congr rfl; intro lam _
    have hconst : ∀ p ∈ univ.filter (fun p : Partition r => shape p = lam),
        term (⊤ : SimpleGraph (Fin r)) (fun _ : Fin k => univ) p =
        (-1 : ℤ) ^ (lam.card - 1) * (lam.card - 1).factorial *
          (2 : ℤ) ^ (lam.map (fun x => x * (x - 1) / 2)).sum *
          ((((lam.map (fun x => 2 ^ x - 1)).sum : ℕ) : ℤ)) ^ k := by
      intro p hp
      have hs' := (mem_filter.mp hp).2
      rw [hterm_eq, ← shape_card, internal_top_eq, weight_top_eq, hs']
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
    change (shapeCount r lam : ℤ) * _ = _
    push_cast; ring
  have hr4 : 4 ≤ r := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hs)
  have hsum0 : (canonShape s).sum = r := by
    unfold canonShape; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega
  have hpos0 : ∀ x ∈ canonShape s, 0 < x := by
    intro x hx; unfold canonShape at hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · omega
    · rw [(Multiset.mem_replicate.mp hx').2]; omega
  have hlam0_mem : canonShape s ∈ shapes := by
    have hsc_ne : shapeCount r (canonShape s) ≠ 0 := by
      intro h0
      have hm := shapeCount_mul_denom (canonShape s) hsum0 hpos0
      rw [h0, zero_mul] at hm; exact Nat.factorial_ne_zero r hm.symm
    obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hsc_ne)
    exact mem_image.mpr ⟨p, mem_univ p, (mem_filter.mp hp).2⟩
  let S (lam : Multiset ℕ) : ℤ :=
    (-1 : ℤ) ^ (lam.card - 1) *
      (((shapeCount r lam * (lam.card - 1).factorial *
        2 ^ (lam.map (fun x => x * (x - 1) / 2)).sum : ℕ) : ℤ)) *
      ((((lam.map (fun x => 2 ^ x - 1)).sum : ℕ) : ℤ)) ^ k
  have hother (lam : Multiset ℕ) (hmem : lam ∈ shapes) (hne : lam ≠ canonShape s) :
      (2 : ℤ) ^ r ∣ S lam := by
    obtain ⟨p, _, rfl⟩ := mem_image.mp hmem
    by_cases hodd : Odd (shape p).card
    · have hu := (unique_pow2_shape hs (shape p) (shape_sum p) (shape_pos p) hodd).2 hne
      let C := shapeCount r (shape p) * ((shape p).card - 1).factorial *
        2 ^ ((shape p).map (fun x => x * (x - 1) / 2)).sum
      have hC_ne : C ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero ?_ (Nat.factorial_ne_zero _)) (pow_ne_zero _ (by decide))
        intro h0
        have hm := shapeCount_mul_denom (shape p) (shape_sum p) (shape_pos p)
        rw [h0, zero_mul] at hm; exact Nat.factorial_ne_zero r hm.symm
      have hd_nat : 2 ^ r ∣ C :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hC_ne).mpr hu
      have hd_int : (2 : ℤ) ^ r ∣ (C : ℤ) := by exact_mod_cast hd_nat
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_int _) _
    · have hev : Even (blocks p) := by
        rw [← shape_card]; exact Nat.not_odd_iff_even.mp hodd
      have hw_even : 2 ∣ ((shape p).map (fun x => 2 ^ x - 1)).sum := by
        rw [← weight_top_eq]
        have hm := weight_top_parity p
        obtain ⟨u, hu⟩ := hev
        unfold Nat.ModEq at hm; omega
      have hwk : 2 ^ r ∣ (((shape p).map (fun x => 2 ^ x - 1)).sum) ^ k :=
        (Nat.pow_dvd_pow 2 hk).trans (pow_dvd_pow_of_dvd hw_even k)
      have hwk_int : (2 : ℤ) ^ r ∣ ((((shape p).map (fun x => 2 ^ x - 1)).sum : ℕ) : ℤ) ^ k := by
        exact_mod_cast hwk
      exact dvd_mul_of_dvd_right hwk_int _
  have hmain : (2 : ℤ) ^ (r - 1) ∣ S (canonShape s) ∧ ¬ (2 : ℤ) ^ r ∣ S (canonShape s) := by
    have hev_r : Even r := ⟨2 ^ (s - 1), by
      change 2 ^ s = 2 ^ (s - 1) + 2 ^ (s - 1)
      have hp : 2 ^ s = 2 * 2 ^ (s - 1) := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
      omega⟩
    have hodd0 : Odd (canonShape s).card := by
      unfold canonShape
      have : (2 ::ₘ Multiset.replicate (r - 2) 1).card = r - 1 := by simp; omega
      rw [this]
      obtain ⟨u, hu⟩ := hev_r
      exact ⟨u - 1, by omega⟩
    let C0 := shapeCount r (canonShape s) * ((canonShape s).card - 1).factorial *
      2 ^ ((canonShape s).map (fun x => x * (x - 1) / 2)).sum
    have hC0_ne : C0 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ (Nat.factorial_ne_zero _)) (pow_ne_zero _ (by decide))
      intro h0
      have hm := shapeCount_mul_denom (canonShape s) hsum0 hpos0
      rw [h0, zero_mul] at hm; exact Nat.factorial_ne_zero r hm.symm
    have hv0 : v2 C0 = r - 1 :=
      (unique_pow2_shape hs (canonShape s) hsum0 hpos0 hodd0).1 rfl
    have hW0 : ((canonShape s).map (fun x => 2 ^ x - 1)).sum = r + 1 := by
      unfold canonShape
      simp only [Multiset.map_cons, Multiset.map_replicate, Multiset.sum_cons,
        Multiset.sum_replicate, smul_eq_mul,
        show 2 ^ 2 - 1 = 3 by decide, show 2 ^ 1 - 1 = 1 by decide]
      omega
    have hW0_odd : Odd ((r + 1) ^ k) := by
      obtain ⟨u, hu⟩ := hev_r
      exact Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr ⟨u, by omega⟩).pow_left k)
    have hsign_dvd : (2 : ℤ) ^ (r - 1) ∣ (C0 : ℤ) := by
      exact_mod_cast (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hC0_ne).mpr (le_of_eq hv0.symm)
    have hsign_ndvd : ¬ (2 : ℤ) ^ r ∣ (C0 : ℤ) := by
      intro hd
      have hdn : 2 ^ r ∣ C0 := by exact_mod_cast hd
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hC0_ne).mp hdn
      change r ≤ v2 C0 at hle; omega
    have hS0 : S (canonShape s) = (-1 : ℤ) ^ ((canonShape s).card - 1) * (C0 : ℤ) * ((r + 1) ^ k : ℕ) := by
      dsimp only [S, C0]; rw [hW0]; push_cast; rfl
    rw [hS0]
    refine ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hsign_dvd _) _, fun hd => hsign_ndvd ?_⟩
    have h1 : (2 : ℤ) ^ r ∣ (C0 : ℤ) * ((r + 1) ^ k : ℕ) := by
      have hs1 : (-1 : ℤ) ^ ((canonShape s).card - 1) = 1 ∨
          (-1 : ℤ) ^ ((canonShape s).card - 1) = -1 := neg_one_pow_eq_or ℤ _
      rcases hs1 with h | h <;> rw [h] at hd
      · simpa using hd
      · simpa using hd.neg_right
    have h1n : 2 ^ r ∣ C0 * (r + 1) ^ k := by exact_mod_cast h1
    exact_mod_cast ((Nat.coprime_two_left.mpr hW0_odd).pow_left r).dvd_of_dvd_mul_right h1n
  have hsum_split : (connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) : ℤ) =
      S (canonShape s) + ∑ lam ∈ shapes.erase (canonShape s), S lam := by
    rw [hgrp, ← add_sum_erase shapes S hlam0_mem]
  have hrest_dvd : (2 : ℤ) ^ r ∣ ∑ lam ∈ shapes.erase (canonShape s), S lam :=
    dvd_sum (fun lam hmem => hother lam (mem_of_mem_erase hmem) (ne_of_mem_erase hmem))
  have hrest_dvd' : (2 : ℤ) ^ (r - 1) ∣ ∑ lam ∈ shapes.erase (canonShape s), S lam :=
    (pow_dvd_pow (2 : ℤ) (Nat.sub_le r 1)).trans hrest_dvd
  constructor
  · have hd_int : (2 : ℤ) ^ (r - 1) ∣ (connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) : ℤ) := by
      rw [hsum_split]; exact dvd_add hmain.1 hrest_dvd'
    exact_mod_cast hd_int
  · intro hd
    have hd_int : (2 : ℤ) ^ r ∣ (connectingCount (joinInd (⊤ : SimpleGraph (Fin r)) k) : ℤ) := by
      exact_mod_cast hd
    rw [hsum_split] at hd_int
    exact hmain.2 ((dvd_add_left hrest_dvd).mp hd_int)

/-- Elementary cut union bound for `K_r`: for `r ≥ 7`, at least 3/4 of spanning subgraphs are connected. -/
lemma clique_conn_three_fourths {r : ℕ} (hr : 7 ≤ r) :
    3 * 2 ^ (r * (r - 1) / 2) ≤ 4 * connectingCount (⊤ : SimpleGraph (Fin r)) := by
  let m := r * (r - 1) / 2
  have hm : (⊤ : SimpleGraph (Fin r)).edgeSet.ncard = m := top_edge_card r
  let Disconn := {F : SimpleGraph (Fin r) | F ≤ ⊤ ∧ ¬ F.Connected}
  let Conn := {F : SimpleGraph (Fin r) | F ≤ ⊤ ∧ F.Connected}
  have hpart : connectingCount (⊤ : SimpleGraph (Fin r)) + Disconn.ncard = 2 ^ m := by
    have htot := all_count (⊤ : SimpleGraph (Fin r))
    rw [hm] at htot
    have hsub : Conn ⊆ {F | F ≤ ⊤} := fun _ h => h.1
    have hdiff : Disconn = {F | F ≤ ⊤} \ Conn := by ext F; simp [Disconn, Conn]
    change Conn.ncard + Disconn.ncard = 2 ^ m
    rw [hdiff, add_comm, Set.ncard_sdiff_add_ncard_of_subset hsub, htot]
  suffices hdis : 4 * Disconn.ncard ≤ 2 ^ m by
    change 3 * 2 ^ m ≤ 4 * connectingCount (⊤ : SimpleGraph (Fin r))
    omega
  let r0 : Fin r := ⟨0, by omega⟩
  let Bad (A : Finset (Fin r)) :=
    {F : SimpleGraph (Fin r) | ∀ x ∈ A, ∀ y ∉ A, ¬ F.Adj x y}
  let Cuts := (univ : Finset (Fin r)).powerset.filter (fun A => r0 ∈ A ∧ A ≠ univ)
  have hcov : Disconn ⊆ ⋃ A ∈ Cuts, Bad A := by
    intro F ⟨_, hnc⟩
    let A := univ.filter (fun x : Fin r => F.Reachable r0 x)
    have hmem0 : r0 ∈ A := mem_filter.mpr ⟨mem_univ _, Reachable.refl _⟩
    have hneU : A ≠ univ := by
      intro he; apply hnc
      rw [connected_iff_exists_forall_reachable]
      exact ⟨r0, fun x => (mem_filter.mp (he ▸ mem_univ x)).2⟩
    refine Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨mem_filter.mpr
      ⟨mem_powerset.mpr (subset_univ A), hmem0, hneU⟩, ?_⟩⟩
    intro x hx y hy hadj
    exact hy (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans hadj.reachable⟩)
  have hBad_card (A : Finset (Fin r)) :
      (Bad A).ncard = 2 ^ (m - A.card * (r - A.card)) := by
    let cutE : Set (Sym2 (Fin r)) := {e | ∃ x ∈ A, ∃ y ∉ A, e = s(x, y)}
    let restE : Set (Sym2 (Fin r)) := (⊤ : SimpleGraph (Fin r)).edgeSet \ cutE
    have hcut_sub : cutE ⊆ (⊤ : SimpleGraph (Fin r)).edgeSet := by
      rintro e ⟨x, hx, y, hy, rfl⟩
      exact (mem_edgeSet _).mpr (fun he => hy (he ▸ hx))
    have hcut_card : cutE.ncard = A.card * (r - A.card) := by
      have hcard_c : (univ \ A).card = r - A.card := by
        rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
      rw [← hcard_c, ← Fintype.card_coe (s:=A), ← Fintype.card_coe (s:=univ \ A),
        ← Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
      symm
      refine Set.ncard_congr (fun p _ => s(p.1.val, p.2.val)) ?_ ?_ ?_
      · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ _
        exact ⟨x, hx, y, (mem_sdiff.mp hy).2, rfl⟩
      · rintro ⟨⟨x1, hx1⟩, ⟨y1, hy1⟩⟩ ⟨⟨x2, hx2⟩, ⟨y2, hy2⟩⟩ _ _ he
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact ((mem_sdiff.mp hy2).2 hx1).elim
      · rintro e ⟨x, hx, y, hy, rfl⟩
        exact ⟨(⟨x, hx⟩, ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩), Set.mem_univ _, rfl⟩
    have hrest_card : restE.ncard = m - A.card * (r - A.card) := by
      have h := Set.ncard_sdiff_add_ncard_of_subset hcut_sub (Set.toFinite _)
      change restE.ncard + cutE.ncard = (⊤ : SimpleGraph (Fin r)).edgeSet.ncard at h
      rw [hm, hcut_card] at h; omega
    have hbij : (Bad A).ncard = restE.powerset.ncard := by
      refine Set.ncard_congr (fun F _ => F.edgeSet) ?_ ?_ ?_
      · intro F hF e he
        refine ⟨?_, ?_⟩
        · induction e using Sym2.inductionOn with
          | _ x y => exact (mem_edgeSet _).mpr ((mem_edgeSet F).mp he).ne
        · rintro ⟨x, hx, y, hy, rfl⟩
          exact hF x hx y hy ((mem_edgeSet F).mp he)
      · exact fun _ _ _ _ h => edgeSet_injective h
      · intro S hS
        have hs : S ⊆ restE := hS
        have heq : (fromEdgeSet S).edgeSet = S := by
          rw [edgeSet_fromEdgeSet]
          exact Set.ext fun e => ⟨fun h => h.1, fun h => ⟨h, (⊤ : SimpleGraph (Fin r)).not_isDiag_of_mem_edgeSet (hs h).1⟩⟩
        refine ⟨fromEdgeSet S, ?_, heq⟩
        intro x hx y hy hadj
        have hmem : s(x, y) ∈ S := heq ▸ (mem_edgeSet _).mpr hadj
        exact (hs hmem).2 ⟨x, hx, y, hy, rfl⟩
    rw [hbij, Set.ncard_powerset, hrest_card]
  have hsum_bound : Disconn.ncard ≤ ∑ A ∈ Cuts, 2 ^ (m - A.card * (r - A.card)) := by
    calc
      Disconn.ncard ≤ (⋃ A ∈ Cuts, Bad A).ncard := Set.ncard_le_ncard hcov (Set.toFinite _)
      _ ≤ ∑ A ∈ Cuts, (Bad A).ncard := by
        induction Cuts using Finset.induction_on with
        | empty => simp
        | @insert A S hA ih =>
          rw [Finset.set_biUnion_insert, sum_insert hA]
          exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
      _ = ∑ A ∈ Cuts, 2 ^ (m - A.card * (r - A.card)) :=
        sum_congr rfl (fun A _ => hBad_card A)
  have hsum_union (S1 S2 : Finset (Finset (Fin r))) (g : Finset (Fin r) → ℕ) :
      ∑ A ∈ S1 ∪ S2, g A ≤ (∑ A ∈ S1, g A) + ∑ A ∈ S2, g A := by
    have h := Finset.sum_union_inter (s₁:=S1) (s₂:=S2) (f:=g)
    omega
  have hCuts_le : 2 ^ r * (∑ A ∈ Cuts, 2 ^ (m - A.card * (r - A.card))) ≤ (2 * r + 10) * 2 ^ m := by
    let C1 := Cuts.filter (fun A => A.card = 1)
    let Cr1 := Cuts.filter (fun A => A.card = r - 1)
    let Cmid := Cuts.filter (fun A => 2 ≤ A.card ∧ A.card ≤ r - 2)
    have hC1_card : C1.card ≤ 1 := by
      have hs : C1 ⊆ {({r0} : Finset (Fin r))} := by
        intro A hA
        have h0 := (mem_filter.mp (mem_filter.mp hA).1).2.1
        have hc := (mem_filter.mp hA).2
        rw [mem_singleton]
        exact (Finset.card_eq_one.mp hc).elim fun x hx => by
          rw [hx] at h0 ⊢; simp at h0; rw [h0]
      exact (card_le_card hs).trans (by simp)
    have hCr1_card : Cr1.card ≤ r := by
      have hs : Cr1 ⊆ (univ.erase r0).image (fun x => univ.erase x) := by
        intro A hA
        have h0 := (mem_filter.mp (mem_filter.mp hA).1).2.1
        have hc := (mem_filter.mp hA).2
        have hcompl : (univ \ A).card = 1 := by
          rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hc]; omega
        obtain ⟨x, hx⟩ := card_eq_one.mp hcompl
        have hnx : x ≠ r0 := by
          intro he; subst he
          have : r0 ∈ univ \ A := hx ▸ mem_singleton_self r0
          exact (mem_sdiff.mp this).2 h0
        refine mem_image.mpr ⟨x, mem_erase.mpr ⟨hnx, mem_univ _⟩, ?_⟩
        ext y; simp only [mem_erase, mem_univ, and_true]
        constructor
        · intro hne; by_contra hny
          have : y ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ _, hny⟩
          rw [hx, mem_singleton] at this; exact hne this
        · intro hy he; subst he
          have : y ∈ univ \ A := hx ▸ mem_singleton_self y
          exact (mem_sdiff.mp this).2 hy
      exact (card_le_card hs).trans (card_image_le.trans (by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega))
    have hCmid_card : Cmid.card ≤ 2 ^ (r - 1) := by
      have hs2 : Cmid ⊆ (univ.erase r0).powerset.image (fun B => insert r0 B) := by
        intro A hA
        have h0 := (mem_filter.mp (mem_filter.mp hA).1).2.1
        exact mem_image.mpr ⟨A.erase r0, mem_powerset.mpr (erase_subset_erase r0 (subset_univ A)),
          insert_erase h0⟩
      calc
        Cmid.card ≤ ((univ.erase r0).powerset.image (fun B => insert r0 B)).card := card_le_card hs2
        _ ≤ (univ.erase r0).powerset.card := card_image_le
        _ = 2 ^ (r - 1) := by
          rw [card_powerset, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    let g := fun A : Finset (Fin r) => 2 ^ (m - A.card * (r - A.card))
    have hsplit : ∑ A ∈ Cuts, g A ≤ (∑ A ∈ C1, g A) + (∑ A ∈ Cr1, g A) + ∑ A ∈ Cmid, g A := by
      have hsub : Cuts ⊆ (C1 ∪ Cr1) ∪ Cmid := by
        intro A hA
        have ha_pos : 1 ≤ A.card := card_pos.mpr ⟨r0, (mem_filter.mp hA).2.1⟩
        have ha_lt : A.card < r := by
          have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ A, (mem_filter.mp hA).2.2⟩)
          simpa using this
        by_cases h1 : A.card = 1
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hA, h1⟩))
        · by_cases h2 : A.card = r - 1
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hA, h2⟩))
          · exact mem_union_right _ (mem_filter.mpr ⟨hA, by omega, by omega⟩)
      calc
        ∑ A ∈ Cuts, g A ≤ ∑ A ∈ (C1 ∪ Cr1) ∪ Cmid, g A := sum_le_sum_of_subset hsub
        _ ≤ (∑ A ∈ C1 ∪ Cr1, g A) + ∑ A ∈ Cmid, g A := hsum_union _ _ g
        _ ≤ _ := Nat.add_le_add_right (hsum_union _ _ g) _
    have hmr1 : r - 1 ≤ m := by
      dsimp only [m]
      have h2m : 2 * (r - 1) ≤ r * (r - 1) := by nlinarith
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by linarith)
    have hmr2 : 2 * (r - 2) ≤ m := by
      dsimp only [m]
      have h2m : 2 * (2 * (r - 2)) ≤ r * (r - 1) := by
        zify [show 2 ≤ r by omega, show 1 ≤ r by omega]; nlinarith
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by linarith)
    have h1 : 2 ^ r * ∑ A ∈ C1, g A ≤ 2 * 2 ^ m := by
      have he : ∀ A ∈ C1, 2 ^ r * g A = 2 * 2 ^ m := by
        intro A hA; dsimp only [g]
        rw [(mem_filter.mp hA).2, one_mul, ← pow_add, show 2 * 2 ^ m = 2 ^ (m + 1) by rw [pow_succ']]
        congr 1; omega
      rw [mul_sum, sum_congr rfl he, sum_const, smul_eq_mul]
      calc C1.card * (2 * 2 ^ m) ≤ 1 * (2 * 2 ^ m) := Nat.mul_le_mul_right _ hC1_card
        _ = 2 * 2 ^ m := one_mul _
    have h2 : 2 ^ r * ∑ A ∈ Cr1, g A ≤ 2 * r * 2 ^ m := by
      have he : ∀ A ∈ Cr1, 2 ^ r * g A = 2 * 2 ^ m := by
        intro A hA; dsimp only [g]
        have hc : A.card = r - 1 := (mem_filter.mp hA).2
        rw [hc, show r - (r - 1) = 1 by omega, mul_one, ← pow_add,
          show 2 * 2 ^ m = 2 ^ (m + 1) by rw [pow_succ']]
        congr 1; omega
      rw [mul_sum, sum_congr rfl he, sum_const, smul_eq_mul]
      calc Cr1.card * (2 * 2 ^ m) ≤ r * (2 * 2 ^ m) := Nat.mul_le_mul_right _ hCr1_card
        _ = 2 * r * 2 ^ m := by ring
    have h3 : 2 ^ r * ∑ A ∈ Cmid, g A ≤ 8 * 2 ^ m := by
      have hterm : ∀ A ∈ Cmid, g A ≤ 2 ^ (m - 2 * (r - 2)) := by
        intro A hA; dsimp only [g]
        obtain ⟨hlo, hhi⟩ := (mem_filter.mp hA).2
        have hprod : 2 * (r - 2) ≤ A.card * (r - A.card) := by
          have : (0 : ℤ) ≤ ((A.card : ℤ) - 2) * ((r : ℤ) - 2 - (A.card : ℤ)) :=
            mul_nonneg (by omega) (by omega)
          have hz : (2 : ℤ) * ((r : ℤ) - 2) ≤ (A.card : ℤ) * ((r : ℤ) - (A.card : ℤ)) := by linarith
          zify [show 2 ≤ r by omega, show A.card ≤ r by omega]
          exact hz
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hprod m)
      have hsum_mid : ∑ A ∈ Cmid, g A ≤ 2 ^ (r - 1) * 2 ^ (m - 2 * (r - 2)) := by
        calc
          ∑ A ∈ Cmid, g A ≤ ∑ _A ∈ Cmid, 2 ^ (m - 2 * (r - 2)) := sum_le_sum hterm
          _ = Cmid.card * 2 ^ (m - 2 * (r - 2)) := by rw [sum_const, smul_eq_mul]
          _ ≤ 2 ^ (r - 1) * 2 ^ (m - 2 * (r - 2)) := Nat.mul_le_mul_right _ hCmid_card
      calc
        2 ^ r * ∑ A ∈ Cmid, g A
          ≤ 2 ^ r * (2 ^ (r - 1) * 2 ^ (m - 2 * (r - 2))) := Nat.mul_le_mul_left _ hsum_mid
        _ = 2 ^ (r + (r - 1) + (m - 2 * (r - 2))) := by rw [← pow_add, ← pow_add, add_assoc]
        _ = 2 ^ (m + 3) := by congr 1; omega
        _ = 8 * 2 ^ m := by rw [pow_add]; ring
    calc
      2 ^ r * ∑ A ∈ Cuts, g A
        ≤ 2 ^ r * ((∑ A ∈ C1, g A) + (∑ A ∈ Cr1, g A) + ∑ A ∈ Cmid, g A) := Nat.mul_le_mul_left _ hsplit
      _ = 2 ^ r * (∑ A ∈ C1, g A) + 2 ^ r * (∑ A ∈ Cr1, g A) + 2 ^ r * ∑ A ∈ Cmid, g A := by ring
      _ ≤ 2 * 2 ^ m + 2 * r * 2 ^ m + 8 * 2 ^ m := Nat.add_le_add (Nat.add_le_add h1 h2) h3
      _ = (2 * r + 10) * 2 ^ m := by ring
  have hpoly : 4 * (2 * r + 10) ≤ 2 ^ r := by
    clear m hm Disconn Conn hpart r0 Bad Cuts hcov hBad_card hsum_bound hsum_union hCuts_le
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases h7 : r < 7
      · have : r + 1 = 7 := by omega
        rw [this]; decide
      · have ih' := ih (by omega); rw [pow_succ']; omega
  have hfin : 2 ^ r * (4 * Disconn.ncard) ≤ 2 ^ r * 2 ^ m := by
    calc
      2 ^ r * (4 * Disconn.ncard)
        = 4 * (2 ^ r * Disconn.ncard) := by ring
      _ ≤ 4 * (2 ^ r * ∑ A ∈ Cuts, 2 ^ (m - A.card * (r - A.card))) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hsum_bound)
      _ ≤ 4 * ((2 * r + 10) * 2 ^ m) := Nat.mul_le_mul_left 4 hCuts_le
      _ = (4 * (2 * r + 10)) * 2 ^ m := by ring
      _ ≤ 2 ^ r * 2 ^ m := Nat.mul_le_mul_right _ hpoly
  exact Nat.le_of_mul_le_mul_left hfin (Nat.two_pow_pos r)

/-- Reliability lower bound for `K_r ∨ I_k` when `r ≥ 7` and `k < r`. -/
lemma split_conn_gt_half {r k : ℕ} (hr : 7 ≤ r) (hk : k < r) :
    ¬ IsHalfConnected (joinInd (⊤ : SimpleGraph (Fin r)) k) := by
  let H : SimpleGraph (Fin r) := ⊤
  let m := H.edgeSet.ncard
  let G := joinInd H k
  have hG_edges : G.edgeSet.ncard = m + k * r := joinInd_edge_card H k
  let GoodH := {F : SimpleGraph (Fin r) | F ≤ H ∧ F.Connected}
  let GoodT := {g : Fin k → Finset (Fin r) | ∀ i, (g i).Nonempty}
  let mkG (F : SimpleGraph (Fin r)) (g : Fin k → Finset (Fin r)) : SimpleGraph (Fin (r + k)) :=
    Stars.attach F g
  have hgood_inj : Function.Injective (fun p : SimpleGraph (Fin r) × (Fin k → Finset (Fin r)) => mkG p.1 p.2) := by
    rintro ⟨F1, g1⟩ ⟨F2, g2⟩ he
    have hF : F1 = F2 := by
      ext x y
      have := congrArg (fun M : SimpleGraph (Fin (r + k)) => M.Adj (old r k x) (old r k y)) he
      have hadj (F : SimpleGraph (Fin r)) (g : Fin k → Finset (Fin r)) :
          (mkG F g).Adj (old r k x) (old r k y) ↔ F.Adj x y := by
        constructor
        · rintro (h | h)
          · exact SimpleGraph.map_adj_apply.mp h
          obtain ⟨z, _, h1 | h1⟩ := Bundle.at_link h <;> exact (apart _ _ h1.2).elim
        exact fun h => Or.inl (SimpleGraph.map_adj_apply.mpr h)
      simpa only [hadj] using this.to_iff
    have hg : g1 = g2 := by
      funext i; ext x
      have := congrArg (fun M : SimpleGraph (Fin (r + k)) => M.Adj (tip r k i) (old r k x)) he
      simp only [mkG, attach_adj_tip, (old r k).injective.eq_iff, exists_eq_right] at this
      exact this.to_iff
    exact Prod.ext hF hg
  have hgood_le : GoodH.ncard * GoodT.ncard ≤ connectingCount G := by
    rw [← Set.ncard_prod]
    unfold connectingCount
    refine Set.ncard_le_ncard_of_injOn (fun p => mkG p.1 p.2) ?_ (fun _ _ _ _ h => hgood_inj h)
      (Set.toFinite _)
    rintro ⟨F, g⟩ ⟨⟨hFH, hFconn⟩, hg⟩
    refine ⟨?_, ?_⟩
    · intro u v huv
      obtain ⟨x | i, rfl⟩ := (finSumFinEquiv (m:=r) (n:=k)).surjective u <;>
      obtain ⟨y | j, rfl⟩ := (finSumFinEquiv (m:=r) (n:=k)).surjective v
      · have hxy : F.Adj x y := by
          rcases huv with h | h
          · exact SimpleGraph.map_adj_apply.mp h
          obtain ⟨z, _, h1 | h1⟩ := Bundle.at_link h <;> exact (apart _ _ h1.2).elim
        exact (joinInd_adj_old_old H x y).mpr (hFH hxy)
      · exact (joinInd_adj_tip_old H j x).symm
      · exact joinInd_adj_tip_old H i y
      · change (Stars.attach F g).Adj (tip r k i) (tip r k j) at huv
        rw [attach_adj_tip] at huv; obtain ⟨x, _, he⟩ := huv; exact (apart x j he).elim
    · rw [connected_iff_exists_forall_reachable]
      refine ⟨old r k ⟨0, by omega⟩, fun u => ?_⟩
      obtain ⟨x | i, rfl⟩ := (finSumFinEquiv (m:=r) (n:=k)).surjective u
      · exact (Join.reach_map (old r k) (hFconn ⟨0, by omega⟩ x)).mono le_sup_left
      · obtain ⟨y, hy⟩ := hg i
        have h1 : (mkG F g).Reachable (old r k ⟨0, by omega⟩) (old r k y) :=
          (Join.reach_map (old r k) (hFconn ⟨0, by omega⟩ y)).mono le_sup_left
        have h2 : (mkG F g).Adj (tip r k i) (old r k y) :=
          (attach_adj_tip F g i (old r k y)).mpr ⟨y, hy, rfl⟩
        exact h1.trans h2.symm.reachable
  have hGoodT_card : GoodT.ncard = (2 ^ r - 1) ^ k := by
    have he : GoodT.ncard = Fintype.card (Fin k → {S : Finset (Fin r) // S.Nonempty}) := by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
      refine Set.ncard_congr (fun g hg i => ⟨g i, hg i⟩) ?_ ?_ ?_
      · exact fun _ _ => Set.mem_univ _
      · intro g1 g2 _ _ h; funext i; exact congrArg Subtype.val (congrFun h i)
      · intro h _; exact ⟨fun i => (h i).val, fun i => (h i).property, rfl⟩
    rw [he, Fintype.card_fun, Fintype.card_fin]
    congr 1
    have h1 := Fintype.card_subtype_compl (fun S : Finset (Fin r) => S = ∅)
    have h2 : Fintype.card {S : Finset (Fin r) // S = ∅} = 1 := Fintype.card_unique
    have h3 : Fintype.card (Finset (Fin r)) = 2 ^ r := by simp
    have hne_eq : Fintype.card {S : Finset (Fin r) // S.Nonempty} =
        Fintype.card {S : Finset (Fin r) // S ≠ ∅} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => nonempty_iff_ne_empty)
    rw [hne_eq]; change Fintype.card {S : Finset (Fin r) // ¬ S = ∅} = _
    rw [h1, h2, h3]
  have hT_bound : 3 * 2 ^ (k * r) ≤ 4 * (2 ^ r - 1) ^ k := by
    have hstep : ∀ t : ℕ, (2 ^ r) ^ t ≤ (2 ^ r - 1) ^ t + t * (2 ^ r) ^ (t - 1) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        cases t with
        | zero =>
          have hp := Nat.two_pow_pos r; simp; omega
        | succ t =>
          have hp := Nat.two_pow_pos r
          have hsub_add : (2 ^ r - 1) + 1 = 2 ^ r := Nat.sub_add_cancel hp
          have hmul : (2 ^ r - 1) * ((t + 1) * (2 ^ r) ^ t) ≤ (t + 1) * (2 ^ r) ^ (t + 1) := by
            calc (2 ^ r - 1) * ((t + 1) * (2 ^ r) ^ t)
                ≤ 2 ^ r * ((t + 1) * (2 ^ r) ^ t) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
              _ = (t + 1) * (2 ^ r) ^ (t + 1) := by rw [pow_succ']; ring
          have ih' : (2 ^ r) ^ (t + 1) ≤ (2 ^ r - 1) ^ (t + 1) + (t + 1) * (2 ^ r) ^ t := by
            simpa only [Nat.add_sub_cancel] using ih
          calc
            (2 ^ r) ^ (t + 2)
              = 2 ^ r * (2 ^ r) ^ (t + 1) := by rw [pow_succ']
            _ = (2 ^ r - 1) * (2 ^ r) ^ (t + 1) + (2 ^ r) ^ (t + 1) := by
                conv_lhs => rw [← hsub_add, add_mul, one_mul, hsub_add]
            _ ≤ (2 ^ r - 1) * ((2 ^ r - 1) ^ (t + 1) + (t + 1) * (2 ^ r) ^ t) +
                (2 ^ r) ^ (t + 1) := Nat.add_le_add_right (Nat.mul_le_mul_left _ ih') _
            _ = (2 ^ r - 1) ^ (t + 2) + (2 ^ r - 1) * ((t + 1) * (2 ^ r) ^ t) +
                (2 ^ r) ^ (t + 1) := by rw [mul_add, ← pow_succ']
            _ ≤ (2 ^ r - 1) ^ (t + 2) + (t + 1) * (2 ^ r) ^ (t + 1) +
                (2 ^ r) ^ (t + 1) := Nat.add_le_add_right (Nat.add_le_add_left hmul _) _
            _ = (2 ^ r - 1) ^ (t + 2) + (t + 2) * (2 ^ r) ^ (t + 1) := by ring
    have h4r : 4 * r ≤ 2 ^ r := by
      clear hk hG_edges G H m GoodH GoodT mkG hgood_inj hgood_le hGoodT_card hstep
      induction r with
      | zero => omega
      | succ r ih =>
        by_cases h7 : r < 7
        · have : r + 1 = 7 := by omega
          rw [this]; decide
        · have := ih (by omega); rw [pow_succ']; omega
    cases k with
    | zero => simp
    | succ k =>
      have hber : 2 ^ ((k + 1) * r) ≤ (2 ^ r - 1) ^ (k + 1) + (k + 1) * 2 ^ (k * r) := by
        have hs := hstep (k + 1)
        simpa only [Nat.add_sub_cancel, ← pow_mul, mul_comm r (k + 1), mul_comm r k] using hs
      have hk_mul : 4 * ((k + 1) * 2 ^ (k * r)) ≤ 2 ^ ((k + 1) * r) := by
        calc
          4 * ((k + 1) * 2 ^ (k * r)) = (4 * (k + 1)) * 2 ^ (k * r) := by ring
          _ ≤ 2 ^ r * 2 ^ (k * r) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ ((k + 1) * r) := by rw [← pow_add, show r + k * r = (k + 1) * r by ring]
      omega
  have hH_bound : 3 * 2 ^ m ≤ 4 * GoodH.ncard := by
    have hm_eq : m = r * (r - 1) / 2 := top_edge_card r
    rw [hm_eq]; exact clique_conn_three_fourths hr
  intro hc
  have h16 : 9 * 2 ^ (m + k * r) ≤ 16 * connectingCount G := by
    calc
      9 * 2 ^ (m + k * r) = (3 * 2 ^ m) * (3 * 2 ^ (k * r)) := by rw [pow_add]; ring
      _ ≤ (4 * GoodH.ncard) * (4 * (2 ^ r - 1) ^ k) := Nat.mul_le_mul hH_bound hT_bound
      _ = 16 * (GoodH.ncard * GoodT.ncard) := by rw [hGoodT_card]; ring
      _ ≤ 16 * connectingCount G := Nat.mul_le_mul_left 16 hgood_le
  have heq : 16 * connectingCount G = 8 * 2 ^ (m + k * r) := by
    have h2 : 2 * connectingCount G = 2 ^ (m + k * r) := by
      unfold IsHalfConnected at hc; rwa [hG_edges] at hc
    omega
  have hpos := Nat.two_pow_pos (m + k * r)
  omega

/-- Exact count for `K_4 ∨ I_k` for all `k : ℕ`. -/
lemma k4_count (k : ℕ) :
    (connectingCount (joinInd (⊤ : SimpleGraph (Fin 4)) k) : ℤ) =
    -6 * 4 ^ k + 24 * 5 ^ k - 12 * 6 ^ k - 32 * 8 ^ k + 64 * 15 ^ k := by
  let o : Fin 4 := 0
  have hf := Stars.formula o (⊤ : SimpleGraph (Fin 4)) (fun _ : Fin k => (univ : Finset (Fin 4)))
  rw [show joinInd (⊤ : SimpleGraph (Fin 4)) k =
    Stars.attach (⊤ : SimpleGraph (Fin 4)) (fun _ : Fin k => univ) from rfl, hf]
  let shapes : Finset (Multiset ℕ) := (univ : Finset (Partition 4)).image (shape (r:=4))
  rw [← Finset.sum_fiberwise_of_maps_to (g:=shape (r:=4)) (t:=shapes)
    (fun p _ => mem_image_of_mem (shape (r:=4)) (mem_univ p))]
  let s1 : Multiset ℕ := {4}
  let s2 : Multiset ℕ := {3, 1}
  let s3 : Multiset ℕ := {2, 2}
  let s4 : Multiset ℕ := {2, 1, 1}
  let s5 : Multiset ℕ := {1, 1, 1, 1}
  have hshapes_sub : shapes ⊆ {s1, s2, s3, s4, s5} := by
    intro lam hlam
    obtain ⟨p, _, rfl⟩ := mem_image.mp hlam
    have hsum := shape_sum p
    have hpos := shape_pos p
    have hcard_le : (shape p).card ≤ 4 := by
      have := Multiset.card_nsmul_le_sum (s:=shape p) (a:=1) (fun x hx => hpos x hx)
      simpa using this.trans (le_of_eq hsum)
    obtain ⟨L, hL⟩ := Quotient.exists_rep (shape p)
    have hLeq : (L : Multiset ℕ) = shape p := hL
    rw [← hLeq] at hsum hpos hcard_le ⊢
    have hLs : L.sum = 4 := by simpa using hsum
    have hLp : ∀ x ∈ L, 0 < x := fun x hx => hpos x (Multiset.mem_coe.mpr hx)
    have hLl : L.length ≤ 4 := by simpa using hcard_le
    match L with
    | [] => simp at hLs
    | [a] =>
      have : a = 4 := by simpa using hLs
      subst this; simp [s1]
    | [a, b] =>
      simp only [List.sum_cons, List.sum_nil, add_zero] at hLs
      have ha := hLp a (by simp); have hb := hLp b (by simp)
      rcases (show (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 2) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [mem_insert, mem_singleton]; right; left; rfl
      · simp only [mem_insert, mem_singleton]; right; left
        exact Multiset.coe_eq_coe.mpr (List.Perm.swap 3 1 [])
      · simp only [mem_insert, mem_singleton]; right; right; left; rfl
    | [a, b, c] =>
      simp only [List.sum_cons, List.sum_nil, add_zero] at hLs
      have ha := hLp a (by simp); have hb := hLp b (by simp); have hc := hLp c (by simp)
      rcases (show (a = 2 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 2) by omega) with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simp only [mem_insert, mem_singleton]; right; right; right; left; rfl
      · simp only [mem_insert, mem_singleton]; right; right; right; left
        exact Multiset.coe_eq_coe.mpr (List.Perm.swap 2 1 [1])
      · simp only [mem_insert, mem_singleton]; right; right; right; left
        exact Multiset.coe_eq_coe.mpr ((List.Perm.cons 1 (List.Perm.swap 2 1 [])).trans (List.Perm.swap 2 1 [1]))
    | [a, b, c, d] =>
      simp only [List.sum_cons, List.sum_nil, add_zero] at hLs
      have ha := hLp a (by simp); have hb := hLp b (by simp)
      have hc := hLp c (by simp); have hd := hLp d (by simp)
      have : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
      rcases this with ⟨rfl, rfl, rfl, rfl⟩
      simp only [mem_insert, mem_singleton]; right; right; right; right; rfl
    | _ :: _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at hLl; omega
  have hterm_shape (lam : Multiset ℕ) :
      (∑ p ∈ univ.filter (fun p : Partition 4 => shape p = lam),
        term (⊤ : SimpleGraph (Fin 4)) (fun _ : Fin k => univ) p) =
      (shapeCount 4 lam : ℤ) * (-1 : ℤ) ^ (lam.card - 1) * (lam.card - 1).factorial *
        (2 : ℤ) ^ (lam.map (fun x => x * (x - 1) / 2)).sum *
        ((lam.map (fun x => 2 ^ x - 1)).sum : ℤ) ^ k := by
    have hconst : ∀ p ∈ univ.filter (fun p : Partition 4 => shape p = lam),
        term (⊤ : SimpleGraph (Fin 4)) (fun _ : Fin k => univ) p =
        (-1 : ℤ) ^ (lam.card - 1) * (lam.card - 1).factorial *
          (2 : ℤ) ^ (lam.map (fun x => x * (x - 1) / 2)).sum *
          ((lam.map (fun x => 2 ^ x - 1)).sum : ℤ) ^ k := by
      intro p hp
      have hs' := (mem_filter.mp hp).2
      unfold term
      rw [← shape_card, internal_top_eq, prod_const, card_univ, Fintype.card_fin,
        weight_top_eq, hs']
      simp [Nat.cast_pow]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
    change (shapeCount 4 lam : ℤ) * _ = _; ring
  have hsc (lam : Multiset ℕ) (hs : lam.sum = 4) (hp : ∀ x ∈ lam, 0 < x) :
      shapeCount 4 lam = 24 / shapeDenom lam := by
    have hm := shapeCount_mul_denom lam hs hp
    have hd : shapeDenom lam ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hm; exact Nat.factorial_ne_zero 4 hm.symm
    have h24 : (4 : ℕ).factorial = 24 := by decide
    rw [h24] at hm
    exact (Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hd) hm.symm).symm
  have h1 : shapeCount 4 s1 = 1 := by rw [hsc s1 (by decide) (by decide)]; decide
  have h2 : shapeCount 4 s2 = 4 := by rw [hsc s2 (by decide) (by decide)]; decide
  have h3 : shapeCount 4 s3 = 3 := by rw [hsc s3 (by decide) (by decide)]; decide
  have h4 : shapeCount 4 s4 = 6 := by rw [hsc s4 (by decide) (by decide)]; decide
  have h5 : shapeCount 4 s5 = 1 := by rw [hsc s5 (by decide) (by decide)]; decide
  have hext : (∑ lam ∈ shapes, ∑ p ∈ univ.filter (fun p : Partition 4 => shape p = lam),
        term (⊤ : SimpleGraph (Fin 4)) (fun _ : Fin k => univ) p) =
      ∑ lam ∈ ({s1, s2, s3, s4, s5} : Finset (Multiset ℕ)),
        ∑ p ∈ univ.filter (fun p : Partition 4 => shape p = lam),
          term (⊤ : SimpleGraph (Fin 4)) (fun _ : Fin k => univ) p := by
    apply sum_subset hshapes_sub
    intro lam _ hnot
    have hempty : univ.filter (fun p : Partition 4 => shape p = lam) = ∅ := by
      ext p; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro hp; exact hnot (mem_image.mpr ⟨p, mem_univ p, hp⟩)
    rw [hempty, sum_empty]
  rw [hext]
  have hne1 : s1 ∉ ({s2, s3, s4, s5} : Finset (Multiset ℕ)) := by decide
  have hne2 : s2 ∉ ({s3, s4, s5} : Finset (Multiset ℕ)) := by decide
  have hne3 : s3 ∉ ({s4, s5} : Finset (Multiset ℕ)) := by decide
  have hne4 : s4 ∉ ({s5} : Finset (Multiset ℕ)) := by decide
  rw [sum_insert hne1, sum_insert hne2, sum_insert hne3, sum_insert hne4, sum_singleton]
  rw [hterm_shape s1, hterm_shape s2, hterm_shape s3, hterm_shape s4, hterm_shape s5]
  rw [h1, h2, h3, h4, h5]
  norm_num [s1, s2, s3, s4, s5, Nat.factorial]
  ring

/-- No complete split graph `K_{2^s} ∨ I_k` is half-connected for any `s ≥ 2` and any `k : ℕ`. -/
theorem split_pow2_not_half {s k : ℕ} (hs : 2 ≤ s) :
    ¬ IsHalfConnected (joinInd (⊤ : SimpleGraph (Fin (2 ^ s))) k) := by
  by_cases hk : 2 ^ s ≤ k
  · intro hc
    have hr4 : 4 ≤ 2 ^ s := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hs)
    have hm : 2 ^ s + 1 ≤ (joinInd (⊤ : SimpleGraph (Fin (2 ^ s))) k).edgeSet.ncard := by
      rw [joinInd_edge_card, top_edge_card]
      have h1 : 2 ^ s ≤ k * 2 ^ s := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : 1 ≤ 2 ^ s * (2 ^ s - 1) / 2 := by
        have : 2 ≤ 2 ^ s * (2 ^ s - 1) := by
          calc 2 ≤ 4 * 3 := by decide
            _ ≤ 2 ^ s * (2 ^ s - 1) := Nat.mul_le_mul hr4 (by omega)
        omega
      omega
    have hd : 2 ^ (2 ^ s) ∣ connectingCount (joinInd (⊤ : SimpleGraph (Fin (2 ^ s))) k) := by
      have h2 : 2 ^ (2 ^ s + 1) ∣ 2 * connectingCount (joinInd (⊤ : SimpleGraph (Fin (2 ^ s))) k) := by
        rw [hc]; exact Nat.pow_dvd_pow 2 hm
      rwa [pow_succ' 2 (2 ^ s), Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at h2
    exact (split_pow2_v2 hs hk).2 hd
  · by_cases hs3 : 3 ≤ s
    · have hr8 : 7 ≤ 2 ^ s := le_trans (by decide : 7 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hs3)
      exact split_conn_gt_half hr8 (by omega)
    · have hs2 : s = 2 := by omega
      subst hs2
      change ¬ IsHalfConnected (joinInd (⊤ : SimpleGraph (Fin 4)) k)
      intro hc
      have hzc : (2 : ℤ) * (connectingCount (joinInd (⊤ : SimpleGraph (Fin 4)) k) : ℤ) =
          (2 : ℤ) ^ (6 + 4 * k) := by
        have he : (joinInd (⊤ : SimpleGraph (Fin 4)) k).edgeSet.ncard = 6 + 4 * k := by
          rw [joinInd_edge_card, top_edge_card]; omega
        unfold IsHalfConnected at hc; rw [he] at hc; exact_mod_cast hc
      rw [k4_count k] at hzc
      have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk4 with rfl | rfl | rfl | rfl <;> norm_num at hzc

#print axioms cost_add_bitSum
#print axioms ordCount_mul_prod
#print axioms shapeCount_mul_denom
#print axioms unique_pow2_shape
#print axioms split_pow2_v2
#print axioms clique_conn_three_fourths
#print axioms split_conn_gt_half
#print axioms k4_count
#print axioms split_pow2_not_half
end OMA.S_half_connected_spanning_subgraphs.SplitClique
