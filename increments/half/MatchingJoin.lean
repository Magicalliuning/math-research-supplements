import SplitMod24

/-! Exact Potts/Möbius formula for arbitrary graphs joined to `t` disjoint edges
`G ∨ (t · K_2)` (`joinMatching G t`), exact 2-adic valuation for `K_r ∨ (t · K_2)`,
and non-half-connectedness of `K_r ∨ (t · K_2)` for all `r ≥ 4` with
`r % 12 ∈ {2, 4, 5, 6, 8, 9}` and all `t : ℕ`.

Main results:
* `joinMatching_edge_card`: `|E(G ∨ t K_2)| = |E(G)| + t * (2 * n + 1)`.
* `joinMatching_formula`: for every graph `G` on `Fin n` (`n ≥ 1`) and `t : ℕ`,
  `C(G ∨ t K_2) = ∑ p : Partition n, (-1)^(blocks p - 1) * (blocks p - 1)! * 2^(internal G p) * (weightK2 p)^t`.
* `matching_mod12_v2`: for `r ≥ 3`, `t ≥ r`, and `r % 12 ∈ {2, 4, 5, 6, 8, 9}`,
  `v_2(C(K_r ∨ t K_2)) = t + cost r - (if Even r then 1 else 0)` exactly.
* `matching_conn_gt_half`: for `r ≥ 7` and `t < r`, `¬ IsHalfConnected (K_r ∨ t K_2)`.
* `matching_mod12_not_half`: for all `r ≥ 4` with `r % 12 ∈ {2, 4, 5, 6, 8, 9}` and all `t : ℕ`,
  `¬ IsHalfConnected (K_r ∨ t K_2)`. -/
namespace OMA.S_half_connected_spanning_subgraphs.MatchingJoin
open SimpleGraph Finset Colors Stars Joins Bundle SplitClique SplitMod24
open scoped Classical

/-! ### Part 1: Construction and Potts/Möbius formula for `G ∨ (t · K_2)` -/

def matchL (n t : ℕ) (i : Fin t) : Fin (n + 2 * t) :=
  tip n (2 * t) ⟨2 * i.val, by omega⟩

def matchR (n t : ℕ) (i : Fin t) : Fin (n + 2 * t) :=
  tip n (2 * t) ⟨2 * i.val + 1, by omega⟩

def joinMatching {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) : SimpleGraph (Fin (n + 2 * t)) :=
  Stars.attach G (fun _ : Fin (2 * t) => univ) ⊔ links (matchL n t) (matchR n t) univ

lemma matchL_ne_old {n t : ℕ} (i : Fin t) (x : Fin n) : matchL n t i ≠ old n (2 * t) x :=
  (apart x _).symm

lemma matchR_ne_old {n t : ℕ} (i : Fin t) (x : Fin n) : matchR n t i ≠ old n (2 * t) x :=
  (apart x _).symm

lemma matchFresh {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) :
    Fresh (Stars.attach G (fun _ : Fin (2 * t) => univ)) (matchL n t) (matchR n t) where
  distinct i := by
    intro h
    have hv := congrArg Fin.val ((tip n (2 * t)).injective h)
    dsimp only at hv
    omega
  separate i j hi _ := by
    have hv := congrArg Fin.val ((tip n (2 * t)).injective hi)
    dsimp only at hv
    exact Fin.ext (by omega)
  noFlip i j h := by
    have hv := congrArg Fin.val ((tip n (2 * t)).injective h)
    dsimp only at hv
    omega
  absent i h := by
    rcases h with h | h
    · obtain ⟨x, y, _, _, hy⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
      exact matchR_ne_old i y hy.symm
    · obtain ⟨z, _, h1 | h1⟩ := at_link h
      · exact matchL_ne_old i z.2 h1.1
      · exact matchR_ne_old i z.2 h1.1

lemma joinMatching_total {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) :
    2 ^ (joinMatching G t).edgeSet.ncard =
      2 ^ G.edgeSet.ncard * 2 ^ (t * (2 * n + 1)) := by
  unfold joinMatching
  rw [bundle_total (matchFresh G t), Stars.total]
  simp only [card_univ, Fintype.card_fin, prod_const]
  rw [← pow_mul, mul_comm (2 ^ t), mul_assoc, ← pow_add]
  congr 2
  ring

lemma joinMatching_edge_card {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) :
    (joinMatching G t).edgeSet.ncard = G.edgeSet.ncard + t * (2 * n + 1) := by
  have h := joinMatching_total G t
  rw [← pow_add] at h
  exact Nat.pow_right_injective (by decide : 1 < 2) h

lemma mono_joinMatching {n q : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ)
    (u : Fin (n + 2 * t) → Fin q) :
    samePart (joinMatching G t) (Setoid.ker u) =
      samePart (Stars.attach G (fun _ : Fin (2 * t) => univ)) (Setoid.ker u) ⊔
        links (matchL n t) (matchR n t)
          (univ.filter (fun i : Fin t => u (matchL n t i) = u (matchR n t i))) := by
  ext x y
  simp only [samePart, joinMatching, sup_adj, Setoid.ker_def]
  constructor
  · rintro ⟨h1 | h2, hu⟩
    · exact Or.inl ⟨h1, hu⟩
    · obtain ⟨i, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := at_link h2
      · exact Or.inr (present (mem_filter.mpr ⟨mem_univ i, hu⟩) ((matchFresh G t).distinct i))
      · exact Or.inr (present (mem_filter.mpr ⟨mem_univ i, hu.symm⟩) ((matchFresh G t).distinct i)).symm
  · rintro (⟨h1, hu⟩ | h2)
    · exact ⟨Or.inl h1, hu⟩
    · obtain ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := at_link h2
      · exact ⟨Or.inr (present (mem_univ i) ((matchFresh G t).distinct i)), (mem_filter.mp hi).2⟩
      · exact ⟨Or.inr (present (mem_univ i) ((matchFresh G t).distinct i)).symm, (mem_filter.mp hi).2.symm⟩

lemma samePart_attach_fresh {n q : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ)
    (u : Fin (n + 2 * t) → Fin q) :
    Fresh (samePart (Stars.attach G (fun _ : Fin (2 * t) => univ)) (Setoid.ker u))
      (matchL n t) (matchR n t) where
  distinct := (matchFresh G t).distinct
  separate := (matchFresh G t).separate
  noFlip := (matchFresh G t).noFlip
  absent i h := (matchFresh G t).absent i h.1

noncomputable def weight2 {n : ℕ} (p : Partition n) (s : Finset (Fin n)) : ℕ :=
  ∑ x ∈ s, 3 * (4 : ℕ) ^ ((s.filter (fun y => y < x ∧ p.r y x)).card)

lemma collapse4 {n q : ℕ} (c : Fin n → Fin q) (s : Finset (Fin n)) :
    ∑ b : Fin q, (4 : ℕ) ^ ((s.filter (fun x => c x = b)).card) = q + weight2 (Setoid.ker c) s := by
  induction s using Finset.induction_on_max with
  | empty => simp [weight2]
  | insert a s h ih =>
    have hnot : a ∉ s := fun h0 => (lt_irrefl a) (h a h0)
    have hd (b : Fin q) :
        (4 : ℕ) ^ (((insert a s).filter (fun x => c x = b)).card) =
          4 ^ ((s.filter (fun x => c x = b)).card) +
          if c a = b then 3 * 4 ^ ((s.filter (fun x => c x = b)).card) else 0 := by
      rw [filter_insert]
      split
      · rw [card_insert_of_notMem (fun h0 => hnot (mem_filter.mp h0).1), pow_succ]
        omega
      · simp
    have ha : (insert a s).filter (fun y => y < a ∧ (Setoid.ker c).r y a) =
        s.filter (fun y => c y = c a) := by
      ext y
      simp only [mem_filter, mem_insert, Setoid.ker_def]
      exact ⟨fun hu => ⟨hu.1.resolve_left hu.2.1.ne, hu.2.2⟩,
        fun hu => ⟨.inr hu.1, h _ hu.1, hu.2⟩⟩
    have he (x) (hx : x ∈ s) :
        (insert a s).filter (fun y => y < x ∧ (Setoid.ker c).r y x) =
          s.filter (fun y => y < x ∧ (Setoid.ker c).r y x) := by
      rw [filter_insert, if_neg (fun h' => (not_lt_of_ge (h x hx).le) h'.1)]
    rw [sum_congr rfl (fun b _ => hd b), sum_add_distrib, sum_ite_eq, if_pos (mem_univ _), ih]
    unfold weight2
    rw [sum_insert hnot, ha]
    rw [sum_congr rfl (show ∀ x ∈ s,
      3 * (4 : ℕ) ^ (((insert a s).filter (fun y => y < x ∧ (Setoid.ker c).r y x)).card) =
      3 * 4 ^ ((s.filter (fun y => y < x ∧ (Setoid.ker c).r y x)).card) from
      fun x hx => by rw [he x hx])]
    omega

noncomputable def weightK2 {n : ℕ} (p : Partition n) : ℕ :=
  (weight p univ) ^ 2 + weight2 p univ

def splitPairColors (t q : ℕ) :
    (Fin (2 * t) → Fin q) ≃ (Fin t → Fin q × Fin q) :=
  { toFun := fun d i => (d ⟨2 * i.val, by omega⟩, d ⟨2 * i.val + 1, by omega⟩)
    invFun := fun f j => if j.val % 2 = 0 then (f ⟨j.val / 2, by omega⟩).1 else (f ⟨j.val / 2, by omega⟩).2
    left_inv := fun d => by
      funext j
      by_cases hj : j.val % 2 = 0
      · simp only [hj, ↓reduceIte]; congr 1; apply Fin.ext; dsimp only; omega
      · simp only [hj, ↓reduceIte]; congr 1; apply Fin.ext; dsimp only; omega
    right_inv := fun f => by
      funext i
      have h1 : (2 * i.val + 1) % 2 = 1 := by omega
      apply Prod.ext <;> dsimp only <;> simp only [Nat.mul_mod_right, h1, ↓reduceIte, one_ne_zero]
      · exact congrArg (fun k => (f k).1) (Fin.ext (by dsimp only; omega))
      · exact congrArg (fun k => (f k).2) (Fin.ext (by dsimp only; omega)) }

lemma colored_joinMatching {n : ℕ} (G : SimpleGraph (Fin n)) (t q : ℕ) :
    (∑ u : Fin (n + 2 * t) → Fin (q + 1), (2 : ℕ) ^ internal (joinMatching G t) (Setoid.ker u)) =
      ∑ c : Fin n → Fin (q + 1), 2 ^ internal G (Setoid.ker c) *
        ((q + 1 + weight (Setoid.ker c) univ) ^ 2 + (q + 1 + weight2 (Setoid.ker c) univ)) ^ t := by
  let S : Fans n (2 * t) := fun _ => univ
  let g (c : Fin n → Fin (q + 1)) (d : Fin (2 * t) → Fin (q + 1)) : ℕ :=
    2 ^ internal G (Setoid.ker c) *
      (∏ j : Fin (2 * t), 2 ^ ((univ.filter (fun x : Fin n => c x = d j)).card)) *
      (2 : ℕ) ^ (univ.filter (fun i : Fin t =>
        d ⟨2 * i.val, by omega⟩ = d ⟨2 * i.val + 1, by omega⟩)).card
  have hterm : ∀ u : Fin (n + 2 * t) → Fin (q + 1),
      (2 : ℕ) ^ internal (joinMatching G t) (Setoid.ker u) =
      g (u ∘ old n (2 * t)) (u ∘ tip n (2 * t)) := by
    intro u
    unfold internal
    rw [mono_joinMatching, bundle_total (samePart_attach_fresh G t u), Stars.mono, Stars.total]
    dsimp only [g, restrictFans, S, matchL, matchR, internal]
    simp only [Function.comp_apply]
    ring
  have hcomp :
      (∑ u : Fin (n + 2 * t) → Fin (q + 1), (2 : ℕ) ^ internal (joinMatching G t) (Setoid.ker u)) =
      ∑ c : Fin n → Fin (q + 1), ∑ d : Fin (2 * t) → Fin (q + 1), g c d := by
    calc
      (∑ u : Fin (n + 2 * t) → Fin (q + 1), (2 : ℕ) ^ internal (joinMatching G t) (Setoid.ker u))
          = ∑ u : Fin (n + 2 * t) → Fin (q + 1),
              g (splitColors n (2 * t) (q + 1) u).1 (splitColors n (2 * t) (q + 1) u).2 := by
            refine sum_congr rfl (fun u _ => hterm u)
      _ = ∑ z : (Fin n → Fin (q + 1)) × (Fin (2 * t) → Fin (q + 1)), g z.1 z.2 :=
            Equiv.sum_comp (splitColors n (2 * t) (q + 1)) (fun z => g z.1 z.2)
      _ = ∑ c : Fin n → Fin (q + 1), ∑ d : Fin (2 * t) → Fin (q + 1), g c d :=
            Fintype.sum_prod_type _
  rw [hcomp]
  refine sum_congr rfl (fun c _ => ?_)
  let w (b : Fin (q + 1)) : ℕ := 2 ^ ((univ.filter (fun x : Fin n => c x = b)).card)
  have hg_pair : ∀ f : Fin t → Fin (q + 1) × Fin (q + 1),
      g c ((splitPairColors t (q + 1)).symm f) =
      2 ^ internal G (Setoid.ker c) *
        ∏ i : Fin t, (if (f i).1 = (f i).2 then 2 else 1) * w (f i).1 * w (f i).2 := by
    intro f
    dsimp only [g]
    have hprod2t :
        (∏ j : Fin (2 * t), w ((splitPairColors t (q + 1)).symm f j)) =
        ∏ i : Fin t, (w (f i).1 * w (f i).2) := by
      let e : Fin (2 * t) ≃ Fin t × Fin 2 :=
        { toFun := fun j => (⟨j.val / 2, by omega⟩, ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩)
          invFun := fun ⟨i, k⟩ => ⟨2 * i.val + k.val, by omega⟩
          left_inv := fun j => Fin.ext (by dsimp only; omega)
          right_inv := fun ⟨i, k⟩ => Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)) }
      rw [← Equiv.prod_comp e.symm]
      rw [Fintype.prod_prod_type]
      refine prod_congr rfl (fun i _ => ?_)
      rw [Fin.prod_univ_two]
      dsimp only [e, Equiv.symm_apply_apply, splitPairColors, Equiv.coe_fn_symm_mk]
      simp [Nat.mul_mod_right, show (2 * i.val + 1) % 2 = 1 by omega,
        show 2 * i.val / 2 = i.val by omega, show (2 * i.val + 1) / 2 = i.val by omega]
    have hpow2 :
        (2 : ℕ) ^ (univ.filter (fun i : Fin t =>
          (splitPairColors t (q + 1)).symm f ⟨2 * i.val, by omega⟩ =
            (splitPairColors t (q + 1)).symm f ⟨2 * i.val + 1, by omega⟩)).card =
        ∏ i : Fin t, (if (f i).1 = (f i).2 then 2 else 1) := by
      have heq_f : ∀ i : Fin t,
          (splitPairColors t (q + 1)).symm f ⟨2 * i.val, by omega⟩ = (f i).1 ∧
          (splitPairColors t (q + 1)).symm f ⟨2 * i.val + 1, by omega⟩ = (f i).2 := by
        intro i
        dsimp only [splitPairColors, Equiv.coe_fn_symm_mk]
        simp [Nat.mul_mod_right, show (2 * i.val + 1) % 2 = 1 by omega,
          show 2 * i.val / 2 = i.val by omega, show (2 * i.val + 1) / 2 = i.val by omega]
      simp only [fun i => (heq_f i).1, fun i => (heq_f i).2]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    change 2 ^ internal G (Setoid.ker c) * (∏ j : Fin (2 * t), w ((splitPairColors t (q + 1)).symm f j)) * _ = _
    rw [hprod2t, hpow2, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine prod_congr rfl (fun i _ => by ring)
  have hsum_d :
      (∑ d : Fin (2 * t) → Fin (q + 1), g c d) =
      ∑ f : Fin t → Fin (q + 1) × Fin (q + 1), g c ((splitPairColors t (q + 1)).symm f) := by
    exact (Equiv.sum_comp (splitPairColors t (q + 1)).symm (fun d => g c d)).symm
  rw [hsum_d, sum_congr rfl (fun f _ => hg_pair f), ← mul_sum,
    ← Fintype.prod_sum (fun (_ : Fin t) (p : Fin (q + 1) × Fin (q + 1)) =>
      (if p.1 = p.2 then 2 else 1) * w p.1 * w p.2),
    prod_const, card_univ, Fintype.card_fin]
  congr 1
  have hpair_sum :
      (∑ p : Fin (q + 1) × Fin (q + 1), (if p.1 = p.2 then 2 else 1) * w p.1 * w p.2) =
      (∑ b : Fin (q + 1), w b) ^ 2 + ∑ b : Fin (q + 1), 4 ^ ((univ.filter (fun x : Fin n => c x = b)).card) := by
    rw [Fintype.sum_prod_type]
    have hsplit_row (b1 : Fin (q + 1)) :
        (∑ b2 : Fin (q + 1), (if b1 = b2 then 2 else 1) * w b1 * w b2) =
        (∑ b2 : Fin (q + 1), w b1 * w b2) + w b1 * w b1 := by
      have hite (b2 : Fin (q + 1)) :
          (if b1 = b2 then 2 else 1) * w b1 * w b2 =
          w b1 * w b2 + if b1 = b2 then w b1 * w b1 else 0 := by
        split_ifs with h
        · subst h; ring
        · ring
      rw [sum_congr rfl (fun b2 _ => hite b2), sum_add_distrib, sum_ite_eq, if_pos (mem_univ b1)]
    rw [sum_congr rfl (fun b1 _ => hsplit_row b1), sum_add_distrib, sq, Finset.sum_mul]
    congr 1
    · refine sum_congr rfl (fun b1 _ => by rw [Finset.mul_sum])
    · refine sum_congr rfl (fun b1 _ => ?_)
      dsimp only [w]
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
  have hw1 : (∑ b : Fin (q + 1), w b) = q + 1 + weight (Setoid.ker c) univ := collapse c univ
  have hw4 : (∑ b : Fin (q + 1), 4 ^ ((univ.filter (fun x : Fin n => c x = b)).card)) =
      q + 1 + weight2 (Setoid.ker c) univ := collapse4 c univ
  rw [hpair_sum, hw1, hw4]

theorem joinMatching_reduced {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (t q : ℕ) :
    connectingCount (joinMatching G t) ≡ ∑ p : Partition n,
      q.descFactorial (blocks p - 1) * 2 ^ internal G p *
        ((q + 1 + weight p univ) ^ 2 + (q + 1 + weight2 p univ)) ^ t [MOD q + 1] := by
  let r : Fin n := ⟨0, hn⟩
  have he := colored_joinMatching G t q
  have h1 := divide (old n (2 * t) r) q (fun p => 2 ^ internal (joinMatching G t) p)
  have h2 := divide r q (fun p => 2 ^ internal G p *
    ((q + 1 + weight p univ) ^ 2 + (q + 1 + weight2 p univ)) ^ t)
  have h := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) (h1.symm.trans (he.trans h2))
  simp only [← mul_assoc] at h
  rw [← h]
  exact residue (old n (2 * t) r) _ _

theorem joinMatching_formula {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (t : ℕ) :
    (connectingCount (joinMatching G t) : ℤ) =
      ∑ p : Partition n, (-1 : ℤ) ^ (blocks p - 1) * (blocks p - 1).factorial *
        2 ^ internal G p * (weightK2 p : ℤ) ^ t := by
  let S : ℤ := ∑ p : Partition n, (-1 : ℤ) ^ (blocks p - 1) * (blocks p - 1).factorial *
    2 ^ internal G p * (weightK2 p : ℤ) ^ t
  have hmod : ∀ q : ℕ, n ≤ q →
      (connectingCount (joinMatching G t) : ℤ) ≡ S [ZMOD (q : ℤ) + 1] := by
    intro q hq
    have h := Int.natCast_modEq_iff.mpr (joinMatching_reduced hn G t q)
    push_cast at h
    refine h.trans (int_sum univ fun p => ?_)
    have hb : blocks p ≤ n := by
      unfold blocks
      rw [Nat.card_eq_fintype_card]
      simpa using Fintype.card_quotient_le p
    refine Int.ModEq.mul ((to_sign (show blocks p - 1 ≤ q by omega)).mul_right _) ?_
    have hbase : (((q : ℤ) + 1 + (weight p univ : ℤ)) ^ 2 + ((q : ℤ) + 1 + (weight2 p univ : ℤ))) ≡
        (weightK2 p : ℤ) [ZMOD (q : ℤ) + 1] := by
      unfold weightK2
      push_cast
      rw [Int.modEq_iff_dvd]
      refine ⟨-((q : ℤ) + 1 + 2 * (weight p univ : ℤ) + 1), ?_⟩
      ring
    exact hbase.pow t
  let z : ℤ := S - (connectingCount (joinMatching G t) : ℤ)
  let q : ℕ := n + z.natAbs
  have hd : (q : ℤ) + 1 ∣ z := (hmod q (by omega)).dvd
  by_contra hne
  have hz : z ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hle := Int.natAbs_le_of_dvd_ne_zero hd hz
  dsimp only [q] at hle
  omega

/-! ### Part 2: Shape decomposition and 2-adic valuation for `K_r ∨ (t · K_2)` -/

private lemma block_weight2_sum {r : ℕ} (B : Finset (Fin r)) :
    ∑ x ∈ B, 3 * (4 : ℕ) ^ ((B.filter (fun y => y < x)).card) = 2 ^ (2 * B.card) - 1 := by
  induction B using Finset.induction_on_max with
  | empty => simp
  | insert a B h ih =>
    have hnot : a ∉ B := fun h0 => (lt_irrefl a) (h a h0)
    have ha : (insert a B).filter (fun y => y < a) = B := by
      ext y; simp only [mem_filter, mem_insert]
      exact ⟨fun hu => hu.1.resolve_left hu.2.ne, fun hy => ⟨.inr hy, h y hy⟩⟩
    have he (x) (hx : x ∈ B) :
        (insert a B).filter (fun y => y < x) = B.filter (fun y => y < x) := by
      rw [filter_insert, if_neg (fun h' => (not_lt_of_ge (h x hx).le) h')]
    rw [sum_insert hnot, ha, sum_congr rfl (fun x hx => by rw [he x hx]), ih, card_insert_of_notMem hnot]
    have hpow : 1 ≤ 2 ^ (2 * B.card) := Nat.one_le_two_pow
    have h4 : (4 : ℕ) ^ B.card = 2 ^ (2 * B.card) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    rw [h4, mul_add, mul_one, pow_add, show 2 ^ 2 = 4 by decide]
    omega

lemma weight2_top_eq {r : ℕ} (p : Partition r) :
    weight2 p univ = ((shape p).map (fun x => 2 ^ (2 * x) - 1)).sum := by
  let : Fintype (Quotient p) := Fintype.ofFinite _
  unfold shape weight2
  have hsum : (((univ : Finset (Quotient p)).val.map (blockCard p)).map
      (fun x => 2 ^ (2 * x) - 1)).sum =
      ∑ z : Quotient p, (2 ^ (2 * blockCard p z) - 1) := by
    rw [Multiset.map_map]; rfl
  rw [hsum, ← Finset.sum_fiberwise univ (Quotient.mk p)]
  refine sum_congr rfl (fun z _ => ?_)
  let B := univ.filter (fun y : Fin r => Quotient.mk p y = z)
  have hB : B.card = blockCard p z := rfl
  rw [← hB, ← block_weight2_sum B]
  refine sum_congr rfl (fun x hx => ?_)
  congr 3
  ext y
  simp only [B, mem_filter, mem_univ, true_and]
  have hxz : Quotient.mk p x = z := (mem_filter.mp hx).2
  constructor
  · rintro ⟨hyx, hypx⟩
    exact ⟨(Quotient.sound hypx).trans hxz, hyx⟩
  · rintro ⟨hyz, hyx⟩
    exact ⟨hyx, Quotient.exact (hyz.trans hxz.symm)⟩

def shapeWeight2 (lam : Multiset ℕ) : ℕ :=
  (lam.map (fun x => 2 ^ (2 * x) - 1)).sum

def shapeWeightK2 (lam : Multiset ℕ) : ℕ :=
  (shapeWeight lam) ^ 2 + shapeWeight2 lam

noncomputable def shapeTermK2 (r t : ℕ) (lam : Multiset ℕ) : ℤ :=
  (-1 : ℤ) ^ (lam.card - 1) * (shapeCoeff r lam : ℤ) * (shapeWeightK2 lam : ℤ) ^ t

lemma connectingCount_joinMatching_eq_sum_shapes {r t : ℕ} (hr : 1 ≤ r) :
    (connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) : ℤ) =
    ∑ lam ∈ shapes r, shapeTermK2 r t lam := by
  rw [joinMatching_formula hr]
  rw [← Finset.sum_fiberwise_of_maps_to (g := shape (r := r)) (t := shapes r)
    (fun p _ => mem_image_of_mem (shape (r := r)) (mem_univ p))]
  refine sum_congr rfl (fun lam _ => ?_)
  have hconst : ∀ p ∈ univ.filter (fun p : Partition r => shape p = lam),
      (-1 : ℤ) ^ (blocks p - 1) * (blocks p - 1).factorial *
        2 ^ internal (⊤ : SimpleGraph (Fin r)) p * (weightK2 p : ℤ) ^ t =
      (-1 : ℤ) ^ (lam.card - 1) * (lam.card - 1).factorial *
        (2 : ℤ) ^ (lam.map (fun x => x * (x - 1) / 2)).sum * (shapeWeightK2 lam : ℤ) ^ t := by
    intro p hp
    have hs' := (mem_filter.mp hp).2
    have hwk2 : weightK2 p = shapeWeightK2 lam := by
      unfold weightK2 shapeWeightK2 shapeWeight shapeWeight2
      rw [weight_top_eq, weight2_top_eq, hs']
    rw [← shape_card, internal_top_eq, hwk2, hs']
  rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
  change (shapeCount r lam : ℤ) * _ = shapeTermK2 r t lam
  unfold shapeTermK2 shapeCoeff
  push_cast
  ring

lemma shapeWeight2_mod_four (lam : Multiset ℕ) (hpos : ∀ x ∈ lam, 0 < x) :
    shapeWeight2 lam ≡ 3 * lam.card [MOD 4] := by
  unfold shapeWeight2
  induction lam using Multiset.induction_on with
  | empty => simp [Nat.ModEq]
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have hx : 0 < x := hpos x (Multiset.mem_cons_self _ _)
    have h4x : 4 ∣ 2 ^ (2 * x) := by
      have : 2 * x = 2 + (2 * x - 2) := by omega
      rw [this, pow_add]
      exact ⟨2 ^ (2 * x - 2), by ring⟩
    have hxmod : 2 ^ (2 * x) - 1 ≡ 3 [MOD 4] := by
      unfold Nat.ModEq
      obtain ⟨u, hu⟩ := h4x
      have hu1 : 1 ≤ u := by
        have := Nat.two_pow_pos (2 * x)
        omega
      omega
    have ih' := ih (fun y hy => hpos y (Multiset.mem_cons_of_mem hy))
    rw [mul_add, mul_one, add_comm (3 * s.card) 3]
    exact hxmod.add ih'

lemma shapeWeightK2_mod_four (lam : Multiset ℕ) (hpos : ∀ x ∈ lam, 0 < x) :
    ((lam.card % 4 = 0 ∨ lam.card % 4 = 1) → 4 ∣ shapeWeightK2 lam) ∧
    ((lam.card % 4 = 2 ∨ lam.card % 4 = 3) → shapeWeightK2 lam % 4 = 2) := by
  have hw1 := shapeWeight_mod_two lam hpos
  have hw2 := shapeWeight2_mod_four lam hpos
  unfold Nat.ModEq at hw1 hw2
  have h1sq : (shapeWeight lam) ^ 2 % 4 = if lam.card % 2 = 0 then 0 else 1 := by
    have hmod : shapeWeight lam % 2 = lam.card % 2 := by simpa using hw1
    rcases Nat.even_or_odd (shapeWeight lam) with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hc : lam.card % 2 = 0 := by omega
      rw [if_pos hc, ha]
      have : (a + a) ^ 2 = 4 * (a * a) := by ring
      rw [this]; omega
    · have hc : lam.card % 2 = 1 := by omega
      rw [if_neg (by omega), ha]
      have : (2 * a + 1) ^ 2 = 4 * (a * a + a) + 1 := by ring
      rw [this]; omega
  have hsum_mod : shapeWeightK2 lam % 4 = ((shapeWeight lam) ^ 2 % 4 + shapeWeight2 lam % 4) % 4 := by
    unfold shapeWeightK2
    exact Nat.add_mod _ _ 4
  have h2m : shapeWeight2 lam % 4 = (3 * lam.card) % 4 := hw2
  constructor
  · intro h01
    rcases h01 with h0 | h1
    · have hev : lam.card % 2 = 0 := by omega
      rw [Nat.dvd_iff_mod_eq_zero, hsum_mod, h1sq, if_pos hev, h2m]
      omega
    · have hod : lam.card % 2 ≠ 0 := by omega
      rw [Nat.dvd_iff_mod_eq_zero, hsum_mod, h1sq, if_neg hod, h2m]
      omega
  · intro h23
    rcases h23 with h2 | h3
    · have hev : lam.card % 2 = 0 := by omega
      rw [hsum_mod, h1sq, if_pos hev, h2m]
      omega
    · have hod : lam.card % 2 ≠ 0 := by omega
      rw [hsum_mod, h1sq, if_neg hod, h2m]
      omega

def minVal (r : ℕ) : ℕ :=
  cost r - (if Even r then 1 else 0)

lemma minVal_add_one_le_r {r : ℕ} (hr : 3 ≤ r) : minVal r + 1 ≤ r := by
  have hcb := cost_add_bitSum r
  unfold minVal
  by_cases hev : Even r
  · rw [if_pos hev]
    have hbp := bitSum_pos (show 0 < r by omega)
    have hcost : 1 ≤ cost r := by
      have : 2 ∣ r := by obtain ⟨u, hu⟩ := hev; exact ⟨u, by omega⟩
      by_contra h0
      have hc0 : cost r = 0 := by omega
      rw [hc0] at hcb
      have := cost_ge_one_of_even (r := r) (by omega) hev
      omega
    omega
  · rw [if_neg hev]
    have hodd : Odd r := Nat.not_even_iff_odd.mp hev
    have h2 : 2 ≤ bitSum r := bitSum_ge_two_of_odd_ge_three hodd hr
    omega
where
  cost_ge_one_of_even {r : ℕ} (hr : 1 ≤ r) (hev : Even r) : 1 ≤ cost r := by
    obtain ⟨u, rfl⟩ := hev
    rw [show u + u = 2 * u by omega]
    cases u with
    | zero => omega
    | succ u => rw [cost_even]; omega

lemma shapeTermK2_dvd_of_card_01 {r t : ℕ} (hr : 3 ≤ r) (ht : r ≤ t)
    {lam : Multiset ℕ} (hlam : lam ∈ shapes r)
    (h01 : lam.card % 4 = 0 ∨ lam.card % 4 = 1) :
    (2 : ℤ) ^ (t + minVal r + 1) ∣ shapeTermK2 r t lam := by
  have ⟨_, hpos⟩ := mem_shapes_iff.mp hlam
  have hd4 : 4 ∣ shapeWeightK2 lam := (shapeWeightK2_mod_four lam hpos).1 h01
  have hpow : 2 ^ (2 * t) ∣ (shapeWeightK2 lam) ^ t := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by simpa using hd4) t
  have hle := minVal_add_one_le_r hr
  have hpow2 : 2 ^ (t + minVal r + 1) ∣ (shapeWeightK2 lam) ^ t :=
    (Nat.pow_dvd_pow 2 (by omega : t + minVal r + 1 ≤ 2 * t)).trans hpow
  have hpow_z : (2 : ℤ) ^ (t + minVal r + 1) ∣ ((shapeWeightK2 lam : ℤ) ^ t) := by
    exact_mod_cast hpow2
  unfold shapeTermK2
  exact dvd_mul_of_dvd_right hpow_z _

private lemma bitSum_four_mul_add_two_eq (u : ℕ) :
    bitSum (4 * u + 2) = bitSum (4 * u + 1) := by
  rw [show 4 * u + 2 = 2 * (2 * u + 1) by omega, bitSum_even,
    show 4 * u + 1 = 2 * (2 * u) + 1 by omega, bitSum_odd,
    bitSum_odd, bitSum_even]

lemma shapeTermK2_dvd_of_ge3 {r t : ℕ} (hr : 3 ≤ r)
    {lam : Multiset ℕ} (hlam : lam ∈ shapes r)
    (h23 : lam.card % 4 = 2 ∨ lam.card % 4 = 3)
    (h3 : ∃ x ∈ lam, 3 ≤ x) :
    (2 : ℤ) ^ (t + minVal r + 1) ∣ shapeTermK2 r t lam := by
  have ⟨hsum, hpos⟩ := mem_shapes_iff.mp hlam
  have hw_mod4 := (shapeWeightK2_mod_four lam hpos).2 h23
  have hw_even : 2 ∣ shapeWeightK2 lam := ⟨shapeWeightK2 lam / 2, by omega⟩
  have hwt : 2 ^ t ∣ (shapeWeightK2 lam) ^ t := pow_dvd_pow_of_dvd hw_even t
  obtain ⟨x0, hx0, hx3⟩ := h3
  have hex2 : r + 2 ≤ (lam.map (fun x => x * (x - 1) / 2 + bitSum x)).sum := by
    obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem hx0
    simp only [Multiset.sum_cons, Multiset.map_cons] at hsum ⊢
    have h1 := block_excess_ge_two x0 hx3
    have h2 : rest.sum ≤ (rest.map (fun x => x * (x - 1) / 2 + bitSum x)).sum := by
      have hpos_rest : ∀ y ∈ rest, 0 < y := fun y hy => hpos y (Multiset.mem_cons_of_mem hy)
      clear hx0 hx3 hsum h1 hlam h23 hw_mod4 hw_even hwt hpos
      induction rest using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.sum_cons, Multiset.map_cons]
        have ha := block_excess_nonneg a (hpos_rest a (Multiset.mem_cons_self _ _))
        have hs := ih (fun y hy => hpos_rest y (Multiset.mem_cons_of_mem hy))
        omega
    omega
  have hkey := v2_shape_coeff (by omega) lam hsum hpos
  change v2 (shapeCoeff r lam) + bitSum r + bitSum (lam.card - 1) = _ at hkey
  have hsub : bitSum lam.card ≤ ∑ u ∈ lam.toFinset, bitSum (lam.count u) := by
    rw [← Multiset.toFinset_sum_count_eq lam]
    exact bitSum_finset_sum_le lam.toFinset (fun u => lam.count u)
  have hcard_bs : bitSum (lam.card - 1) ≤ bitSum lam.card := by
    rcases h23 with h2 | h3c
    · obtain ⟨u, hu⟩ : ∃ u, lam.card = 4 * u + 2 := ⟨lam.card / 4, by omega⟩
      rw [hu, show 4 * u + 2 - 1 = 4 * u + 1 by omega, bitSum_four_mul_add_two_eq]
    · obtain ⟨u, hu⟩ : ∃ u, lam.card = 4 * u + 3 := ⟨lam.card / 4, by omega⟩
      rw [hu, show 4 * u + 3 - 1 = 2 * (2 * u + 1) by omega,
        show 4 * u + 3 = 2 * (2 * u + 1) + 1 by omega,
        bitSum_odd (2 * u + 1), bitSum_even (2 * u + 1)]
      omega
  have hrc := cost_add_bitSum r
  have hv_le : minVal r + 1 ≤ v2 (shapeCoeff r lam) := by
    have : cost r + 1 ≤ v2 (shapeCoeff r lam) := by omega
    unfold minVal
    omega
  have hd_c : 2 ^ (minVal r + 1) ∣ shapeCoeff r lam :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
      (shapeCoeff_ne_zero lam hsum hpos)).mpr hv_le
  have hprod : 2 ^ (t + minVal r + 1) ∣ shapeCoeff r lam * (shapeWeightK2 lam) ^ t := by
    rw [show t + minVal r + 1 = (minVal r + 1) + t by omega, pow_add]
    exact mul_dvd_mul hd_c hwt
  have hprod_z : (2 : ℤ) ^ (t + minVal r + 1) ∣ ((shapeCoeff r lam * (shapeWeightK2 lam) ^ t : ℕ) : ℤ) := by
    exact_mod_cast hprod
  unfold shapeTermK2
  rw [mul_assoc]
  exact dvd_mul_of_dvd_right (by simpa [Nat.cast_mul, Nat.cast_pow] using hprod_z) _

lemma shapeTermK2_outside_A_vanishes {r t : ℕ} (hr : 3 ≤ r) (ht : r ≤ t)
    {lam : Multiset ℕ} (hlam : lam ∈ shapes r)
    (hnotA : ∀ a, lam = shapeA r a → (r - a) % 4 ≠ 2 ∧ (r - a) % 4 ≠ 3) :
    (2 : ℤ) ^ (t + minVal r + 1) ∣ shapeTermK2 r t lam := by
  by_cases h01 : lam.card % 4 = 0 ∨ lam.card % 4 = 1
  · exact shapeTermK2_dvd_of_card_01 hr ht hlam h01
  · have h23 : lam.card % 4 = 2 ∨ lam.card % 4 = 3 := by omega
    by_cases h3 : ∃ x ∈ lam, 3 ≤ x
    · exact shapeTermK2_dvd_of_ge3 hr hlam h23 h3
    · have ⟨hsum, hpos⟩ := mem_shapes_iff.mp hlam
      have hall12 : ∀ x ∈ lam, x = 1 ∨ x = 2 := fun x hx => by
        have := hpos x hx
        have : x < 3 := by by_contra hge; exact h3 ⟨x, hx, by omega⟩
        omega
      let c1 := lam.count 1
      let c2 := lam.count 2
      have hlam_eq : lam = shapeA r c2 := by
        have hrep : lam = Multiset.replicate c2 2 + Multiset.replicate c1 1 := by
          ext x
          simp only [Multiset.count_add, Multiset.count_replicate]
          by_cases hx1 : x = 1; · subst hx1; simp [c1]
          by_cases hx2 : x = 2; · subst hx2; simp [c2]
          simp only [Ne.symm hx1, Ne.symm hx2, ↓reduceIte, add_zero]
          by_contra hne
          rcases hall12 x (Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)) with rfl | rfl <;>
            contradiction
        have hsum_c : 2 * c2 + c1 = r := by
          have hs := congrArg Multiset.sum hrep
          simp only [hsum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
          omega
        rw [hrep, show c1 = r - 2 * c2 by omega]
        rfl
      have hcard_eq : lam.card = r - c2 := by
        rw [hlam_eq]
        unfold shapeA
        have h2c2 : 2 * c2 ≤ r := by
          have := congrArg Multiset.sum hlam_eq
          unfold shapeA at this
          simp only [hsum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
          omega
        simp only [Multiset.card_add, Multiset.card_replicate]
        omega
      have hbad := hnotA c2 hlam_eq
      rw [← hcard_eq] at hbad
      omega

/-! ### Part 3: Mod-2 evaluation of surviving `shapeA` terms for `r % 12 ∈ {2, 4, 5, 6, 8, 9}` -/

def idxA23 (r : ℕ) : Finset ℕ :=
  (range (r / 2 + 1)).filter (fun a => (r - a) % 4 = 2 ∨ (r - a) % 4 = 3)

lemma shapeA_mem_shapes_of_idxA23 {r a : ℕ} (ha : a ∈ idxA23 r) :
    shapeA r a ∈ shapes r := by
  have ha_lt := mem_range.mp (mem_filter.mp ha).1
  refine mem_shapes_iff.mpr ⟨?_, ?_⟩
  · unfold shapeA
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega
  · intro x hx
    unfold shapeA at hx
    rcases Multiset.mem_add.mp hx with h | h <;> rw [(Multiset.mem_replicate.mp h).2] <;> decide

lemma shapeA_inj_local (r : ℕ) : Function.Injective (shapeA r) := by
  intro a1 a2 h
  have := congrArg (fun s => s.count 2) h
  simpa [shapeA, Multiset.count_add, Multiset.count_replicate] using this

private lemma succ_mul_choose (n : ℕ) :
    ∀ k : ℕ, (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [Nat.choose_one_right]
    | succ k =>
      rw [Nat.choose_succ_succ (n + 1) (k + 1), Nat.choose_succ_succ n k]
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 : (n + 2) * n.choose k = (n + 1) * n.choose k + n.choose k := by ring
      have h4 : (n + 2) * n.choose (k + 1) = (n + 1) * n.choose (k + 1) + n.choose (k + 1) := by ring
      have h5 : (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 1) =
          (n + 1).choose (k + 1) * (k + 2) := by ring
      have h6 : n.choose k + n.choose (k + 1) = (n + 1).choose (k + 1) :=
        (Nat.choose_succ_succ n k).symm
      nlinarith

private lemma int_modEq_mul_left_scale {a b m : ℤ} (c : ℤ) (h : a ≡ b [ZMOD m]) :
    c * a ≡ c * b [ZMOD c * m] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [← mul_sub, hk]; ring⟩

private lemma even_choose_odd_mod2 (c d : ℕ) :
    (2 * c).choose (2 * d + 1) % 2 = 0 := by
  cases c with
  | zero => simp
  | succ c =>
    have h := succ_mul_choose (2 * c + 1) (2 * d)
    rw [show 2 * (c + 1) = 2 * c + 2 by omega]
    change (2 * c + 2) * (2 * c + 1).choose (2 * d) =
      (2 * c + 2).choose (2 * d + 1) * (2 * d + 1) at h
    have hd2 : 2 ∣ (2 * c + 2).choose (2 * d + 1) * (2 * d + 1) := by
      rw [← h]; exact ⟨(c + 1) * (2 * c + 1).choose (2 * d), by ring⟩
    have hcop : Nat.Coprime 2 (2 * d + 1) := Nat.coprime_two_left.mpr ⟨d, rfl⟩
    obtain ⟨w, hw⟩ := hcop.dvd_of_dvd_mul_right hd2
    omega

private lemma choose_two_mul_mod2 (c : ℕ) :
    ∀ d : ℕ, (2 * c).choose (2 * d) % 2 = c.choose d % 2 := by
  induction c with
  | zero =>
    intro d
    cases d with
    | zero => simp
    | succ d => rw [Nat.choose_eq_zero_of_lt (by omega : 0 < 2 * (d + 1)),
                    Nat.choose_eq_zero_of_lt (by omega : 0 < d + 1)]
  | succ c ih =>
    intro d
    cases d with
    | zero => simp
    | succ d =>
      have hsplit : (2 * (c + 1)).choose (2 * (d + 1)) =
          (2 * c).choose (2 * d) + (2 * c).choose (2 * (d + 1)) +
            2 * (2 * c).choose (2 * d + 1) := by
        rw [show 2 * (c + 1) = (2 * c + 1) + 1 by omega,
          show 2 * (d + 1) = (2 * d + 1) + 1 by omega,
          Nat.choose_succ_succ (2 * c + 1) (2 * d + 1),
          Nat.choose_succ_succ (2 * c) (2 * d),
          Nat.choose_succ_succ (2 * c) (2 * d + 1)]
        simp only [Nat.succ_eq_add_one]
        ring
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.add_mod, ih d, ih (d + 1), ← Nat.add_mod,
        ← Nat.choose_succ_succ c d]

private lemma odd_choose_even_mod2 (c d : ℕ) :
    (2 * c + 1).choose (2 * d) % 2 = c.choose d % 2 := by
  cases d with
  | zero => simp
  | succ d =>
    rw [show 2 * (d + 1) = (2 * d + 1) + 1 by omega,
      Nat.choose_succ_succ (2 * c) (2 * d + 1), Nat.add_mod,
      even_choose_odd_mod2 c d, zero_add, Nat.mod_mod,
      Nat.succ_eq_add_one, show (2 * d + 1) + 1 = 2 * (d + 1) by omega, choose_two_mul_mod2 c (d + 1)]

private lemma odd_choose_odd_mod2 (c d : ℕ) :
    (2 * c + 1).choose (2 * d + 1) % 2 = c.choose d % 2 := by
  rw [Nat.choose_succ_succ (2 * c) (2 * d), Nat.add_mod,
    choose_two_mul_mod2 c d, even_choose_odd_mod2 c d, add_zero, Nat.mod_mod]

private lemma choose_four_three_mod2 (b u : ℕ) :
    (4 * b + 3).choose (4 * u + 2) % 2 = b.choose u % 2 := by
  rw [show 4 * b + 3 = 2 * (2 * b + 1) + 1 by omega,
    show 4 * u + 2 = 2 * (2 * u + 1) by omega,
    odd_choose_even_mod2, odd_choose_odd_mod2]

private lemma V_mod2_eq_one_of_mod6 {m : ℕ}
    (hm : m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4) : V m % 2 = 1 := by
  have hv := V_mod8_eq m
  have hmod2 : V m % 2 = (V m % 8) % 2 := by omega
  rw [hmod2, hv]
  have hfin : ∀ x : Fin 24,
      (x.val % 6 = 1 ∨ x.val % 6 = 2 ∨ x.val % 6 = 3 ∨ x.val % 6 = 4) →
      (stateAt x.val).1.val % 2 = 1 := by decide
  exact hfin ⟨m % 24, Nat.mod_lt m (by decide)⟩ (by dsimp only; omega)

lemma even_r_sum_idxA23_v2 {m t : ℕ} (hm_pos : 2 ≤ m)
    (hm6 : m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4) (ht : 2 * m ≤ t) :
    2 ^ (t + minVal (2 * m)) ∣ connectingCount (joinMatching (⊤ : SimpleGraph (Fin (2 * m))) t) ∧
    ¬ 2 ^ (t + minVal (2 * m) + 1) ∣ connectingCount (joinMatching (⊤ : SimpleGraph (Fin (2 * m))) t) := by
  let r := 2 * m
  have hr3 : 3 ≤ r := by omega
  have hcost_ge : 1 ≤ cost r := by
    have hev : Even r := ⟨m, by omega⟩
    cases m with
    | zero => omega
    | succ m => rw [show r = 2 * (m + 1) by omega, cost_even]; omega
  have hmin_eq : minVal r = cost r - 1 := by
    unfold minVal
    rw [if_pos ⟨m, by omega⟩]
  have hcongr_out :
      (connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) : ℤ) ≡
      ∑ a ∈ idxA23 r, shapeTermK2 r t (shapeA r a) [ZMOD (2 : ℤ) ^ (t + minVal r + 1)] := by
    rw [connectingCount_joinMatching_eq_sum_shapes (by omega)]
    have hsub : (idxA23 r).image (shapeA r) ⊆ shapes r := by
      intro lam hlam
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hlam
      exact shapeA_mem_shapes_of_idxA23 ha
    have hsplit : ∑ lam ∈ shapes r, shapeTermK2 r t lam =
        (∑ lam ∈ (idxA23 r).image (shapeA r), shapeTermK2 r t lam) +
          ∑ lam ∈ shapes r \ (idxA23 r).image (shapeA r), shapeTermK2 r t lam := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hsub]
    have hdvd_rest : (2 : ℤ) ^ (t + minVal r + 1) ∣
        ∑ lam ∈ shapes r \ (idxA23 r).image (shapeA r), shapeTermK2 r t lam := by
      refine dvd_sum fun lam hmem => ?_
      have ⟨hs, hnot⟩ := mem_sdiff.mp hmem
      refine shapeTermK2_outside_A_vanishes hr3 ht hs fun a ha => ?_
      have hlt : a < r / 2 + 1 := by
        have ⟨hsum, _⟩ := mem_shapes_iff.mp hs
        have := congrArg Multiset.sum ha
        unfold shapeA at this
        simp only [hsum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
        omega
      constructor <;> intro hmod <;> apply hnot
      · exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr hlt, Or.inl hmod⟩, ha.symm⟩
      · exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr hlt, Or.inr hmod⟩, ha.symm⟩
    rw [hsplit, sum_image (fun x _ y _ h => shapeA_inj_local r h), Int.modEq_iff_dvd]
    obtain ⟨q, hq⟩ := hdvd_rest
    exact ⟨-q, by linarith⟩
  have hterm_mod : ∀ a ∈ idxA23 r,
      shapeTermK2 r t (shapeA r a) ≡
      (2 : ℤ) ^ (t + minVal r) *
        ((if (r - a) % 4 = 2 then (((((r - a) / 2).choose (m - (r - a) / 2) : ℕ) % 2 : ℕ) : ℤ) else 0))
      [ZMOD (2 : ℤ) ^ (t + minVal r + 1)] := by
    intro a ha
    have ha_lt := mem_range.mp (mem_filter.mp ha).1
    have h23 := (mem_filter.mp ha).2
    have ha2 : 2 * a ≤ r := by omega
    let n := r - a
    have hn_pos : 1 ≤ n := by omega
    have hcm := shapeCoeff_shapeA_mul ha2 hn_pos
    change shapeCoeff r (shapeA r a) * n = r.factorial * n.choose a at hcm
    rw [← pow_cost_mul_oddFact r, mul_assoc] at hcm
    have hposA : ∀ x ∈ shapeA r a, 0 < x :=
      (mem_shapes_iff.mp (shapeA_mem_shapes_of_idxA23 ha)).2
    have hcard : (shapeA r a).card = n := by
      unfold shapeA
      simp only [Multiset.card_add, Multiset.card_replicate]
      omega
    have hw_mod4 := (shapeWeightK2_mod_four (shapeA r a) hposA).2 (by rwa [hcard])
    have hw_half_odd : Odd (shapeWeightK2 (shapeA r a) / 2) := ⟨(shapeWeightK2 (shapeA r a) / 2) / 2, by omega⟩
    have hw_eq2 : shapeWeightK2 (shapeA r a) = 2 * (shapeWeightK2 (shapeA r a) / 2) := by omega
    rcases h23 with hn2 | hn3
    · have hodd_k : Odd (n / 2) := ⟨n / 4, by omega⟩
      have hn_eq : n = 2 * (n / 2) := by omega
      have ha_eq : a = 2 * (m - n / 2) := by omega
      have hcm' : shapeCoeff r (shapeA r a) * (n / 2) =
          2 ^ minVal r * (oddFact r * n.choose a) := by
        have hcost_eq : 2 ^ cost r = 2 * 2 ^ minVal r := by
          rw [hmin_eq, ← pow_succ']; congr 1; omega
        rw [hcost_eq] at hcm
        have h2 : 2 * (shapeCoeff r (shapeA r a) * (n / 2)) =
            2 * (2 ^ minVal r * (oddFact r * n.choose a)) := by
          calc 2 * (shapeCoeff r (shapeA r a) * (n / 2))
              = shapeCoeff r (shapeA r a) * (2 * (n / 2)) := by ring
            _ = shapeCoeff r (shapeA r a) * n := by rw [← hn_eq]
            _ = 2 * 2 ^ minVal r * (oddFact r * n.choose a) := hcm
            _ = 2 * (2 ^ minVal r * (oddFact r * n.choose a)) := by ring
        omega
      have hcop : Nat.Coprime (2 ^ minVal r) (n / 2) :=
        (Nat.coprime_two_left.mpr hodd_k).pow_left (minVal r)
      have hdvd_c : 2 ^ minVal r ∣ shapeCoeff r (shapeA r a) :=
        hcop.dvd_of_dvd_mul_right ⟨oddFact r * n.choose a, hcm'⟩
      let q := shapeCoeff r (shapeA r a) / 2 ^ minVal r
      have hcq : shapeCoeff r (shapeA r a) = 2 ^ minVal r * q := (Nat.mul_div_cancel' hdvd_c).symm
      have hqk : q * (n / 2) = oddFact r * n.choose a := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (minVal r))
        calc 2 ^ minVal r * (q * (n / 2)) = (2 ^ minVal r * q) * (n / 2) := by ring
          _ = shapeCoeff r (shapeA r a) * (n / 2) := by rw [← hcq]
          _ = 2 ^ minVal r * (oddFact r * n.choose a) := hcm'
      have hq_mod : q % 2 = (n / 2).choose (m - n / 2) % 2 := by
        have h1 := congrArg (fun x => x % 2) hqk
        have hof : oddFact r % 2 = 1 := by obtain ⟨u2, hu2⟩ := odd_oddFact r; omega
        have hch : n.choose a % 2 = (n / 2).choose (m - n / 2) % 2 := by
          conv_lhs => rw [hn_eq, ha_eq]
          exact choose_two_mul_mod2 (n / 2) (m - n / 2)
        have hndiv2 : (n / 2) % 2 = 1 := by
          obtain ⟨u1, hu1⟩ := hodd_k; omega
        rw [Nat.mul_mod, hndiv2, mul_one, Nat.mod_mod,
          Nat.mul_mod (oddFact r), hof, one_mul, Nat.mod_mod, hch] at h1
        exact h1
      have hw_pow_odd : Odd ((shapeWeightK2 (shapeA r a) / 2) ^ t) :=
        Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr hw_half_odd).pow_left t)
      have hst : shapeTermK2 r t (shapeA r a) =
          (2 : ℤ) ^ (t + minVal r) * ((-1 : ℤ) ^ (n - 1) * (q : ℤ) * (((shapeWeightK2 (shapeA r a) / 2 : ℕ) : ℤ) ^ t)) := by
        unfold shapeTermK2
        conv_lhs => rw [hcard, hcq, hw_eq2]
        rw [Nat.cast_mul, Nat.cast_mul, mul_pow, pow_add]
        push_cast
        ring
      have hmod2_prod : ((-1 : ℤ) ^ (n - 1) * (q : ℤ) * (((shapeWeightK2 (shapeA r a) / 2 : ℕ) : ℤ) ^ t)) ≡
          ((((n / 2).choose (m - n / 2) : ℕ) % 2 : ℕ) : ℤ) [ZMOD 2] := by
        rw [Int.modEq_iff_dvd]
        have hneg : (-1 : ℤ) ^ (n - 1) = -1 := by
          rw [show n - 1 = 2 * (n / 2 - 1) + 1 by omega]
          exact Odd.neg_one_pow ⟨n / 2 - 1, by omega⟩
        rw [hneg]
        obtain ⟨w, hw⟩ := hw_pow_odd
        have hq2 : (q : ℤ) % 2 = ((((n / 2).choose (m - n / 2) : ℕ) : ℤ) % 2) := by omega
        rw [← Nat.cast_pow, hw]
        push_cast
        have hlin : ((((n / 2).choose (m - n / 2) : ℕ) : ℤ) % 2) - (-1 : ℤ) * (q : ℤ) * (2 * (w : ℤ) + 1) =
            (q : ℤ) + ((((n / 2).choose (m - n / 2) : ℕ) : ℤ) % 2) + 2 * ((q : ℤ) * (w : ℤ)) := by ring
        rw [hlin]
        refine ⟨((q : ℤ) + ((((n / 2).choose (m - n / 2) : ℕ) : ℤ) % 2)) / 2 + (q : ℤ) * (w : ℤ), ?_⟩
        omega
      rw [if_pos hn2, hst, show (2 : ℤ) ^ (t + minVal r + 1) = (2 : ℤ) ^ (t + minVal r) * 2 by rw [pow_succ]]
      exact int_modEq_mul_left_scale ((2 : ℤ) ^ (t + minVal r)) hmod2_prod
    · have hodd_n : Odd n := ⟨2 * (n / 4) + 1, by omega⟩
      have hcop : Nat.Coprime (2 ^ cost r) n :=
        (Nat.coprime_two_left.mpr hodd_n).pow_left (cost r)
      have hdvd_c : 2 ^ cost r ∣ shapeCoeff r (shapeA r a) :=
        hcop.dvd_of_dvd_mul_right ⟨oddFact r * n.choose a, hcm⟩
      have hdvd_all : 2 ^ (t + minVal r + 1) ∣ shapeCoeff r (shapeA r a) * (shapeWeightK2 (shapeA r a)) ^ t := by
        rw [show t + minVal r + 1 = cost r + t by omega, pow_add]
        refine mul_dvd_mul hdvd_c ?_
        rw [hw_eq2, mul_pow]
        exact dvd_mul_right _ _
      have hdvd_z : (2 : ℤ) ^ (t + minVal r + 1) ∣ shapeTermK2 r t (shapeA r a) := by
        unfold shapeTermK2
        rw [mul_assoc]
        exact dvd_mul_of_dvd_right (by exact_mod_cast (by exact_mod_cast hdvd_all :
          (2 : ℤ) ^ (t + minVal r + 1) ∣ ((shapeCoeff r (shapeA r a) * (shapeWeightK2 (shapeA r a)) ^ t : ℕ) : ℤ))) _
      have hnot2 : (r - a) % 4 ≠ 2 := by change n % 4 ≠ 2; omega
      rw [if_neg hnot2, mul_zero]
      rw [Int.modEq_iff_dvd]
      obtain ⟨q, hq⟩ := hdvd_z
      exact ⟨-q, by linarith⟩
  have hsum_mod : (connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) : ℤ) ≡
      (2 : ℤ) ^ (t + minVal r) *
        ∑ a ∈ idxA23 r, (if (r - a) % 4 = 2 then (((((r - a) / 2).choose (m - (r - a) / 2) : ℕ) % 2 : ℕ) : ℤ) else 0)
      [ZMOD (2 : ℤ) ^ (t + minVal r + 1)] := by
    refine hcongr_out.trans ?_
    rw [mul_sum, Int.modEq_iff_dvd, ← sum_sub_distrib]
    refine dvd_sum fun a ha => ?_
    rw [← Int.modEq_iff_dvd]
    exact hterm_mod a ha
  have hsum_odd : (∑ a ∈ idxA23 r,
      if (r - a) % 4 = 2 then (((((r - a) / 2).choose (m - (r - a) / 2) : ℕ) % 2 : ℕ) : ℤ) else 0) ≡
      1 [ZMOD 2] := by
    let idxEven := (idxA23 r).filter (fun a => (r - a) % 4 = 2)
    have hsplit_sum :
        (∑ a ∈ idxA23 r, if (r - a) % 4 = 2 then (((((r - a) / 2).choose (m - (r - a) / 2) : ℕ) % 2 : ℕ) : ℤ) else 0) =
        ∑ a ∈ idxEven, (((((r - a) / 2).choose (m - (r - a) / 2) : ℕ) % 2 : ℕ) : ℤ) := by
      rw [← sum_filter]
    rw [hsplit_sum]
    have hinj : ∀ a1 ∈ idxEven, ∀ a2 ∈ idxEven, (r - a1) / 2 = (r - a2) / 2 → a1 = a2 := by
      intro a1 h1 a2 h2 he
      have hm1 := (mem_filter.mp h1).2
      have hm2 := (mem_filter.mp h2).2
      have hr1 := mem_range.mp (mem_filter.mp (mem_filter.mp h1).1).1
      have hr2 := mem_range.mp (mem_filter.mp (mem_filter.mp h2).1).1
      omega
    have himg_sub : idxEven.image (fun a => (r - a) / 2) ⊆ (range (m + 1)).filter Odd := by
      intro k hk
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hk
      have h42 := (mem_filter.mp ha).2
      have hlt := mem_range.mp (mem_filter.mp (mem_filter.mp ha).1).1
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨(r - a) / 4, by omega⟩⟩
    have hzero_out : ∀ k ∈ (range (m + 1)).filter Odd,
        k ∉ idxEven.image (fun a => (r - a) / 2) → ((k.choose (m - k) % 2 : ℕ) : ℤ) = 0 := by
      intro k hk hnot
      have hk_le : k ≤ m := by have := mem_range.mp (mem_filter.mp hk).1; omega
      obtain ⟨u, hu⟩ := (mem_filter.mp hk).2
      have hlt2 : 2 * k < m := by
        by_contra hge
        apply hnot
        refine mem_image.mpr ⟨2 * (m - k), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩, by omega⟩
        · left; omega
        · omega
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    have hnat_sum :
        (∑ a ∈ idxEven, ((r - a) / 2).choose (m - (r - a) / 2) % 2) ≡ V m [MOD 2] := by
      have hreidx :
          (∑ a ∈ idxEven, ((r - a) / 2).choose (m - (r - a) / 2) % 2) =
          ∑ k ∈ idxEven.image (fun a => (r - a) / 2), k.choose (m - k) % 2 :=
        (Finset.sum_image (f := fun k => k.choose (m - k) % 2) hinj).symm
      rw [hreidx]
      have hsub_nat : ∑ k ∈ idxEven.image (fun a => (r - a) / 2), k.choose (m - k) % 2 =
          ∑ k ∈ (range (m + 1)).filter Odd, k.choose (m - k) % 2 := by
        refine sum_subset himg_sub fun k hk hnot => ?_
        have h := hzero_out k hk hnot
        exact_mod_cast h
      rw [hsub_nat]
      unfold V Nat.ModEq
      exact (Finset.sum_nat_mod _ 2 _).symm
    have hv1 := V_mod2_eq_one_of_mod6 hm6
    have htot : (∑ a ∈ idxEven, ((r - a) / 2).choose (m - (r - a) / 2) % 2) % 2 = 1 := by
      unfold Nat.ModEq at hnat_sum
      omega
    have htot_z : (∑ a ∈ idxEven, (((((r - a) / 2).choose (m - (r - a) / 2) : ℕ) % 2 : ℕ) : ℤ)) =
        ((∑ a ∈ idxEven, ((r - a) / 2).choose (m - (r - a) / 2) % 2 : ℕ) : ℤ) := by
      push_cast; rfl
    rw [htot_z]
    exact Int.natCast_modEq_iff.mpr (by unfold Nat.ModEq; omega)
  have hfinal_mod : (connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) : ℤ) ≡
      (2 : ℤ) ^ (t + minVal r) [ZMOD (2 : ℤ) ^ (t + minVal r + 1)] := by
    have hm := int_modEq_mul_left_scale ((2 : ℤ) ^ (t + minVal r)) hsum_odd
    rw [mul_one, ← pow_succ] at hm
    exact hsum_mod.trans hm
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hfinal_mod.symm
  constructor
  · have hz : (2 : ℤ) ^ (t + minVal r) ∣ (connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) : ℤ) := by
      refine ⟨1 + 2 * q, ?_⟩
      rw [pow_succ] at hq
      linarith
    exact_mod_cast hz
  · intro hd
    have hz : (2 : ℤ) ^ (t + minVal r + 1) ∣ (connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) : ℤ) := by
      exact_mod_cast hd
    have hsub := Int.modEq_iff_dvd.mp hfinal_mod
    have h1 : (2 : ℤ) ^ (t + minVal r + 1) ∣ (2 : ℤ) ^ (t + minVal r) := by
      have := dvd_add hsub hz
      simpa using this
    have hle := Int.le_of_dvd (pow_pos (by decide) _) h1
    have hlt : (2 : ℤ) ^ (t + minVal r) < (2 : ℤ) ^ (t + minVal r + 1) := by
      rw [pow_succ]; linarith [pow_pos (by decide : (0 : ℤ) < 2) (t + minVal r)]
    omega

lemma odd_r_mod12_59_sum_idxA23_v2 {u t : ℕ} (hu : 1 ≤ u)
    (hu3 : u % 3 ≠ 0) (ht : 4 * u + 1 ≤ t) :
    2 ^ (t + minVal (4 * u + 1)) ∣ connectingCount (joinMatching (⊤ : SimpleGraph (Fin (4 * u + 1))) t) ∧
    ¬ 2 ^ (t + minVal (4 * u + 1) + 1) ∣ connectingCount (joinMatching (⊤ : SimpleGraph (Fin (4 * u + 1))) t) := by
  let r := 4 * u + 1
  have hr3 : 3 ≤ r := by omega
  have hmin_eq : minVal r = cost r := by
    unfold minVal
    have hnot : ¬ Even r := by rintro ⟨w, hw⟩; omega
    rw [if_neg hnot, Nat.sub_zero]
  have hcongr_out :
      (connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) : ℤ) ≡
      ∑ a ∈ idxA23 r, shapeTermK2 r t (shapeA r a) [ZMOD (2 : ℤ) ^ (t + minVal r + 1)] := by
    rw [connectingCount_joinMatching_eq_sum_shapes (by omega)]
    have hsub : (idxA23 r).image (shapeA r) ⊆ shapes r := by
      intro lam hlam
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hlam
      exact shapeA_mem_shapes_of_idxA23 ha
    have hsplit : ∑ lam ∈ shapes r, shapeTermK2 r t lam =
        (∑ lam ∈ (idxA23 r).image (shapeA r), shapeTermK2 r t lam) +
          ∑ lam ∈ shapes r \ (idxA23 r).image (shapeA r), shapeTermK2 r t lam := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hsub]
    have hdvd_rest : (2 : ℤ) ^ (t + minVal r + 1) ∣
        ∑ lam ∈ shapes r \ (idxA23 r).image (shapeA r), shapeTermK2 r t lam := by
      refine dvd_sum fun lam hmem => ?_
      have ⟨hs, hnot⟩ := mem_sdiff.mp hmem
      refine shapeTermK2_outside_A_vanishes hr3 ht hs fun a ha => ?_
      have hlt : a < r / 2 + 1 := by
        have ⟨hsum, _⟩ := mem_shapes_iff.mp hs
        have := congrArg Multiset.sum ha
        unfold shapeA at this
        simp only [hsum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
        omega
      constructor <;> intro hmod <;> apply hnot
      · exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr hlt, Or.inl hmod⟩, ha.symm⟩
      · exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr hlt, Or.inr hmod⟩, ha.symm⟩
    rw [hsplit, sum_image (fun x _ y _ h => shapeA_inj_local r h), Int.modEq_iff_dvd]
    obtain ⟨q, hq⟩ := hdvd_rest
    exact ⟨-q, by linarith⟩
  have hterm_mod : ∀ a ∈ idxA23 r,
      shapeTermK2 r t (shapeA r a) ≡
      (2 : ℤ) ^ (t + minVal r) *
        ((if (r - a) % 4 = 3 then (((((r - a) / 4).choose (u - 1 - (r - a) / 4) : ℕ) % 2 : ℕ) : ℤ) else 0))
      [ZMOD (2 : ℤ) ^ (t + minVal r + 1)] := by
    intro a ha
    have ha_lt := mem_range.mp (mem_filter.mp ha).1
    have h23 := (mem_filter.mp ha).2
    have ha2 : 2 * a ≤ r := by omega
    let n := r - a
    have hn_pos : 1 ≤ n := by omega
    have hcm := shapeCoeff_shapeA_mul ha2 hn_pos
    change shapeCoeff r (shapeA r a) * n = r.factorial * n.choose a at hcm
    rw [← pow_cost_mul_oddFact r, mul_assoc] at hcm
    have hposA : ∀ x ∈ shapeA r a, 0 < x :=
      (mem_shapes_iff.mp (shapeA_mem_shapes_of_idxA23 ha)).2
    have hcard : (shapeA r a).card = n := by
      unfold shapeA
      simp only [Multiset.card_add, Multiset.card_replicate]
      omega
    have hw_mod4 := (shapeWeightK2_mod_four (shapeA r a) hposA).2 (by rwa [hcard])
    have hw_half_odd : Odd (shapeWeightK2 (shapeA r a) / 2) := ⟨(shapeWeightK2 (shapeA r a) / 2) / 2, by omega⟩
    have hw_eq2 : shapeWeightK2 (shapeA r a) = 2 * (shapeWeightK2 (shapeA r a) / 2) := by omega
    rcases h23 with hn2 | hn3
    · have hodd_k : Odd (n / 2) := ⟨n / 4, by omega⟩
      have hn_eq : n = 2 * (n / 2) := by omega
      have hsub_eq : a = 2 * (2 * u - n / 2) + 1 := by omega
      have hch_even : n.choose a % 2 = 0 := by
        rw [hn_eq, hsub_eq]
        exact even_choose_odd_mod2 (n / 2) (2 * u - n / 2)
      have hch_mul : 2 ∣ n.choose a := Nat.dvd_of_mod_eq_zero hch_even
      obtain ⟨ch2, hch2⟩ := hch_mul
      rw [hch2, hn_eq] at hcm
      have hcm' : shapeCoeff r (shapeA r a) * (n / 2) = 2 ^ cost r * (oddFact r * ch2) := by
        have h2 : 2 * (shapeCoeff r (shapeA r a) * (n / 2)) =
            2 * (2 ^ cost r * (oddFact r * ch2)) := by
          calc 2 * (shapeCoeff r (shapeA r a) * (n / 2))
              = shapeCoeff r (shapeA r a) * (2 * (n / 2)) := by ring
            _ = 2 ^ cost r * (oddFact r * (2 * ch2)) := hcm
            _ = 2 * (2 ^ cost r * (oddFact r * ch2)) := by ring
        omega
      have hcop : Nat.Coprime (2 ^ cost r) (n / 2) :=
        (Nat.coprime_two_left.mpr hodd_k).pow_left (cost r)
      have hdvd_c : 2 ^ cost r ∣ shapeCoeff r (shapeA r a) :=
        hcop.dvd_of_dvd_mul_right ⟨oddFact r * ch2, hcm'⟩
      let q := shapeCoeff r (shapeA r a) / 2 ^ cost r
      have hcq : shapeCoeff r (shapeA r a) = 2 ^ cost r * q := (Nat.mul_div_cancel' hdvd_c).symm
      have hqk : q * (n / 2) = oddFact r * ch2 := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (cost r))
        calc 2 ^ cost r * (q * (n / 2)) = (2 ^ cost r * q) * (n / 2) := by ring
          _ = shapeCoeff r (shapeA r a) * (n / 2) := by rw [← hcq]
          _ = 2 ^ cost r * (oddFact r * ch2) := hcm'
      have hch2_even : ch2 % 2 = 0 := by
        have hpas := succ_mul_choose (2 * (n / 2) - 1) (2 * (2 * u - n / 2))
        rw [show 2 * (n / 2) - 1 + 1 = n by omega,
          show 2 * (2 * u - n / 2) + 1 = a by omega, hch2] at hpas
        have h_eq : (n / 2) * (n - 1).choose (2 * (2 * u - n / 2)) = ch2 * a := by
          rw [← hn_eq] at hpas
          have h2 : 2 * ((n / 2) * (n - 1).choose (2 * (2 * u - n / 2))) = 2 * (ch2 * a) := by
            calc 2 * ((n / 2) * (n - 1).choose (2 * (2 * u - n / 2)))
                = (2 * (n / 2)) * (n - 1).choose (2 * (2 * u - n / 2)) := by ring
              _ = n * (n - 1).choose (2 * (2 * u - n / 2)) := by rw [← hn_eq]
              _ = 2 * ch2 * a := hpas
              _ = 2 * (ch2 * a) := by ring
          omega
        have hn1_even : (n - 1).choose (2 * (2 * u - n / 2)) % 2 = 0 := by
          have hk1 : n - 1 = 2 * (n / 2 - 1) + 1 := by omega
          have hpar_m : (2 * u - n / 2) % 2 = 1 := by
            obtain ⟨b, hb⟩ := hodd_k
            omega
          have hu_sub : 2 * u - n / 2 = 2 * ((2 * u - n / 2) / 2) + 1 := by omega
          rw [hk1, odd_choose_even_mod2]
          have hkm1 : n / 2 - 1 = 2 * ((n / 2 - 1) / 2) := by
            obtain ⟨b, hb⟩ := hodd_k
            omega
          rw [hkm1, hu_sub]
          exact even_choose_odd_mod2 ((n / 2 - 1) / 2) ((2 * u - n / 2) / 2)
        have h2_lhs : 2 ∣ (n / 2) * (n - 1).choose (2 * (2 * u - n / 2)) :=
          dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hn1_even) _
        rw [h_eq] at h2_lhs
        have hcop_a : Nat.Coprime 2 a := Nat.coprime_two_left.mpr ⟨2 * u - n / 2, by omega⟩
        exact Nat.mod_eq_zero_of_dvd (hcop_a.dvd_of_dvd_mul_right h2_lhs)
      have hq_even : 2 ∣ q := by
        have h1 := congrArg (fun x => x % 2) hqk
        have hndiv2 : (n / 2) % 2 = 1 := by
          obtain ⟨u1, hu1⟩ := hodd_k; omega
        rw [Nat.mul_mod, hndiv2, Nat.mul_mod (oddFact r), hch2_even] at h1
        exact Nat.dvd_of_mod_eq_zero (by omega)
      have hdvd_c1 : 2 ^ (cost r + 1) ∣ shapeCoeff r (shapeA r a) := by
        rw [pow_succ, hcq]
        exact mul_dvd_mul_left (2 ^ cost r) hq_even
      have hdvd_all : 2 ^ (t + minVal r + 1) ∣ shapeCoeff r (shapeA r a) * (shapeWeightK2 (shapeA r a)) ^ t := by
        rw [show t + minVal r + 1 = (cost r + 1) + t by omega, pow_add]
        refine mul_dvd_mul hdvd_c1 ?_
        rw [hw_eq2, mul_pow]
        exact dvd_mul_right _ _
      have hdvd_z : (2 : ℤ) ^ (t + minVal r + 1) ∣ shapeTermK2 r t (shapeA r a) := by
        unfold shapeTermK2
        rw [mul_assoc]
        exact dvd_mul_of_dvd_right (by exact_mod_cast (by exact_mod_cast hdvd_all :
          (2 : ℤ) ^ (t + minVal r + 1) ∣ ((shapeCoeff r (shapeA r a) * (shapeWeightK2 (shapeA r a)) ^ t : ℕ) : ℤ))) _
      have hnot3 : (r - a) % 4 ≠ 3 := by change n % 4 ≠ 3; omega
      rw [if_neg hnot3, mul_zero, Int.modEq_iff_dvd]
      obtain ⟨q', hq'⟩ := hdvd_z
      exact ⟨-q', by linarith⟩
    · have hodd_n : Odd n := ⟨2 * (n / 4) + 1, by omega⟩
      have hcop : Nat.Coprime (2 ^ cost r) n :=
        (Nat.coprime_two_left.mpr hodd_n).pow_left (cost r)
      have hdvd_c : 2 ^ cost r ∣ shapeCoeff r (shapeA r a) :=
        hcop.dvd_of_dvd_mul_right ⟨oddFact r * n.choose a, hcm⟩
      let q := shapeCoeff r (shapeA r a) / 2 ^ cost r
      have hcq : shapeCoeff r (shapeA r a) = 2 ^ cost r * q := (Nat.mul_div_cancel' hdvd_c).symm
      have hqn : q * n = oddFact r * n.choose a := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (cost r))
        calc 2 ^ cost r * (q * n) = (2 ^ cost r * q) * n := by ring
          _ = shapeCoeff r (shapeA r a) * n := by rw [← hcq]
          _ = 2 ^ cost r * (oddFact r * n.choose a) := hcm
      have hq_mod : q % 2 = (n / 4).choose (u - 1 - n / 4) % 2 := by
        have h1 := congrArg (fun x => x % 2) hqn
        have hn_mod : n % 2 = 1 := by obtain ⟨u1, hu1⟩ := hodd_n; omega
        have hof : oddFact r % 2 = 1 := by obtain ⟨u2, hu2⟩ := odd_oddFact r; omega
        have hn4 : n = 4 * (n / 4) + 3 := by omega
        have ha4 : a = 4 * (u - 1 - n / 4) + 2 := by omega
        have hch : n.choose a % 2 = (n / 4).choose (u - 1 - n / 4) % 2 := by
          conv_lhs => rw [hn4, ha4]
          exact choose_four_three_mod2 (n / 4) (u - 1 - n / 4)
        rw [Nat.mul_mod, hn_mod, mul_one, Nat.mod_mod,
          Nat.mul_mod (oddFact r), hof, one_mul, Nat.mod_mod, hch] at h1
        exact h1
      have hw_pow_odd : Odd ((shapeWeightK2 (shapeA r a) / 2) ^ t) :=
        Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr hw_half_odd).pow_left t)
      have hst : shapeTermK2 r t (shapeA r a) =
          (2 : ℤ) ^ (t + minVal r) * ((q : ℤ) * (((shapeWeightK2 (shapeA r a) / 2 : ℕ) : ℤ) ^ t)) := by
        unfold shapeTermK2
        have hsign : (-1 : ℤ) ^ ((shapeA r a).card - 1) = 1 := by
          rw [hcard]
          obtain ⟨w, hw⟩ := hodd_n
          rw [hw, show 2 * w + 1 - 1 = 2 * w by omega]
          exact Even.neg_one_pow ⟨w, by omega⟩
        conv_lhs => rw [hsign, one_mul, hcq, hw_eq2]
        rw [Nat.cast_mul, Nat.cast_mul, mul_pow, ← hmin_eq, pow_add]
        push_cast
        ring
      have hmod2_prod : ((q : ℤ) * (((shapeWeightK2 (shapeA r a) / 2 : ℕ) : ℤ) ^ t)) ≡
          ((((n / 4).choose (u - 1 - n / 4) : ℕ) % 2 : ℕ) : ℤ) [ZMOD 2] := by
        rw [Int.modEq_iff_dvd]
        obtain ⟨w, hw⟩ := hw_pow_odd
        have hq2 : (q : ℤ) % 2 = ((((n / 4).choose (u - 1 - n / 4) : ℕ) : ℤ) % 2) := by omega
        rw [← Nat.cast_pow, hw]
        push_cast
        have hlin : ((((n / 4).choose (u - 1 - n / 4) : ℕ) : ℤ) % 2) - (q : ℤ) * (2 * (w : ℤ) + 1) =
            ((((n / 4).choose (u - 1 - n / 4) : ℕ) : ℤ) % 2 - (q : ℤ)) - 2 * ((q : ℤ) * (w : ℤ)) := by ring
        rw [hlin]
        refine ⟨((((n / 4).choose (u - 1 - n / 4) : ℕ) : ℤ) % 2 - (q : ℤ)) / 2 - (q : ℤ) * (w : ℤ), ?_⟩
        omega
      rw [if_pos hn3, hst, show (2 : ℤ) ^ (t + minVal r + 1) = (2 : ℤ) ^ (t + minVal r) * 2 by rw [pow_succ]]
      exact int_modEq_mul_left_scale ((2 : ℤ) ^ (t + minVal r)) hmod2_prod
  have hsum_mod : (connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) : ℤ) ≡
      (2 : ℤ) ^ (t + minVal r) *
        ∑ a ∈ idxA23 r, (if (r - a) % 4 = 3 then (((((r - a) / 4).choose (u - 1 - (r - a) / 4) : ℕ) % 2 : ℕ) : ℤ) else 0)
      [ZMOD (2 : ℤ) ^ (t + minVal r + 1)] := by
    refine hcongr_out.trans ?_
    rw [mul_sum, Int.modEq_iff_dvd, ← sum_sub_distrib]
    refine dvd_sum fun a ha => ?_
    rw [← Int.modEq_iff_dvd]
    exact hterm_mod a ha
  have hsum_odd : (∑ a ∈ idxA23 r,
      if (r - a) % 4 = 3 then (((((r - a) / 4).choose (u - 1 - (r - a) / 4) : ℕ) % 2 : ℕ) : ℤ) else 0) ≡
      1 [ZMOD 2] := by
    let idx3 := (idxA23 r).filter (fun a => (r - a) % 4 = 3)
    have hsplit_sum :
        (∑ a ∈ idxA23 r, if (r - a) % 4 = 3 then (((((r - a) / 4).choose (u - 1 - (r - a) / 4) : ℕ) % 2 : ℕ) : ℤ) else 0) =
        ∑ a ∈ idx3, (((((r - a) / 4).choose (u - 1 - (r - a) / 4) : ℕ) % 2 : ℕ) : ℤ) := by
      rw [← sum_filter]
    rw [hsplit_sum]
    have hinj : ∀ a1 ∈ idx3, ∀ a2 ∈ idx3, (r - a1) / 4 = (r - a2) / 4 → a1 = a2 := by
      intro a1 h1 a2 h2 he
      have hm1 := (mem_filter.mp h1).2
      have hm2 := (mem_filter.mp h2).2
      have hr1 := mem_range.mp (mem_filter.mp (mem_filter.mp h1).1).1
      have hr2 := mem_range.mp (mem_filter.mp (mem_filter.mp h2).1).1
      omega
    have himg_sub : idx3.image (fun a => (r - a) / 4) ⊆ range u := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      have h43 := (mem_filter.mp ha).2
      have hlt := mem_range.mp (mem_filter.mp (mem_filter.mp ha).1).1
      exact mem_range.mpr (by omega)
    have hzero_out : ∀ b ∈ range u,
        b ∉ idx3.image (fun a => (r - a) / 4) → ((b.choose (u - 1 - b) % 2 : ℕ) : ℤ) = 0 := by
      intro b hb hnot
      have hb_lt : b < u := mem_range.mp hb
      have hlt2 : 2 * b < u - 1 := by
        by_contra hge
        apply hnot
        refine mem_image.mpr ⟨4 * (u - 1 - b) + 2, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩, by omega⟩
        · right; omega
        · omega
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    have hnat_sum :
        (∑ a ∈ idx3, ((r - a) / 4).choose (u - 1 - (r - a) / 4) % 2) ≡ fibDiag (u - 1) [MOD 2] := by
      have hreidx :
          (∑ a ∈ idx3, ((r - a) / 4).choose (u - 1 - (r - a) / 4) % 2) =
          ∑ b ∈ idx3.image (fun a => (r - a) / 4), b.choose (u - 1 - b) % 2 :=
        (Finset.sum_image (f := fun b => b.choose (u - 1 - b) % 2) hinj).symm
      rw [hreidx]
      have hsub_nat : ∑ b ∈ idx3.image (fun a => (r - a) / 4), b.choose (u - 1 - b) % 2 =
          ∑ b ∈ range u, b.choose (u - 1 - b) % 2 := by
        refine sum_subset himg_sub fun b hb hnot => ?_
        have h := hzero_out b hb hnot
        exact_mod_cast h
      rw [hsub_nat, show range u = range ((u - 1) + 1) by congr 1; omega]
      unfold fibDiag Nat.ModEq
      exact (Finset.sum_nat_mod _ 2 _).symm
    have hfib := fibDiag_mod_two (u - 1)
    rw [show u - 1 + 1 = u by omega, if_pos hu3] at hfib
    have htot : (∑ a ∈ idx3, ((r - a) / 4).choose (u - 1 - (r - a) / 4) % 2) % 2 = 1 := by
      unfold Nat.ModEq at hnat_sum
      omega
    have htot_z : (∑ a ∈ idx3, (((((r - a) / 4).choose (u - 1 - (r - a) / 4) : ℕ) % 2 : ℕ) : ℤ)) =
        ((∑ a ∈ idx3, ((r - a) / 4).choose (u - 1 - (r - a) / 4) % 2 : ℕ) : ℤ) := by
      push_cast; rfl
    rw [htot_z]
    exact Int.natCast_modEq_iff.mpr (by unfold Nat.ModEq; omega)
  have hfinal_mod : (connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) : ℤ) ≡
      (2 : ℤ) ^ (t + minVal r) [ZMOD (2 : ℤ) ^ (t + minVal r + 1)] := by
    have hm := int_modEq_mul_left_scale ((2 : ℤ) ^ (t + minVal r)) hsum_odd
    rw [mul_one, ← pow_succ] at hm
    exact hsum_mod.trans hm
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hfinal_mod.symm
  constructor
  · have hz : (2 : ℤ) ^ (t + minVal r) ∣ (connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) : ℤ) := by
      refine ⟨1 + 2 * q, ?_⟩
      rw [pow_succ] at hq
      linarith
    exact_mod_cast hz
  · intro hd
    have hz : (2 : ℤ) ^ (t + minVal r + 1) ∣ (connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) : ℤ) := by
      exact_mod_cast hd
    have hsub := Int.modEq_iff_dvd.mp hfinal_mod
    have h1 : (2 : ℤ) ^ (t + minVal r + 1) ∣ (2 : ℤ) ^ (t + minVal r) := by
      have := dvd_add hsub hz
      simpa using this
    have hlt : (2 : ℤ) ^ (t + minVal r) < (2 : ℤ) ^ (t + minVal r + 1) := by
      rw [pow_succ]; linarith [pow_pos (by decide : (0 : ℤ) < 2) (t + minVal r)]
    have hle := Int.le_of_dvd (pow_pos (by decide) _) h1
    omega

theorem matching_mod12_v2 {r t : ℕ} (hr : 3 ≤ r) (ht : r ≤ t)
    (hr12 : r % 12 ∈ ({2, 4, 5, 6, 8, 9} : Finset ℕ)) :
    2 ^ (t + minVal r) ∣ connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) ∧
    ¬ 2 ^ (t + minVal r + 1) ∣ connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) := by
  simp only [mem_insert, mem_singleton] at hr12
  rcases hr12 with h | h | h | h | h | h
  · have hm : r = 2 * (r / 2) := by omega
    rw [hm] at ht ⊢
    exact even_r_sum_idxA23_v2 (by omega) (by omega) ht
  · have hm : r = 2 * (r / 2) := by omega
    rw [hm] at ht ⊢
    exact even_r_sum_idxA23_v2 (by omega) (by omega) ht
  · have hu : r = 4 * (r / 4) + 1 := by omega
    rw [hu] at ht ⊢
    exact odd_r_mod12_59_sum_idxA23_v2 (by omega) (by omega) ht
  · have hm : r = 2 * (r / 2) := by omega
    rw [hm] at ht ⊢
    exact even_r_sum_idxA23_v2 (by omega) (by omega) ht
  · have hm : r = 2 * (r / 2) := by omega
    rw [hm] at ht ⊢
    exact even_r_sum_idxA23_v2 (by omega) (by omega) ht
  · have hu : r = 4 * (r / 4) + 1 := by omega
    rw [hu] at ht ⊢
    exact odd_r_mod12_59_sum_idxA23_v2 (by omega) (by omega) ht

/-! ### Part 4: Small-`t` reliability bound (`r ≥ 7, t < r`) and exact `r = 4, 5, 6` checks -/

lemma matching_conn_gt_half {r t : ℕ} (hr : 7 ≤ r) (ht : t < r) :
    ¬ IsHalfConnected (joinMatching (⊤ : SimpleGraph (Fin r)) t) := by
  let H : SimpleGraph (Fin r) := ⊤
  let m := H.edgeSet.ncard
  let G := joinMatching H t
  have hG_edges : G.edgeSet.ncard = m + t * (2 * r + 1) := joinMatching_edge_card H t
  let GoodH := {F : SimpleGraph (Fin r) | F ≤ H ∧ F.Connected}
  let GoodPair := {S : Finset (Fin r) × Finset (Fin r) × Bool //
    (S.2.2 = false → S.1.Nonempty ∧ S.2.1.Nonempty) ∧
    (S.2.2 = true → (S.1 ∪ S.2.1).Nonempty)}
  let mkFans (g : Fin t → GoodPair) : Fans r (2 * t) := fun j =>
    if j.val % 2 = 0 then (g ⟨j.val / 2, by omega⟩).val.1
    else (g ⟨j.val / 2, by omega⟩).val.2.1
  let mkEdges (g : Fin t → GoodPair) : Finset (Fin t) :=
    univ.filter (fun i : Fin t => (g i).val.2.2 = true)
  let mkG (F : SimpleGraph (Fin r)) (g : Fin t → GoodPair) : SimpleGraph (Fin (r + 2 * t)) :=
    Stars.attach F (mkFans g) ⊔ links (matchL r t) (matchR r t) (mkEdges g)
  have hgood_inj : Function.Injective (fun p : SimpleGraph (Fin r) × (Fin t → GoodPair) => mkG p.1 p.2) := by
    rintro ⟨F1, g1⟩ ⟨F2, g2⟩ he
    have hF : F1 = F2 := by
      ext x y
      have h_adj := congrArg (fun M : SimpleGraph (Fin (r + 2 * t)) =>
        M.Adj (old r (2 * t) x) (old r (2 * t) y)) he
      have hadj (F : SimpleGraph (Fin r)) (g : Fin t → GoodPair) :
          (mkG F g).Adj (old r (2 * t) x) (old r (2 * t) y) ↔ F.Adj x y := by
        constructor
        · rintro ((h | h) | h)
          · exact SimpleGraph.map_adj_apply.mp h
          · obtain ⟨z, _, h1 | h1⟩ := at_link h <;> exact (apart _ _ h1.2).elim
          · obtain ⟨i, _, h1 | h1⟩ := at_link h
            · exact (matchR_ne_old i y h1.2.symm).elim
            · exact (matchR_ne_old i x h1.2.symm).elim
        · exact fun h => Or.inl (Or.inl (SimpleGraph.map_adj_apply.mpr h))
      simpa only [hadj] using h_adj.to_iff
    have hg : g1 = g2 := by
      funext i
      apply Subtype.ext
      ext1
      · ext x
        have h_adj := congrArg (fun M : SimpleGraph (Fin (r + 2 * t)) =>
          M.Adj (matchL r t i) (old r (2 * t) x)) he
        have hadj (F : SimpleGraph (Fin r)) (g : Fin t → GoodPair) :
            (mkG F g).Adj (matchL r t i) (old r (2 * t) x) ↔ x ∈ (g i).val.1 := by
          constructor
          · rintro ((h | h) | h)
            · obtain ⟨a, b, _, h1, _⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
              exact (matchL_ne_old i a h1.symm).elim
            · obtain ⟨z, hz, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ := at_link h
              · exact (matchL_ne_old i z.2 h1).elim
              · have hz1 : z.1 = ⟨2 * i.val, by omega⟩ := (tip r (2 * t)).injective h2.symm
                have hz2 : z.2 = x := (old r (2 * t)).injective h1.symm
                have hmem := (mem_sigma.mp hz).2
                rw [hz1, hz2] at hmem
                simpa [mkFans, Nat.mul_mod_right, show 2 * i.val / 2 = i.val by omega] using hmem
            · obtain ⟨j, _, ⟨_, h2⟩ | ⟨h1, _⟩⟩ := at_link h
              · exact (matchR_ne_old j x h2.symm).elim
              · exact (matchL_ne_old j x h1.symm).elim
          · intro hx
            let z : Σ _ : Fin (2 * t), Fin r := ⟨⟨2 * i.val, by omega⟩, x⟩
            have hz : z ∈ univ.sigma (mkFans g) :=
              mem_sigma.mpr ⟨mem_univ _, by
                dsimp only [z, mkFans]
                simp only [Nat.mul_mod_right, ↓reduceIte]
                have hdiv : (⟨2 * i.val / 2, by omega⟩ : Fin t) = i := Fin.ext (by dsimp only; omega)
                rwa [hdiv]⟩
            exact Or.inl (Or.inr (present (u := base) (v := apex) (S := univ.sigma (mkFans g)) (i := z)
              hz (apart x ⟨2 * i.val, by omega⟩)).symm)
        simpa only [hadj] using h_adj.to_iff
      · ext1
        · ext x
          have h_adj := congrArg (fun M : SimpleGraph (Fin (r + 2 * t)) =>
            M.Adj (matchR r t i) (old r (2 * t) x)) he
          have hadj (F : SimpleGraph (Fin r)) (g : Fin t → GoodPair) :
              (mkG F g).Adj (matchR r t i) (old r (2 * t) x) ↔ x ∈ (g i).val.2.1 := by
            constructor
            · rintro ((h | h) | h)
              · obtain ⟨a, b, _, h1, _⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
                exact (matchR_ne_old i a h1.symm).elim
              · obtain ⟨z, hz, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ := at_link h
                · exact (matchR_ne_old i z.2 h1).elim
                · have hz1 : z.1 = ⟨2 * i.val + 1, by omega⟩ := (tip r (2 * t)).injective h2.symm
                  have hz2 : z.2 = x := (old r (2 * t)).injective h1.symm
                  have hmem := (mem_sigma.mp hz).2
                  rw [hz1, hz2] at hmem
                  simpa [mkFans, show (2 * i.val + 1) % 2 = 1 by omega,
                    show (2 * i.val + 1) / 2 = i.val by omega] using hmem
              · obtain ⟨j, _, ⟨_, h2⟩ | ⟨h1, _⟩⟩ := at_link h
                · exact (matchR_ne_old j x h2.symm).elim
                · exact (matchL_ne_old j x h1.symm).elim
            · intro hx
              let z : Σ _ : Fin (2 * t), Fin r := ⟨⟨2 * i.val + 1, by omega⟩, x⟩
              have hz : z ∈ univ.sigma (mkFans g) :=
                mem_sigma.mpr ⟨mem_univ _, by
                  dsimp only [z, mkFans]
                  simp only [show (2 * i.val + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]
                  have hdiv : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin t) = i := Fin.ext (by dsimp only; omega)
                  rwa [hdiv]⟩
              exact Or.inl (Or.inr (present (u := base) (v := apex) (S := univ.sigma (mkFans g)) (i := z)
                hz (apart x ⟨2 * i.val + 1, by omega⟩)).symm)
          simpa only [hadj] using h_adj.to_iff
        · have h_adj := congrArg (fun M : SimpleGraph (Fin (r + 2 * t)) =>
            M.Adj (matchL r t i) (matchR r t i)) he
          have hadj (F : SimpleGraph (Fin r)) (g : Fin t → GoodPair) :
              (mkG F g).Adj (matchL r t i) (matchR r t i) ↔ (g i).val.2.2 = true := by
            constructor
            · rintro ((h | h) | h)
              · obtain ⟨a, _, _, h1, _⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
                exact (matchL_ne_old i a h1.symm).elim
              · obtain ⟨z, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ := at_link h
                · exact (matchL_ne_old i z.2 h1).elim
                · exact (matchR_ne_old i z.2 h1).elim
              · obtain ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := at_link h
                · have hij : i = j := (matchFresh H t).separate i j h1 h2
                  subst hij; exact (mem_filter.mp hj).2
                · exact ((matchFresh H t).noFlip j i h1.symm h2.symm).elim
            · intro ht_eq
              exact Or.inr (present (mem_filter.mpr ⟨mem_univ i, ht_eq⟩) ((matchFresh H t).distinct i))
          have hiff := hadj F1 g1 |>.symm.trans (h_adj.to_iff.trans (hadj F2 g2))
          cases h1 : (g1 i).val.2.2 <;> cases h2 : (g2 i).val.2.2 <;> simp_all
    exact Prod.ext hF hg
  have hgood_le : GoodH.ncard * (Fintype.card GoodPair) ^ t ≤ connectingCount G := by
    have hcard_fn : Fintype.card (Fin t → GoodPair) = (Fintype.card GoodPair) ^ t := by
      rw [Fintype.card_fun, Fintype.card_fin]
    rw [← hcard_fn, ← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← Set.ncard_prod]
    unfold connectingCount
    refine Set.ncard_le_ncard_of_injOn (fun p => mkG p.1 p.2) ?_ (fun _ _ _ _ h => hgood_inj h)
      (Set.toFinite _)
    rintro ⟨F, g⟩ ⟨⟨hFH, hFconn⟩, _⟩
    refine ⟨?_, ?_⟩
    · intro u v huv
      rcases huv with (h | h) | h
      · obtain ⟨x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
        exact Or.inl (Or.inl (SimpleGraph.map_adj_apply.mpr (hFH hxy)))
      · obtain ⟨z, hz, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := at_link h
        · exact Or.inl (Or.inr (present (mem_sigma.mpr ⟨mem_univ z.1, mem_univ z.2⟩) (apart z.2 z.1)))
        · exact Or.inl (Or.inr (present (mem_sigma.mpr ⟨mem_univ z.1, mem_univ z.2⟩) (apart z.2 z.1)).symm)
      · obtain ⟨i, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := at_link h
        · exact Or.inr (present (mem_univ i) ((matchFresh H t).distinct i))
        · exact Or.inr (present (mem_univ i) ((matchFresh H t).distinct i)).symm
    · rw [connected_iff_exists_forall_reachable]
      refine ⟨old r (2 * t) ⟨0, by omega⟩, fun u => ?_⟩
      obtain ⟨x | j, rfl⟩ := (finSumFinEquiv (m := r) (n := 2 * t)).surjective u
      · exact (Join.reach_map (old r (2 * t)) (hFconn ⟨0, by omega⟩ x)).mono (le_trans le_sup_left le_sup_left)
      · let i : Fin t := ⟨j.val / 2, by omega⟩
        have reach_old : ∀ y : Fin r, (mkG F g).Reachable (old r (2 * t) ⟨0, by omega⟩) (old r (2 * t) y) :=
          fun y => (Join.reach_map (old r (2 * t)) (hFconn ⟨0, by omega⟩ y)).mono (le_trans le_sup_left le_sup_left)
        have hL_adj : ∀ y ∈ (g i).val.1, (mkG F g).Adj (matchL r t i) (old r (2 * t) y) := by
          intro y hy
          let z : Σ _ : Fin (2 * t), Fin r := ⟨⟨2 * i.val, by omega⟩, y⟩
          have hz : z ∈ univ.sigma (mkFans g) :=
            mem_sigma.mpr ⟨mem_univ _, by
              dsimp only [z, mkFans]
              simp only [Nat.mul_mod_right, ↓reduceIte]
              have hdiv : (⟨2 * i.val / 2, by omega⟩ : Fin t) = i := Fin.ext (by dsimp only; omega)
              rwa [hdiv]⟩
          exact Or.inl (Or.inr (present (u := base) (v := apex) (S := univ.sigma (mkFans g)) (i := z)
            hz (apart y ⟨2 * i.val, by omega⟩)).symm)
        have hR_adj : ∀ y ∈ (g i).val.2.1, (mkG F g).Adj (matchR r t i) (old r (2 * t) y) := by
          intro y hy
          let z : Σ _ : Fin (2 * t), Fin r := ⟨⟨2 * i.val + 1, by omega⟩, y⟩
          have hz : z ∈ univ.sigma (mkFans g) :=
            mem_sigma.mpr ⟨mem_univ _, by
              dsimp only [z, mkFans]
              simp only [show (2 * i.val + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]
              have hdiv : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin t) = i := Fin.ext (by dsimp only; omega)
              rwa [hdiv]⟩
          exact Or.inl (Or.inr (present (u := base) (v := apex) (S := univ.sigma (mkFans g)) (i := z)
            hz (apart y ⟨2 * i.val + 1, by omega⟩)).symm)
        change (mkG F g).Reachable (old r (2 * t) ⟨0, by omega⟩) (tip r (2 * t) j)
        cases hbool : (g i).val.2.2
        · have ⟨hne1, hne2⟩ := (g i).property.1 hbool
          by_cases hj0 : j.val % 2 = 0
          · have htip : tip r (2 * t) j = matchL r t i := congrArg (tip r (2 * t)) (Fin.ext (by dsimp [i]; omega))
            obtain ⟨y, hy⟩ := hne1
            rw [htip]
            exact (reach_old y).trans (hL_adj y hy).symm.reachable
          · have htip : tip r (2 * t) j = matchR r t i := congrArg (tip r (2 * t)) (Fin.ext (by dsimp [i]; omega))
            obtain ⟨y, hy⟩ := hne2
            rw [htip]
            exact (reach_old y).trans (hR_adj y hy).symm.reachable
        · have hne12 := (g i).property.2 hbool
          have hLR : (mkG F g).Adj (matchL r t i) (matchR r t i) :=
            Or.inr (present (mem_filter.mpr ⟨mem_univ i, hbool⟩) ((matchFresh H t).distinct i))
          obtain ⟨y, hy⟩ := hne12
          rcases mem_union.mp hy with hy1 | hy2
          · have rL : (mkG F g).Reachable (old r (2 * t) ⟨0, by omega⟩) (matchL r t i) :=
              (reach_old y).trans (hL_adj y hy1).symm.reachable
            by_cases hj0 : j.val % 2 = 0
            · have htip : tip r (2 * t) j = matchL r t i := congrArg (tip r (2 * t)) (Fin.ext (by dsimp [i]; omega))
              rwa [htip]
            · have htip : tip r (2 * t) j = matchR r t i := congrArg (tip r (2 * t)) (Fin.ext (by dsimp [i]; omega))
              rw [htip]; exact rL.trans hLR.reachable
          · have rR : (mkG F g).Reachable (old r (2 * t) ⟨0, by omega⟩) (matchR r t i) :=
              (reach_old y).trans (hR_adj y hy2).symm.reachable
            by_cases hj0 : j.val % 2 = 0
            · have htip : tip r (2 * t) j = matchL r t i := congrArg (tip r (2 * t)) (Fin.ext (by dsimp [i]; omega))
              rw [htip]; exact rR.trans hLR.symm.reachable
            · have htip : tip r (2 * t) j = matchR r t i := congrArg (tip r (2 * t)) (Fin.ext (by dsimp [i]; omega))
              rwa [htip]
  have hGoodPair_card : Fintype.card GoodPair = 2 ^ (r + 1) * (2 ^ r - 1) := by
    let P (S : Finset (Fin r) × Finset (Fin r) × Bool) : Prop :=
      (S.2.2 = false → S.1.Nonempty ∧ S.2.1.Nonempty) ∧
      (S.2.2 = true → (S.1 ∪ S.2.1).Nonempty)
    have hcard_tot : Fintype.card (Finset (Fin r) × Finset (Fin r) × Bool) = 2 ^ (2 * r + 1) := by
      simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, Fintype.card_bool]
      rw [← mul_assoc, ← pow_add, ← pow_succ]
      congr 1; omega
    have hbad_eq : Fintype.card {S : Finset (Fin r) × Finset (Fin r) × Bool // ¬ P S} = 2 ^ (r + 1) := by
      let Bad1 := ({∅} : Finset (Finset (Fin r))) ×ˢ (univ : Finset (Finset (Fin r))) ×ˢ ({false} : Finset Bool)
      let Bad2 := (univ : Finset (Finset (Fin r))) ×ˢ ({∅} : Finset (Finset (Fin r))) ×ˢ ({false} : Finset Bool)
      let Bad3 := ({∅} : Finset (Finset (Fin r))) ×ˢ ({∅} : Finset (Finset (Fin r))) ×ˢ ({true} : Finset Bool)
      let BadSet := (Bad1 ∪ Bad2) ∪ Bad3
      have hsub_eq : univ.filter (fun S : Finset (Fin r) × Finset (Fin r) × Bool => ¬ P S) = BadSet := by
        ext ⟨A, B, b⟩
        simp only [mem_filter, mem_univ, true_and, mem_union, mem_product, mem_singleton,
          BadSet, Bad1, Bad2, Bad3, P]
        cases b <;> simp [Finset.nonempty_iff_ne_empty, Finset.union_eq_empty]
        tauto
      have hcard_bad : BadSet.card = 2 ^ (r + 1) := by
        have h1 : Bad1.card = 2 ^ r := by simp [Bad1]
        have h2 : Bad2.card = 2 ^ r := by simp [Bad2]
        have h3 : Bad3.card = 1 := by simp [Bad3]
        have h12 : (Bad1 ∩ Bad2).card = 1 := by
          have heq : Bad1 ∩ Bad2 =
              ({∅} : Finset (Finset (Fin r))) ×ˢ ({∅} : Finset (Finset (Fin r))) ×ˢ ({false} : Finset Bool) := by
            ext ⟨A, B, b⟩
            simp only [Bad1, Bad2, mem_inter, mem_product, mem_singleton, mem_univ, true_and]
            tauto
          rw [heq]; simp
        have hdisj : Disjoint (Bad1 ∪ Bad2) Bad3 := by
          rw [Finset.disjoint_left]
          intro ⟨A, B, b⟩ h12' h3'
          have hb : b = true := (mem_singleton.mp (mem_product.mp (mem_product.mp h3').2).2)
          rcases mem_union.mp h12' with h1' | h2'
          · have hb' := mem_singleton.mp (mem_product.mp (mem_product.mp h1').2).2; simp_all
          · have hb' := mem_singleton.mp (mem_product.mp (mem_product.mp h2').2).2; simp_all
        have h12_card := Finset.card_union_add_card_inter Bad1 Bad2
        rw [Finset.card_union_of_disjoint hdisj]
        rw [h1, h2, h12] at h12_card
        rw [h3, pow_succ']
        omega
      rw [Fintype.card_subtype, hsub_eq, hcard_bad]
    have hcomp := Fintype.card_subtype_compl P
    have hle : Fintype.card {S // P S} ≤ Fintype.card (Finset (Fin r) × Finset (Fin r) × Bool) :=
      Fintype.card_subtype_le P
    change Fintype.card GoodPair ≤ _ at hle
    change Fintype.card {S // ¬ P S} = _ - Fintype.card GoodPair at hcomp
    rw [hcard_tot] at hle hcomp
    rw [hbad_eq] at hcomp
    have hsplit : 2 ^ (2 * r + 1) = 2 ^ (r + 1) * 2 ^ r := by
      rw [← pow_add]; congr 1; omega
    have hp := Nat.two_pow_pos r
    have hgp : Fintype.card GoodPair = 2 ^ (2 * r + 1) - 2 ^ (r + 1) := by omega
    rw [hgp, hsplit, ← Nat.mul_sub_one]
  have hT_bound : 3 * 2 ^ (t * r) ≤ 4 * (2 ^ r - 1) ^ t := by
    have hstep : ∀ k : ℕ, (2 ^ r) ^ k ≤ (2 ^ r - 1) ^ k + k * (2 ^ r) ^ (k - 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        cases k with
        | zero => have hp := Nat.two_pow_pos r; simp; omega
        | succ k =>
          have hp := Nat.two_pow_pos r
          have hsub_add : (2 ^ r - 1) + 1 = 2 ^ r := Nat.sub_add_cancel hp
          have hmul : (2 ^ r - 1) * ((k + 1) * (2 ^ r) ^ k) ≤ (k + 1) * (2 ^ r) ^ (k + 1) := by
            calc (2 ^ r - 1) * ((k + 1) * (2 ^ r) ^ k)
                ≤ 2 ^ r * ((k + 1) * (2 ^ r) ^ k) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
              _ = (k + 1) * (2 ^ r) ^ (k + 1) := by rw [pow_succ']; ring
          have ih' : (2 ^ r) ^ (k + 1) ≤ (2 ^ r - 1) ^ (k + 1) + (k + 1) * (2 ^ r) ^ k := by
            simpa only [Nat.add_sub_cancel] using ih
          calc
            (2 ^ r) ^ (k + 2)
              = 2 ^ r * (2 ^ r) ^ (k + 1) := by rw [pow_succ']
            _ = (2 ^ r - 1) * (2 ^ r) ^ (k + 1) + (2 ^ r) ^ (k + 1) := by
                conv_lhs => rw [← hsub_add, add_mul, one_mul, hsub_add]
            _ ≤ (2 ^ r - 1) * ((2 ^ r - 1) ^ (k + 1) + (k + 1) * (2 ^ r) ^ k) +
                (2 ^ r) ^ (k + 1) := Nat.add_le_add_right (Nat.mul_le_mul_left _ ih') _
            _ = (2 ^ r - 1) ^ (k + 2) + (2 ^ r - 1) * ((k + 1) * (2 ^ r) ^ k) +
                (2 ^ r) ^ (k + 1) := by rw [mul_add, ← pow_succ']
            _ ≤ (2 ^ r - 1) ^ (k + 2) + (k + 1) * (2 ^ r) ^ (k + 1) +
                (2 ^ r) ^ (k + 1) := Nat.add_le_add_right (Nat.add_le_add_left hmul _) _
            _ = (2 ^ r - 1) ^ (k + 2) + (k + 2) * (2 ^ r) ^ (k + 1) := by ring
    have h4r : 4 * r ≤ 2 ^ r := by
      clear ht hG_edges G H m GoodH GoodPair mkFans mkEdges mkG hgood_inj hgood_le hGoodPair_card hstep
      induction r with
      | zero => omega
      | succ r ih =>
        by_cases h7 : r < 7
        · have : r + 1 = 7 := by omega
          rw [this]; decide
        · have := ih (by omega); rw [pow_succ']; omega
    cases t with
    | zero => simp
    | succ t =>
      have hber : 2 ^ ((t + 1) * r) ≤ (2 ^ r - 1) ^ (t + 1) + (t + 1) * 2 ^ (t * r) := by
        have hs := hstep (t + 1)
        simpa only [Nat.add_sub_cancel, ← pow_mul, mul_comm r (t + 1), mul_comm r t] using hs
      have hk_mul : 4 * ((t + 1) * 2 ^ (t * r)) ≤ 2 ^ ((t + 1) * r) := by
        calc
          4 * ((t + 1) * 2 ^ (t * r)) = (4 * (t + 1)) * 2 ^ (t * r) := by ring
          _ ≤ 2 ^ r * 2 ^ (t * r) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ ((t + 1) * r) := by rw [← pow_add, show r + t * r = (t + 1) * r by ring]
      omega
  have hH_bound : 3 * 2 ^ m ≤ 4 * GoodH.ncard := by
    have hm_eq : m = r * (r - 1) / 2 := top_edge_card r
    rw [hm_eq]; exact clique_conn_three_fourths hr
  intro hc
  have h16 : 9 * 2 ^ (m + t * (2 * r + 1)) ≤ 16 * connectingCount G := by
    have hpow_split : 2 ^ (t * (2 * r + 1)) = 2 ^ (t * (r + 1)) * 2 ^ (t * r) := by
      rw [← pow_add]; congr 1; ring
    calc
      9 * 2 ^ (m + t * (2 * r + 1))
          = (3 * 2 ^ m) * (2 ^ (t * (r + 1)) * (3 * 2 ^ (t * r))) := by
            rw [pow_add, hpow_split]; ring
      _ ≤ (4 * GoodH.ncard) * (2 ^ (t * (r + 1)) * (4 * (2 ^ r - 1) ^ t)) :=
            Nat.mul_le_mul hH_bound (Nat.mul_le_mul_left _ hT_bound)
      _ = 16 * (GoodH.ncard * (2 ^ (r + 1) * (2 ^ r - 1)) ^ t) := by
            rw [mul_pow, ← pow_mul, mul_comm (r + 1) t]; ring
      _ = 16 * (GoodH.ncard * (Fintype.card GoodPair) ^ t) := by rw [hGoodPair_card]
      _ ≤ 16 * connectingCount G := Nat.mul_le_mul_left 16 hgood_le
  have heq : 16 * connectingCount G = 8 * 2 ^ (m + t * (2 * r + 1)) := by
    have h2 : 2 * connectingCount G = 2 ^ (m + t * (2 * r + 1)) := by
      unfold IsHalfConnected at hc; rwa [hG_edges] at hc
    omega
  have hpos := Nat.two_pow_pos (m + t * (2 * r + 1))
  omega

private lemma k4_matching_count (t : ℕ) :
    (connectingCount (joinMatching (⊤ : SimpleGraph (Fin 4)) t) : ℤ) =
    -6 * 28 ^ t + 24 * 46 ^ t - 12 * 66 ^ t - 32 * 130 ^ t + 64 * 480 ^ t := by
  rw [connectingCount_joinMatching_eq_sum_shapes (by decide : 1 ≤ 4)]
  let s1 : Multiset ℕ := {4}
  let s2 : Multiset ℕ := {3, 1}
  let s3 : Multiset ℕ := {2, 2}
  let s4 : Multiset ℕ := {2, 1, 1}
  let s5 : Multiset ℕ := {1, 1, 1, 1}
  let allS : Finset (Multiset ℕ) := {s1, s2, s3, s4, s5}
  have hsub : shapes 4 ⊆ allS := by
    intro lam hlam
    have ⟨hsum, hpos⟩ := mem_shapes_iff.mp hlam
    have hle4 : ∀ x ∈ lam, x ≤ 4 := fun x hx => (Multiset.le_sum_of_mem hx).trans (le_of_eq hsum)
    let c1 := lam.count 1; let c2 := lam.count 2; let c3 := lam.count 3; let c4 := lam.count 4
    have hrep : lam = Multiset.replicate c4 4 + Multiset.replicate c3 3 +
        Multiset.replicate c2 2 + Multiset.replicate c1 1 := by
      ext x; simp only [Multiset.count_add, Multiset.count_replicate]
      by_cases h1 : x = 1; · subst h1; simp [c1]
      by_cases h2 : x = 2; · subst h2; simp [c2]
      by_cases h3 : x = 3; · subst h3; simp [c3]
      by_cases h4 : x = 4; · subst h4; simp [c4]
      simp only [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, ↓reduceIte, add_zero]
      by_contra hne
      have hx := Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)
      have := hpos x hx; have := hle4 x hx; omega
    have hcs : 4 * c4 + 3 * c3 + 2 * c2 + c1 = 4 := by
      have hs := congrArg Multiset.sum hrep
      simp only [hsum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      omega
    have hfinish : lam = s1 ∨ lam = s2 ∨ lam = s3 ∨ lam = s4 ∨ lam = s5 := by
      rcases (show c4 = 0 ∨ c4 = 1 by omega) with h4 | h4
      · rcases (show c3 = 0 ∨ c3 = 1 by omega) with h3 | h3
        · rcases (show c2 = 0 ∨ c2 = 1 ∨ c2 = 2 by omega) with h2 | h2 | h2
          · have h1 : c1 = 4 := by omega
            right; right; right; right; rw [hrep, h4, h3, h2, h1]; rfl
          · have h1 : c1 = 2 := by omega
            right; right; right; left; rw [hrep, h4, h3, h2, h1]; rfl
          · have h1 : c1 = 0 := by omega
            right; right; left; rw [hrep, h4, h3, h2, h1]; rfl
        · have h2 : c2 = 0 := by omega
          have h1 : c1 = 1 := by omega
          right; left; rw [hrep, h4, h3, h2, h1]; rfl
      · have h3 : c3 = 0 := by omega
        have h2 : c2 = 0 := by omega
        have h1 : c1 = 0 := by omega
        left; rw [hrep, h4, h3, h2, h1]; rfl
    simp only [allS, mem_insert, mem_singleton]
    exact hfinish
  have hall_sub : allS ⊆ shapes 4 := by
    intro lam hlam
    simp only [allS, mem_insert, mem_singleton] at hlam
    rcases hlam with rfl | rfl | rfl | rfl | rfl <;>
      exact mem_shapes_iff.mpr ⟨by simp [s1, s2, s3, s4, s5], by simp [s1, s2, s3, s4, s5]⟩
  have heq : shapes 4 = allS := Subset.antisymm hsub hall_sub
  have hsc (lam : Multiset ℕ) (hs : lam.sum = 4) (hp : ∀ x ∈ lam, 0 < x) (d : ℕ)
      (hd_eq : shapeDenom lam = d) : shapeCount 4 lam = 24 / d := by
    have hm := shapeCount_mul_denom lam hs hp
    rw [hd_eq] at hm
    have hd : d ≠ 0 := fun h0 => by rw [h0, mul_zero] at hm; exact Nat.factorial_ne_zero 4 hm.symm
    rw [show (4 : ℕ).factorial = 24 by decide] at hm
    exact (Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hd) hm.symm).symm
  have hsd1 : shapeDenom s1 = 24 := by unfold shapeDenom s1; simp [Nat.factorial]
  have hsd2 : shapeDenom s2 = 6 := by unfold shapeDenom s2; simp [Nat.factorial]
  have hsd3 : shapeDenom s3 = 8 := by unfold shapeDenom s3; simp [Nat.factorial]
  have hsd4 : shapeDenom s4 = 4 := by unfold shapeDenom s4; simp [Nat.factorial]
  have hsd5 : shapeDenom s5 = 24 := by unfold shapeDenom s5; simp [Nat.factorial]
  have hc1 : shapeCount 4 s1 = 1 := hsc s1 (by simp [s1]) (by simp [s1]) 24 hsd1
  have hc2 : shapeCount 4 s2 = 4 := hsc s2 (by simp [s2]) (by simp [s2]) 6 hsd2
  have hc3 : shapeCount 4 s3 = 3 := hsc s3 (by simp [s3]) (by simp [s3]) 8 hsd3
  have hc4 : shapeCount 4 s4 = 6 := hsc s4 (by simp [s4]) (by simp [s4]) 4 hsd4
  have hc5 : shapeCount 4 s5 = 1 := hsc s5 (by simp [s5]) (by simp [s5]) 24 hsd5
  rw [heq]
  dsimp only [allS]
  have hmne : ∀ a b : Multiset ℕ,
      (a.card, a.count 1, a.count 2) ≠ (b.card, b.count 1, b.count 2) → a ≠ b :=
    fun a b h he => h (by rw [he])
  rw [sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h <;> exact hmne _ _ (by simp [s1, s2, s3, s4, s5]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h <;> exact hmne _ _ (by simp [s2, s3, s4, s5]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h <;> exact hmne _ _ (by simp [s3, s4, s5]) h),
    sum_insert (by intro h; simp only [mem_singleton] at h; exact hmne _ _ (by simp [s4, s5]) h),
    sum_singleton]
  unfold shapeTermK2 shapeCoeff shapeWeightK2 shapeWeight shapeWeight2
  rw [hc1, hc2, hc3, hc4, hc5]
  norm_num [s1, s2, s3, s4, s5, Nat.factorial]
  ring

private lemma k5_matching_count (t : ℕ) :
    (connectingCount (joinMatching (⊤ : SimpleGraph (Fin 5)) t) : ℤ) =
    24 * 40 ^ t - 120 * 60 ^ t + 120 * 82 ^ t + 160 * 150 ^ t -
      160 * 178 ^ t - 320 * 514 ^ t + 1024 * 1984 ^ t := by
  rw [connectingCount_joinMatching_eq_sum_shapes (by decide : 1 ≤ 5)]
  let s1 : Multiset ℕ := {5}
  let s2 : Multiset ℕ := {4, 1}
  let s3 : Multiset ℕ := {3, 2}
  let s4 : Multiset ℕ := {3, 1, 1}
  let s5 : Multiset ℕ := {2, 2, 1}
  let s6 : Multiset ℕ := {2, 1, 1, 1}
  let s7 : Multiset ℕ := {1, 1, 1, 1, 1}
  let allS : Finset (Multiset ℕ) := {s1, s2, s3, s4, s5, s6, s7}
  have hsub : shapes 5 ⊆ allS := by
    intro lam hlam
    have ⟨hsum, hpos⟩ := mem_shapes_iff.mp hlam
    have hle5 : ∀ x ∈ lam, x ≤ 5 := fun x hx => (Multiset.le_sum_of_mem hx).trans (le_of_eq hsum)
    let c1 := lam.count 1; let c2 := lam.count 2; let c3 := lam.count 3
    let c4 := lam.count 4; let c5 := lam.count 5
    have hrep : lam = Multiset.replicate c5 5 + Multiset.replicate c4 4 + Multiset.replicate c3 3 +
        Multiset.replicate c2 2 + Multiset.replicate c1 1 := by
      ext x; simp only [Multiset.count_add, Multiset.count_replicate]
      by_cases h1 : x = 1; · subst h1; simp [c1]
      by_cases h2 : x = 2; · subst h2; simp [c2]
      by_cases h3 : x = 3; · subst h3; simp [c3]
      by_cases h4 : x = 4; · subst h4; simp [c4]
      by_cases h5 : x = 5; · subst h5; simp [c5]
      simp only [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, ↓reduceIte, add_zero]
      by_contra hne
      have hx := Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)
      have := hpos x hx; have := hle5 x hx; omega
    have hcs : 5 * c5 + 4 * c4 + 3 * c3 + 2 * c2 + c1 = 5 := by
      have hs := congrArg Multiset.sum hrep
      simp only [hsum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      omega
    have hfinish : lam = s1 ∨ lam = s2 ∨ lam = s3 ∨ lam = s4 ∨ lam = s5 ∨ lam = s6 ∨ lam = s7 := by
      rcases (show c5 = 0 ∨ c5 = 1 by omega) with h5 | h5
      · rcases (show c4 = 0 ∨ c4 = 1 by omega) with h4 | h4
        · rcases (show c3 = 0 ∨ c3 = 1 by omega) with h3 | h3
          · rcases (show c2 = 0 ∨ c2 = 1 ∨ c2 = 2 by omega) with h2 | h2 | h2
            · have h1 : c1 = 5 := by omega
              right; right; right; right; right; right; rw [hrep, h5, h4, h3, h2, h1]; rfl
            · have h1 : c1 = 3 := by omega
              right; right; right; right; right; left; rw [hrep, h5, h4, h3, h2, h1]; rfl
            · have h1 : c1 = 1 := by omega
              right; right; right; right; left; rw [hrep, h5, h4, h3, h2, h1]; rfl
          · rcases (show c2 = 0 ∨ c2 = 1 by omega) with h2 | h2
            · have h1 : c1 = 2 := by omega
              right; right; right; left; rw [hrep, h5, h4, h3, h2, h1]; rfl
            · have h1 : c1 = 0 := by omega
              right; right; left; rw [hrep, h5, h4, h3, h2, h1]; rfl
        · have h3 : c3 = 0 := by omega
          have h2 : c2 = 0 := by omega
          have h1 : c1 = 1 := by omega
          right; left; rw [hrep, h5, h4, h3, h2, h1]; rfl
      · have h4 : c4 = 0 := by omega
        have h3 : c3 = 0 := by omega
        have h2 : c2 = 0 := by omega
        have h1 : c1 = 0 := by omega
        left; rw [hrep, h5, h4, h3, h2, h1]; rfl
    simp only [allS, mem_insert, mem_singleton]
    exact hfinish
  have hall_sub : allS ⊆ shapes 5 := by
    intro lam hlam
    simp only [allS, mem_insert, mem_singleton] at hlam
    rcases hlam with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact mem_shapes_iff.mpr ⟨by simp [s1, s2, s3, s4, s5, s6, s7], by simp [s1, s2, s3, s4, s5, s6, s7]⟩
  have heq : shapes 5 = allS := Subset.antisymm hsub hall_sub
  have hsc (lam : Multiset ℕ) (hs : lam.sum = 5) (hp : ∀ x ∈ lam, 0 < x) (d : ℕ)
      (hd_eq : shapeDenom lam = d) : shapeCount 5 lam = 120 / d := by
    have hm := shapeCount_mul_denom lam hs hp
    rw [hd_eq] at hm
    have hd : d ≠ 0 := fun h0 => by rw [h0, mul_zero] at hm; exact Nat.factorial_ne_zero 5 hm.symm
    rw [show (5 : ℕ).factorial = 120 by decide] at hm
    exact (Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hd) hm.symm).symm
  have hsd1 : shapeDenom s1 = 120 := by unfold shapeDenom s1; simp [Nat.factorial]
  have hsd2 : shapeDenom s2 = 24 := by unfold shapeDenom s2; simp [Nat.factorial]
  have hsd3 : shapeDenom s3 = 12 := by unfold shapeDenom s3; simp [Nat.factorial]
  have hsd4 : shapeDenom s4 = 12 := by unfold shapeDenom s4; simp [Nat.factorial]
  have hsd5 : shapeDenom s5 = 8 := by unfold shapeDenom s5; simp [Nat.factorial]
  have hsd6 : shapeDenom s6 = 12 := by unfold shapeDenom s6; simp [Nat.factorial]
  have hsd7 : shapeDenom s7 = 120 := by unfold shapeDenom s7; simp [Nat.factorial]
  have hc1 : shapeCount 5 s1 = 1 := hsc s1 (by simp [s1]) (by simp [s1]) 120 hsd1
  have hc2 : shapeCount 5 s2 = 5 := hsc s2 (by simp [s2]) (by simp [s2]) 24 hsd2
  have hc3 : shapeCount 5 s3 = 10 := hsc s3 (by simp [s3]) (by simp [s3]) 12 hsd3
  have hc4 : shapeCount 5 s4 = 10 := hsc s4 (by simp [s4]) (by simp [s4]) 12 hsd4
  have hc5 : shapeCount 5 s5 = 15 := hsc s5 (by simp [s5]) (by simp [s5]) 8 hsd5
  have hc6 : shapeCount 5 s6 = 10 := hsc s6 (by simp [s6]) (by simp [s6]) 12 hsd6
  have hc7 : shapeCount 5 s7 = 1 := hsc s7 (by simp [s7]) (by simp [s7]) 120 hsd7
  rw [heq]
  dsimp only [allS]
  have hmne : ∀ a b : Multiset ℕ,
      (a.card, a.count 1, a.count 2, a.count 3) ≠ (b.card, b.count 1, b.count 2, b.count 3) → a ≠ b :=
    fun a b h he => h (by rw [he])
  rw [sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h | h | h <;> exact hmne _ _ (by simp [s1, s2, s3, s4, s5, s6, s7]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h | h <;> exact hmne _ _ (by simp [s2, s3, s4, s5, s6, s7]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h <;> exact hmne _ _ (by simp [s3, s4, s5, s6, s7]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h <;> exact hmne _ _ (by simp [s4, s5, s6, s7]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h <;> exact hmne _ _ (by simp [s5, s6, s7]) h),
    sum_insert (by intro h; simp only [mem_singleton] at h; exact hmne _ _ (by simp [s6, s7]) h),
    sum_singleton]
  unfold shapeTermK2 shapeCoeff shapeWeightK2 shapeWeight shapeWeight2
  rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  norm_num [s1, s2, s3, s4, s5, s6, s7, Nat.factorial]
  ring

private lemma k6_matching_count (t : ℕ) :
    (connectingCount (joinMatching (⊤ : SimpleGraph (Fin 6)) t) : ℤ) =
    -120 * 54 ^ t + 720 * 76 ^ t - 1080 * 100 ^ t + 240 * 126 ^ t -
      960 * 172 ^ t + 1920 * 202 ^ t - 640 * 322 ^ t + 1920 * 550 ^ t -
      1920 * 594 ^ t - 6144 * 2050 ^ t + 32768 * 8064 ^ t := by
  rw [connectingCount_joinMatching_eq_sum_shapes (by decide : 1 ≤ 6)]
  let s1 : Multiset ℕ := {6}
  let s2 : Multiset ℕ := {5, 1}
  let s3 : Multiset ℕ := {4, 2}
  let s4 : Multiset ℕ := {3, 3}
  let s5 : Multiset ℕ := {4, 1, 1}
  let s6 : Multiset ℕ := {3, 2, 1}
  let s7 : Multiset ℕ := {2, 2, 2}
  let s8 : Multiset ℕ := {3, 1, 1, 1}
  let s9 : Multiset ℕ := {2, 2, 1, 1}
  let s10 : Multiset ℕ := {2, 1, 1, 1, 1}
  let s11 : Multiset ℕ := {1, 1, 1, 1, 1, 1}
  let allS : Finset (Multiset ℕ) := {s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11}
  have hsub : shapes 6 ⊆ allS := by
    intro lam hlam
    have ⟨hsum, hpos⟩ := mem_shapes_iff.mp hlam
    have hle6 : ∀ x ∈ lam, x ≤ 6 := fun x hx => (Multiset.le_sum_of_mem hx).trans (le_of_eq hsum)
    let c1 := lam.count 1; let c2 := lam.count 2; let c3 := lam.count 3
    let c4 := lam.count 4; let c5 := lam.count 5; let c6 := lam.count 6
    have hrep : lam = Multiset.replicate c6 6 + Multiset.replicate c5 5 + Multiset.replicate c4 4 +
        Multiset.replicate c3 3 + Multiset.replicate c2 2 + Multiset.replicate c1 1 := by
      ext x; simp only [Multiset.count_add, Multiset.count_replicate]
      by_cases h1 : x = 1; · subst h1; simp [c1]
      by_cases h2 : x = 2; · subst h2; simp [c2]
      by_cases h3 : x = 3; · subst h3; simp [c3]
      by_cases h4 : x = 4; · subst h4; simp [c4]
      by_cases h5 : x = 5; · subst h5; simp [c5]
      by_cases h6 : x = 6; · subst h6; simp [c6]
      simp only [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6,
        ↓reduceIte, add_zero]
      by_contra hne
      have hx := Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)
      have := hpos x hx; have := hle6 x hx; omega
    have hcs : 6 * c6 + 5 * c5 + 4 * c4 + 3 * c3 + 2 * c2 + c1 = 6 := by
      have hs := congrArg Multiset.sum hrep
      simp only [hsum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      omega
    have hfinish : lam = s1 ∨ lam = s2 ∨ lam = s3 ∨ lam = s4 ∨ lam = s5 ∨
        lam = s6 ∨ lam = s7 ∨ lam = s8 ∨ lam = s9 ∨ lam = s10 ∨ lam = s11 := by
      rcases (show c6 = 0 ∨ c6 = 1 by omega) with h6 | h6
      · rcases (show c5 = 0 ∨ c5 = 1 by omega) with h5 | h5
        · rcases (show c4 = 0 ∨ c4 = 1 by omega) with h4 | h4
          · rcases (show c3 = 0 ∨ c3 = 1 ∨ c3 = 2 by omega) with h3 | h3 | h3
            · rcases (show c2 = 0 ∨ c2 = 1 ∨ c2 = 2 ∨ c2 = 3 by omega) with h2 | h2 | h2 | h2
              · have h1 : c1 = 6 := by omega
                right; right; right; right; right; right; right; right; right; right
                rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
              · have h1 : c1 = 4 := by omega
                right; right; right; right; right; right; right; right; right; left
                rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
              · have h1 : c1 = 2 := by omega
                right; right; right; right; right; right; right; right; left
                rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
              · have h1 : c1 = 0 := by omega
                right; right; right; right; right; right; left
                rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
            · rcases (show c2 = 0 ∨ c2 = 1 by omega) with h2 | h2
              · have h1 : c1 = 3 := by omega
                right; right; right; right; right; right; right; left
                rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
              · have h1 : c1 = 1 := by omega
                right; right; right; right; right; left
                rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
            · have h2 : c2 = 0 := by omega
              have h1 : c1 = 0 := by omega
              right; right; right; left
              rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
          · have h3 : c3 = 0 := by omega
            rcases (show c2 = 0 ∨ c2 = 1 by omega) with h2 | h2
            · have h1 : c1 = 2 := by omega
              right; right; right; right; left
              rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
            · have h1 : c1 = 0 := by omega
              right; right; left
              rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
        · have h4 : c4 = 0 := by omega
          have h3 : c3 = 0 := by omega
          have h2 : c2 = 0 := by omega
          have h1 : c1 = 1 := by omega
          right; left
          rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
      · have h5 : c5 = 0 := by omega
        have h4 : c4 = 0 := by omega
        have h3 : c3 = 0 := by omega
        have h2 : c2 = 0 := by omega
        have h1 : c1 = 0 := by omega
        left
        rw [hrep, h6, h5, h4, h3, h2, h1]; rfl
    simp only [allS, mem_insert, mem_singleton]
    exact hfinish
  have hall_sub : allS ⊆ shapes 6 := by
    intro lam hlam
    simp only [allS, mem_insert, mem_singleton] at hlam
    rcases hlam with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact mem_shapes_iff.mpr ⟨by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11],
        by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]⟩
  have heq : shapes 6 = allS := Subset.antisymm hsub hall_sub
  have hsc (lam : Multiset ℕ) (hs : lam.sum = 6) (hp : ∀ x ∈ lam, 0 < x) (d : ℕ)
      (hd_eq : shapeDenom lam = d) : shapeCount 6 lam = 720 / d := by
    have hm := shapeCount_mul_denom lam hs hp
    rw [hd_eq] at hm
    have hd : d ≠ 0 := fun h0 => by rw [h0, mul_zero] at hm; exact Nat.factorial_ne_zero 6 hm.symm
    rw [show (6 : ℕ).factorial = 720 by decide] at hm
    exact (Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hd) hm.symm).symm
  have hsd1 : shapeDenom s1 = 720 := by unfold shapeDenom s1; simp [Nat.factorial]
  have hsd2 : shapeDenom s2 = 120 := by unfold shapeDenom s2; simp [Nat.factorial]
  have hsd3 : shapeDenom s3 = 48 := by unfold shapeDenom s3; simp [Nat.factorial]
  have hsd4 : shapeDenom s4 = 72 := by unfold shapeDenom s4; simp [Nat.factorial]
  have hsd5 : shapeDenom s5 = 48 := by unfold shapeDenom s5; simp [Nat.factorial]
  have hsd6 : shapeDenom s6 = 12 := by unfold shapeDenom s6; simp [Nat.factorial]
  have hsd7 : shapeDenom s7 = 48 := by unfold shapeDenom s7; simp [Nat.factorial]
  have hsd8 : shapeDenom s8 = 36 := by unfold shapeDenom s8; simp [Nat.factorial]
  have hsd9 : shapeDenom s9 = 16 := by unfold shapeDenom s9; simp [Nat.factorial]
  have hsd10 : shapeDenom s10 = 48 := by unfold shapeDenom s10; simp [Nat.factorial]
  have hsd11 : shapeDenom s11 = 720 := by unfold shapeDenom s11; simp [Nat.factorial]
  have hc1 : shapeCount 6 s1 = 1 := hsc s1 (by simp [s1]) (by simp [s1]) 720 hsd1
  have hc2 : shapeCount 6 s2 = 6 := hsc s2 (by simp [s2]) (by simp [s2]) 120 hsd2
  have hc3 : shapeCount 6 s3 = 15 := hsc s3 (by simp [s3]) (by simp [s3]) 48 hsd3
  have hc4 : shapeCount 6 s4 = 10 := hsc s4 (by simp [s4]) (by simp [s4]) 72 hsd4
  have hc5 : shapeCount 6 s5 = 15 := hsc s5 (by simp [s5]) (by simp [s5]) 48 hsd5
  have hc6 : shapeCount 6 s6 = 60 := hsc s6 (by simp [s6]) (by simp [s6]) 12 hsd6
  have hc7 : shapeCount 6 s7 = 15 := hsc s7 (by simp [s7]) (by simp [s7]) 48 hsd7
  have hc8 : shapeCount 6 s8 = 20 := hsc s8 (by simp [s8]) (by simp [s8]) 36 hsd8
  have hc9 : shapeCount 6 s9 = 45 := hsc s9 (by simp [s9]) (by simp [s9]) 16 hsd9
  have hc10 : shapeCount 6 s10 = 15 := hsc s10 (by simp [s10]) (by simp [s10]) 48 hsd10
  have hc11 : shapeCount 6 s11 = 1 := hsc s11 (by simp [s11]) (by simp [s11]) 720 hsd11
  rw [heq]
  dsimp only [allS]
  have hmne : ∀ a b : Multiset ℕ,
      (a.card, a.count 1, a.count 2, a.count 3) ≠ (b.card, b.count 1, b.count 2, b.count 3) → a ≠ b :=
    fun a b h he => h (by rw [he])
  rw [sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h | h | h | h | h | h | h <;> exact hmne _ _ (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h | h | h | h | h | h <;> exact hmne _ _ (by simp [s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h | h | h | h | h <;> exact hmne _ _ (by simp [s3, s4, s5, s6, s7, s8, s9, s10, s11]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h | h | h | h <;> exact hmne _ _ (by simp [s4, s5, s6, s7, s8, s9, s10, s11]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h | h | h <;> exact hmne _ _ (by simp [s5, s6, s7, s8, s9, s10, s11]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h | h <;> exact hmne _ _ (by simp [s6, s7, s8, s9, s10, s11]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h | h <;> exact hmne _ _ (by simp [s7, s8, s9, s10, s11]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h <;> exact hmne _ _ (by simp [s8, s9, s10, s11]) h),
    sum_insert (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h <;> exact hmne _ _ (by simp [s9, s10, s11]) h),
    sum_insert (by intro h; simp only [mem_singleton] at h; exact hmne _ _ (by simp [s10, s11]) h),
    sum_singleton]
  unfold shapeTermK2 shapeCoeff shapeWeightK2 shapeWeight shapeWeight2
  rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11]
  norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, Nat.factorial]
  ring

private lemma k4_small_not_half {t : ℕ} (ht : t < 4) :
    ¬ IsHalfConnected (joinMatching (⊤ : SimpleGraph (Fin 4)) t) := by
  intro hc
  have hzc : (2 : ℤ) * (connectingCount (joinMatching (⊤ : SimpleGraph (Fin 4)) t) : ℤ) =
      (2 : ℤ) ^ (6 + 9 * t) := by
    have he : (joinMatching (⊤ : SimpleGraph (Fin 4)) t).edgeSet.ncard = 6 + 9 * t := by
      rw [joinMatching_edge_card, top_edge_card]; omega
    unfold IsHalfConnected at hc; rw [he] at hc; exact_mod_cast hc
  rw [k4_matching_count t] at hzc
  have ht4 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases ht4 with rfl | rfl | rfl | rfl <;> norm_num at hzc

private lemma k5_small_not_half {t : ℕ} (ht : t < 5) :
    ¬ IsHalfConnected (joinMatching (⊤ : SimpleGraph (Fin 5)) t) := by
  intro hc
  have hzc : (2 : ℤ) * (connectingCount (joinMatching (⊤ : SimpleGraph (Fin 5)) t) : ℤ) =
      (2 : ℤ) ^ (10 + 11 * t) := by
    have he : (joinMatching (⊤ : SimpleGraph (Fin 5)) t).edgeSet.ncard = 10 + 11 * t := by
      rw [joinMatching_edge_card, top_edge_card]; omega
    unfold IsHalfConnected at hc; rw [he] at hc; exact_mod_cast hc
  rw [k5_matching_count t] at hzc
  have ht5 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases ht5 with rfl | rfl | rfl | rfl | rfl <;> norm_num at hzc

private lemma k6_small_not_half {t : ℕ} (ht : t < 6) :
    ¬ IsHalfConnected (joinMatching (⊤ : SimpleGraph (Fin 6)) t) := by
  intro hc
  have hzc : (2 : ℤ) * (connectingCount (joinMatching (⊤ : SimpleGraph (Fin 6)) t) : ℤ) =
      (2 : ℤ) ^ (15 + 13 * t) := by
    have he : (joinMatching (⊤ : SimpleGraph (Fin 6)) t).edgeSet.ncard = 15 + 13 * t := by
      rw [joinMatching_edge_card, top_edge_card]; omega
    unfold IsHalfConnected at hc; rw [he] at hc; exact_mod_cast hc
  rw [k6_matching_count t] at hzc
  have ht6 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
  rcases ht6 with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hzc

/-- For every `r ≥ 4` with `r % 12 ∈ {2, 4, 5, 6, 8, 9}` and every `t : ℕ`,
the matching-join graph `K_r ∨ (t · K_2)` is not half-connected. -/
theorem matching_mod12_not_half {r t : ℕ} (hr : 4 ≤ r)
    (hr12 : r % 12 ∈ ({2, 4, 5, 6, 8, 9} : Finset ℕ)) :
    ¬ IsHalfConnected (joinMatching (⊤ : SimpleGraph (Fin r)) t) := by
  by_cases ht : r ≤ t
  · intro hc
    have hle_r := minVal_add_one_le_r (by omega : 3 ≤ r)
    have hm : t + minVal r + 2 ≤ (joinMatching (⊤ : SimpleGraph (Fin r)) t).edgeSet.ncard := by
      rw [joinMatching_edge_card, top_edge_card]
      have hkr : 4 ≤ r * (r - 1) / 2 := by
        have : 12 ≤ r * (r - 1) := Nat.mul_le_mul hr (by omega : 3 ≤ r - 1)
        omega
      have htr : t + r ≤ t * (2 * r + 1) := by
        calc t + r ≤ t + t := Nat.add_le_add_left ht t
          _ = t * 2 := by omega
          _ ≤ t * (2 * r + 1) := Nat.mul_le_mul_left t (by omega)
      omega
    have h2 : 2 ^ (t + minVal r + 2) ∣
        2 * connectingCount (joinMatching (⊤ : SimpleGraph (Fin r)) t) := by
      rw [hc]; exact Nat.pow_dvd_pow 2 hm
    rw [show t + minVal r + 2 = (t + minVal r + 1) + 1 by omega, pow_succ',
      Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at h2
    exact (matching_mod12_v2 (by omega) ht hr12).2 h2
  · by_cases hr7 : 7 ≤ r
    · exact matching_conn_gt_half hr7 (by omega)
    · have hr456 : r = 4 ∨ r = 5 ∨ r = 6 := by omega
      rcases hr456 with rfl | rfl | rfl
      · exact k4_small_not_half (by omega)
      · exact k5_small_not_half (by omega)
      · exact k6_small_not_half (by omega)

#print axioms joinMatching_edge_card
#print axioms joinMatching_formula
#print axioms matching_mod12_v2
#print axioms matching_conn_gt_half
#print axioms matching_mod12_not_half
end OMA.S_half_connected_spanning_subgraphs.MatchingJoin
