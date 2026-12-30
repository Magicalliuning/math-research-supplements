import SixEdge
import OddConnected
import SevenEdgeKron
import SevenEdgeWitData
import SevenEdgeCertsG0
import SevenEdgeCertsG1

/-!
# Round 3: Complete Elimination of 7-Edge 5-Player Witnesses (All Odd `n ≥ 5`)

Proves for ALL odd `n = 5 + 2k ≥ 5`:
- `five_eq_seven_classify`: any 5-vertex Hall-free graph with min degree ≥ 2 and 7 edges
  is isomorphic to `G_7_0` (deg `[4,3,3,2,2]`) or `G_7_1` (deg `[3,3,3,3,2]`).
- `peel_eval7_edge`: any non-essential vertex gate (ignoring an incident edge) reduces
  via `BinaryReduction.Sparse.binary` to a `≤ 6`-edge 5-player profile (`SixEdgeFive`).
- `decoding_edge_le`: any decoding edge (`WH → z_e = 1`, `WT → z_e = 0`) peels directly
  to a 3-player subset (`TriMatch.col_tri_pareto` + `OddConnected.equalize_many`).
- `indepH_edge_le` / `indepT_edge_le`: any `H`-independent (or `T`-independent) edge
  freezes to `0` (or `1`), reducing to `≤ 6` edges (`SixEdgeFive`).
- Pure-kernel O(1)-witness dominance over all `36,936 + 13,122 = 50,058` essential
  monotone gate tuples into the 57 Kronecker-certified Pareto orbits (`SevenEdgeCertsG0`,
  `SevenEdgeCertsG1`).
- **`five_liveIn_ge_eight`**: every 5-player witness beating `max groupPairsValues ((n-3)/2)`
  for ANY odd `n = 5 + 2k ≥ 5` satisfies `HallFree p S ∧ min deg ≥ 2 ∧ 8 ≤ (liveIn p S).card`.
- **`seven_five_pair_window_eight`**: tightens the 7-player `5+2` optimal window to
  `8 ≤ (shared d u).card ≤ 10`.
-/

namespace OMA.S_matching_pennies_pairwise_shared_dice.SevenEdge5

open Seven BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdge OddConnected
open SevenEdgeKron SevenEdgeWitData SevenEdgeCertsG0 SevenEdgeCertsG1

noncomputable section

/-! ## 1. Five-Vertex 7-Edge Graph Classification (`G_7_0` and `G_7_1`) -/

def adjG70 (i j : Fin 5) : Bool :=
  let a := min i.val j.val
  let b := max i.val j.val
  (a == 0 && (b == 1 || b == 2 || b == 3 || b == 4)) ||
  (a == 1 && (b == 2 || b == 3)) ||
  (a == 2 && b == 4)

def adjG71 (i j : Fin 5) : Bool :=
  let a := min i.val j.val
  let b := max i.val j.val
  (a == 0 && (b == 1 || b == 2 || b == 3)) ||
  (a == 1 && (b == 2 || b == 3)) ||
  ((a == 2 || a == 3) && b == 4)

def IsG70 {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) (v : Fin 5 → Fin n) : Prop :=
  Function.Injective v ∧ S = Finset.univ.image v ∧
  ∀ i j : Fin 5, Adj p (v i) (v j) ↔ adjG70 i j = true

def IsG71 {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) (v : Fin 5 → Fin n) : Prop :=
  Function.Injective v ∧ S = Finset.univ.image v ∧
  ∀ i j : Fin 5, Adj p (v i) (v j) ↔ adjG71 i j = true

private def pairIdx5 (a b : Fin 5) : ℕ :=
  let x := min a.val b.val
  let y := max a.val b.val
  if x == 0 then y - 1
  else if x == 1 then 4 + (y - 2)
  else if x == 2 then 7 + (y - 3)
  else 9

private def maskEdge (m : ℕ) (i j : Fin 5) : Bool :=
  if i == j then false else m.testBit (pairIdx5 i j)

private def maskPop10 (m : ℕ) : ℕ :=
  (List.range 10).foldl (fun acc k => if m.testBit k then acc + 1 else acc) 0

private def maskMinDeg2 (m : ℕ) : Bool :=
  (List.finRange 5).all fun i =>
    2 ≤ (List.finRange 5).foldl (fun acc j => if maskEdge m i j then acc + 1 else acc) 0

private def maskNoIndep3 (m : ℕ) : Bool :=
  (List.finRange 5).all fun i =>
    (List.finRange 5).all fun j =>
      (List.finRange 5).all fun k =>
        if i.val < j.val && j.val < k.val then
          maskEdge m i j || maskEdge m i k || maskEdge m j k
        else true

private def allPerms5 : List (Fin 5 → Fin 5) :=
  let l := List.finRange 5
  l.flatMap fun a =>
    (l.filter (· != a)).flatMap fun b =>
      (l.filter fun x => x != a && x != b).flatMap fun c =>
        (l.filter fun x => x != a && x != b && x != c).flatMap fun d =>
          (l.filter fun x => x != a && x != b && x != c && x != d).map fun e =>
            fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

private def isIsoTo (m : ℕ) (target : Fin 5 → Fin 5 → Bool) : Bool :=
  allPerms5.any fun σ =>
    (List.finRange 5).all fun i =>
      (List.finRange 5).all fun j =>
        maskEdge m (σ i) (σ j) == target i j

set_option maxRecDepth 4000 in
private lemma classify_1024 :
    (List.range 1024).all (fun m =>
      if maskPop10 m == 7 && maskMinDeg2 m && maskNoIndep3 m then
        isIsoTo m adjG70 || isIsoTo m adjG71
      else true) = true := by decide

private lemma allPerms5_inj :
    allPerms5.all (fun σ =>
      (List.finRange 5).all fun i => (List.finRange 5).all fun j => (σ i == σ j) == (i == j)) = true := by
  decide

private lemma nat_add_eq_or {a b : ℕ} (h : (a &&& b) = 0) : a + b = a ||| b := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · have ha2 : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
      have hdiv : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (·.testBit (k + 1)) h
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_succ] at hk
        rw [Nat.testBit_and, Nat.zero_testBit]
        exact hk
      have hor_div : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro k
        simp [← Nat.testBit_succ, Nat.testBit_or]
      have h0 : (a &&& b).testBit 0 = false := by rw [h]; rfl
      have h0' : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
      rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h0
      rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h0'
      have ha_lt : a % 2 < 2 := Nat.mod_lt a (by decide)
      have hb_lt : b % 2 < 2 := Nat.mod_lt b (by decide)
      have hab_lt : (a ||| b) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hrec := ih (a / 2) ha2 hdiv
      have h1 := Nat.div_add_mod a 2
      have h2 := Nat.div_add_mod b 2
      have h3 := Nat.div_add_mod (a ||| b) 2
      have hmod_sum : a % 2 + b % 2 = (a ||| b) % 2 := by
        revert h0 h0'
        generalize a % 2 = x at ha_lt ⊢
        generalize b % 2 = y at hb_lt ⊢
        generalize (a ||| b) % 2 = z at hab_lt ⊢
        interval_cases x <;> interval_cases y <;> interval_cases z <;> decide
      omega

private lemma pin_eq_ite {n : ℕ} (p : Die n → I) (d : Die n) (b : Bool) (x : Die n) :
    pin p d b x = if x = d then (if b then 1 else 0) else p x := by
  by_cases h : x = d
  · subst x; cases b <;> simp [pin]
  · rw [if_neg h]; exact Function.update_of_ne h _ _

private lemma avg_eq_sum_over_edges {n : ℕ} (E : Finset (Die n)) :
    ∀ (p : Die n → I) (f : Outcome n → ℝ),
      avg p f = ∑ b : E → Bool, (∏ d : E, prob (p d.1) (b d)) *
        avg (fun d => if h : d ∈ E then (if b ⟨d, h⟩ then 1 else 0) else p d) f := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    intro p f
    simp only [Finset.notMem_empty, ↓reduceDIte]
    have huniq : ∀ b : (∅ : Finset (Die n)) → Bool, b = fun x => (Finset.notMem_empty x.1 x.2).elim :=
      fun b => funext fun x => (Finset.notMem_empty x.1 x.2).elim
    rw [Fintype.sum_eq_single (fun x => (Finset.notMem_empty x.1 x.2).elim) (fun b hb => (hb (huniq b)).elim)]
    simp
  | @insert d0 E' hd0 ih =>
    intro p f
    rw [avg_split p d0 f, ih (pin p d0 false) f, ih (pin p d0 true) f]
    let eB : (Bool × (E' → Bool)) ≃ (↥(insert d0 E') → Bool) :=
      { toFun := fun ⟨b0, b'⟩ x =>
          if h : x.1 = d0 then b0
          else b' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
        invFun := fun b => (b ⟨d0, Finset.mem_insert_self d0 E'⟩,
          fun x => b ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
        left_inv := fun ⟨b0, b'⟩ => by
          apply Prod.ext
          · simp
          · funext ⟨x, hx⟩; have hne : x ≠ d0 := fun h => hd0 (h ▸ hx); simp [hne]
        right_inv := fun b => funext fun ⟨x, hx⟩ => by
          dsimp only; split_ifs with h
          · subst x; rfl
          · rfl }
    rw [← Equiv.sum_comp eB, Fintype.sum_prod_type, Fintype.sum_bool]
    have hside (b0 : Bool) :
        prob (p d0) b0 * ∑ b' : E' → Bool, (∏ d : E', prob (pin p d0 b0 d.1) (b' d)) *
          avg (fun d => if h : d ∈ E' then (if b' ⟨d, h⟩ then 1 else 0) else pin p d0 b0 d) f =
        ∑ b' : E' → Bool, (∏ d : ↥(insert d0 E'), prob (p d.1) (eB (b0, b') d)) *
          avg (fun d => if h : d ∈ insert d0 E' then (if eB (b0, b') ⟨d, h⟩ then 1 else 0) else p d) f := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b' _
      have hprod : ∏ d : ↥(insert d0 E'), prob (p d.1) (eB (b0, b') d) =
          prob (p d0) b0 * ∏ d : E', prob (pin p d0 b0 d.1) (b' d) := by
        let eOpt : Option E' ≃ ↥(insert d0 E') :=
          { toFun := fun o => match o with
              | none => ⟨d0, Finset.mem_insert_self d0 E'⟩
              | some x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
            invFun := fun d => if h : d.1 = d0 then none else some ⟨d.1, (Finset.mem_insert.mp d.2).resolve_left h⟩
            left_inv := fun o => by
              cases o with
              | none => simp
              | some x =>
                have hne : x.1 ≠ d0 := fun h => hd0 (h ▸ x.2)
                simp [hne]
            right_inv := fun ⟨d, hd⟩ => by
              by_cases h : d = d0
              · subst d; simp
              · simp [h] }
        rw [← Equiv.prod_comp eOpt, Fintype.prod_option]
        congr 1
        · dsimp only [eOpt, eB]; simp
        · apply Finset.prod_congr rfl; intro ⟨d, hd⟩ _
          have hne : d ≠ d0 := fun h => hd0 (h ▸ hd)
          dsimp only [eOpt, eB]; simp [pin, hne]
      have hfn : (fun d => if h : d ∈ E' then (if b' ⟨d, h⟩ then (1 : I) else 0) else pin p d0 b0 d) =
          (fun d => if h : d ∈ insert d0 E' then (if eB (b0, b') ⟨d, h⟩ then (1 : I) else 0) else p d) := by
        funext d
        by_cases h1 : d = d0
        · subst d; simp [hd0, eB, pin_eq_ite]
        · by_cases h2 : d ∈ E'
          · simp [h1, h2, eB]
          · simp [h1, h2, pin]
      rw [hprod, hfn]; ring
    have hfl : (1 - (p d0 : ℝ)) = prob (p d0) false := by simp [prob]
    have htr : (p d0 : ℝ) = prob (p d0) true := by simp [prob]
    rw [hfl, htr, hside false, hside true]; ring

set_option maxHeartbeats 800000 in
lemma five_eq_seven_classify {n : ℕ} (p : Die n → I) {S : Finset (Fin n)}
    (hS : S.card = 5) (hh : HallFree p S)
    (hdeg : ∀ i ∈ S, 2 ≤ (adjSet p S i).card)
    (he7 : (liveIn p S).card = 7) :
    (∃ v, IsG70 p S v) ∨ (∃ v, IsG71 p S v) := by
  classical
  have heq5 : Fintype.card S = 5 := by simpa using hS
  let eS : Fin 5 ≃ S := (Fintype.equivFinOfCardEq heq5).symm
  let v0 : Fin 5 → Fin n := fun i => (eS i).1
  have hv0_inj : Function.Injective v0 := fun i j h => eS.injective (Subtype.ext h)
  have hS_eq : S = Finset.univ.image v0 := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx; exact ⟨eS.symm ⟨x, hx⟩, by simp [v0]⟩
    · rintro ⟨i, rfl⟩; exact (eS i).2
  let pairs : Fin 10 → Fin 5 × Fin 5 :=
    ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
  let m : ℕ := ∑ k : Fin 10, if Adj p (v0 (pairs k).1) (v0 (pairs k).2) then 2 ^ k.val else 0
  have hm_lt : m < 1024 := by
    have hle : m ≤ ∑ k : Fin 10, 2 ^ k.val :=
      Finset.sum_le_sum fun k _ => by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
    have hsum : ∑ k : Fin 10, 2 ^ k.val = 1023 := by decide
    omega
  have hm_bit (k : Fin 10) : m.testBit k.val = decide (Adj p (v0 (pairs k).1) (v0 (pairs k).2)) := by
    have hbit_sum : ∀ (s : Finset (Fin 10)) (g : Fin 10 → Bool) (r : Fin 10),
        (∑ j ∈ s, if g j then 2 ^ j.val else 0).testBit r.val = (decide (r ∈ s) && g r) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => intro r; simp
      | @insert a s ha ih =>
        intro r
        rw [Finset.sum_insert ha]
        by_cases hga : g a = true
        · rw [if_pos hga]
          have hdisj : ∀ t : ℕ, (2 ^ a.val).testBit t = true →
              (∑ j ∈ s, if g j then 2 ^ j.val else 0).testBit t = false := by
            intro t ht
            rw [Nat.testBit_two_pow] at ht
            have hta : a.val = t := of_decide_eq_true ht
            subst hta
            have h := ih a
            simp [ha] at h; exact h
          have hadd_eq : 2 ^ a.val + ∑ j ∈ s, (if g j then 2 ^ j.val else 0) =
              2 ^ a.val ||| ∑ j ∈ s, (if g j then 2 ^ j.val else 0) := by
            apply nat_add_eq_or
            apply Nat.eq_of_testBit_eq; intro t
            rw [Nat.testBit_and, Nat.zero_testBit]
            cases h1 : (2 ^ a.val).testBit t
            · simp
            · rw [hdisj t h1]; simp
          rw [hadd_eq, Nat.testBit_or, Nat.testBit_two_pow, ih r]
          by_cases hra : r = a
          · subst hra; simp [hga]
          · have hne : a.val ≠ r.val := fun h => hra (Fin.ext h.symm)
            simp [hra, hne]
        · have hgf : g a = false := Bool.eq_false_iff.mpr hga
          rw [if_neg hga, zero_add, ih r]
          by_cases hra : r = a
          · subst hra; simp [ha, hgf]
          · simp [hra]
    have := hbit_sum Finset.univ (fun k => decide (Adj p (v0 (pairs k).1) (v0 (pairs k).2))) k
    simpa [m] using this
  have hmask_adj (i j : Fin 5) : maskEdge m i j = decide (Adj p (v0 i) (v0 j)) := by
    have hsym : ∀ a b : Fin 5, Adj p (v0 a) (v0 b) ↔ Adj p (v0 b) (v0 a) := fun a b =>
      ⟨fun ⟨d, hl, ha, hb, hne⟩ => ⟨d, hl, hb, ha, hne.symm⟩,
       fun ⟨d, hl, hb, ha, hne⟩ => ⟨d, hl, ha, hb, hne.symm⟩⟩
    have hirr : ∀ a : Fin 5, ¬ Adj p (v0 a) (v0 a) := fun a ⟨_, _, _, _, hne⟩ => hne rfl
    have hcase (k : Fin 10) (a b : Fin 5) (hpi : pairIdx5 a b = k.val) (hne : (a == b) = false)
        (hp : pairs k = (a, b) ∨ pairs k = (b, a)) :
        maskEdge m a b = decide (Adj p (v0 a) (v0 b)) := by
      rw [maskEdge, if_neg (by rw [hne]; exact Bool.false_ne_true), hpi, hm_bit k]
      rcases hp with h | h
      · rw [h]
      · rw [h]; exact decide_eq_decide.mpr (hsym b a)
    fin_cases i <;> fin_cases j
    · simp [maskEdge, hirr]
    · exact hcase 0 0 1 rfl rfl (.inl rfl)
    · exact hcase 1 0 2 rfl rfl (.inl rfl)
    · exact hcase 2 0 3 rfl rfl (.inl rfl)
    · exact hcase 3 0 4 rfl rfl (.inl rfl)
    · exact hcase 0 1 0 rfl rfl (.inr rfl)
    · simp [maskEdge, hirr]
    · exact hcase 4 1 2 rfl rfl (.inl rfl)
    · exact hcase 5 1 3 rfl rfl (.inl rfl)
    · exact hcase 6 1 4 rfl rfl (.inl rfl)
    · exact hcase 1 2 0 rfl rfl (.inr rfl)
    · exact hcase 4 2 1 rfl rfl (.inr rfl)
    · simp [maskEdge, hirr]
    · exact hcase 7 2 3 rfl rfl (.inl rfl)
    · exact hcase 8 2 4 rfl rfl (.inl rfl)
    · exact hcase 2 3 0 rfl rfl (.inr rfl)
    · exact hcase 5 3 1 rfl rfl (.inr rfl)
    · exact hcase 7 3 2 rfl rfl (.inr rfl)
    · simp [maskEdge, hirr]
    · exact hcase 9 3 4 rfl rfl (.inl rfl)
    · exact hcase 3 4 0 rfl rfl (.inr rfl)
    · exact hcase 6 4 1 rfl rfl (.inr rfl)
    · exact hcase 8 4 2 rfl rfl (.inr rfl)
    · exact hcase 9 4 3 rfl rfl (.inr rfl)
    · simp [maskEdge, hirr]
  have hpop : maskPop10 m = 7 := by
    have hfold : ∀ (l : List ℕ) (acc : ℕ),
        l.foldl (fun a k => if m.testBit k then a + 1 else a) acc =
        acc + (l.filter (fun k => m.testBit k)).length := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc; simp only [List.foldl_cons, List.filter_cons]
        cases h : m.testBit x <;> simp [ih]; omega
    unfold maskPop10
    rw [hfold, zero_add]
    have hcard_f : ((List.range 10).filter (fun k => m.testBit k)).length =
        (Finset.univ.filter fun k : Fin 10 => Adj p (v0 (pairs k).1) (v0 (pairs k).2)).card := by
      have h1 : (Finset.univ.filter fun k : Fin 10 => Adj p (v0 (pairs k).1) (v0 (pairs k).2)).card =
          ((List.finRange 10).filter fun k => m.testBit k.val).length := by
        have hlen : ((List.finRange 10).filter fun k : Fin 10 => decide (Adj p (v0 (pairs k).1) (v0 (pairs k).2))).length =
            (Finset.univ.filter fun k : Fin 10 => Adj p (v0 (pairs k).1) (v0 (pairs k).2)).card := by
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 10).filter _)]
          congr 1; ext k; simp [List.mem_filter]
        rw [← hlen]; congr 1; apply List.filter_congr; intro k _; exact (hm_bit k).symm
      rw [h1]
      have hmap : List.range 10 = (List.finRange 10).map Fin.val := by decide
      rw [hmap, List.filter_map, List.length_map]; rfl
    rw [hcard_f]
    let mkDie (k : Fin 10) : Die n :=
      ⟨{v0 (pairs k).1, v0 (pairs k).2}, Finset.card_pair fun h => by
        have := hv0_inj h; fin_cases k <;> simp [pairs] at this⟩
    have hbij : (Finset.univ.filter fun k : Fin 10 => Adj p (v0 (pairs k).1) (v0 (pairs k).2)).card =
        (liveIn p S).card := by
      refine Finset.card_bij (fun k _ => mkDie k) ?_ ?_ ?_
      · intro k hk
        obtain ⟨d, hdl, h1, h2, hne⟩ := (Finset.mem_filter.mp hk).2
        have hdeq : d = mkDie k := Subtype.ext (die_pair_eq h1 h2 hne)
        rw [← hdeq]
        refine Finset.mem_filter.mpr ⟨hdl, fun x hx => ?_⟩
        rw [hdeq] at hx; simp only [mkDie, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> rw [hS_eq] <;> exact Finset.mem_image_of_mem v0 (Finset.mem_univ _)
      · intro k1 _ k2 _ h
        have hv : ({v0 (pairs k1).1, v0 (pairs k1).2} : Finset (Fin n)) =
            {v0 (pairs k2).1, v0 (pairs k2).2} := congrArg Subtype.val h
        have h1 : (pairs k1).1 = (pairs k2).1 ∨ (pairs k1).1 = (pairs k2).2 := by
          have hm1 : v0 (pairs k1).1 ∈ ({v0 (pairs k2).1, v0 (pairs k2).2} : Finset (Fin n)) := by
            rw [← hv]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
          rcases hm1 with h' | h'
          · exact .inl (hv0_inj h')
          · exact .inr (hv0_inj h')
        have h2 : (pairs k1).2 = (pairs k2).1 ∨ (pairs k1).2 = (pairs k2).2 := by
          have hm2 : v0 (pairs k1).2 ∈ ({v0 (pairs k2).1, v0 (pairs k2).2} : Finset (Fin n)) := by
            rw [← hv]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
          rcases hm2 with h' | h'
          · exact .inl (hv0_inj h')
          · exact .inr (hv0_inj h')
        fin_cases k1 <;> fin_cases k2 <;> simp [pairs] at h1 h2 ⊢
      · intro d hd
        have hdl := (Finset.mem_filter.mp hd).1
        have hds := (Finset.mem_filter.mp hd).2
        obtain ⟨x, y, hxy, hdeq⟩ := Finset.card_eq_two.mp d.property
        have hxS : x ∈ S := hds (by rw [hdeq]; simp)
        have hyS : y ∈ S := hds (by rw [hdeq]; simp)
        rw [hS_eq] at hxS hyS
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyS
        have hij : i ≠ j := fun h => hxy (congrArg v0 h)
        have hadj_ij : Adj p (v0 i) (v0 j) := ⟨d, hdl, by rw [hdeq]; simp, by rw [hdeq]; simp, hxy⟩
        have hadj_ji : Adj p (v0 j) (v0 i) := ⟨d, hdl, by rw [hdeq]; simp, by rw [hdeq]; simp, hxy.symm⟩
        have hmk (k : Fin 10) (he : (pairs k = (i, j) ∧ Adj p (v0 i) (v0 j)) ∨
            (pairs k = (j, i) ∧ Adj p (v0 j) (v0 i))) :
            ∃ k, ∃ (_ : k ∈ Finset.univ.filter (fun k : Fin 10 => Adj p (v0 (pairs k).1) (v0 (pairs k).2))), mkDie k = d := by
          rcases he with ⟨hp, ha⟩ | ⟨hp, ha⟩
          · refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hp]; exact ha⟩, Subtype.ext ?_⟩
            simp [mkDie, hp, hdeq]
          · refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hp]; exact ha⟩, Subtype.ext ?_⟩
            simp [mkDie, hp, hdeq, Finset.pair_comm]
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact hmk 0 (.inl ⟨by decide, hadj_ij⟩)
        · exact hmk 1 (.inl ⟨by decide, hadj_ij⟩)
        · exact hmk 2 (.inl ⟨by decide, hadj_ij⟩)
        · exact hmk 3 (.inl ⟨by decide, hadj_ij⟩)
        · exact hmk 0 (.inr ⟨by decide, hadj_ji⟩)
        · exact (hij rfl).elim
        · exact hmk 4 (.inl ⟨by decide, hadj_ij⟩)
        · exact hmk 5 (.inl ⟨by decide, hadj_ij⟩)
        · exact hmk 6 (.inl ⟨by decide, hadj_ij⟩)
        · exact hmk 1 (.inr ⟨by decide, hadj_ji⟩)
        · exact hmk 4 (.inr ⟨by decide, hadj_ji⟩)
        · exact (hij rfl).elim
        · exact hmk 7 (.inl ⟨by decide, hadj_ij⟩)
        · exact hmk 8 (.inl ⟨by decide, hadj_ij⟩)
        · exact hmk 2 (.inr ⟨by decide, hadj_ji⟩)
        · exact hmk 5 (.inr ⟨by decide, hadj_ji⟩)
        · exact hmk 7 (.inr ⟨by decide, hadj_ji⟩)
        · exact (hij rfl).elim
        · exact hmk 9 (.inl ⟨by decide, hadj_ij⟩)
        · exact hmk 3 (.inr ⟨by decide, hadj_ji⟩)
        · exact hmk 6 (.inr ⟨by decide, hadj_ji⟩)
        · exact hmk 8 (.inr ⟨by decide, hadj_ji⟩)
        · exact hmk 9 (.inr ⟨by decide, hadj_ji⟩)
        · exact (hij rfl).elim
    rw [hbij, he7]
  have hmd : maskMinDeg2 m = true := by
    unfold maskMinDeg2
    rw [List.all_eq_true]; intro i _
    simp only [decide_eq_true_eq]
    have hfold : ∀ (l : List (Fin 5)) (acc : ℕ),
        l.foldl (fun a j => if maskEdge m i j then a + 1 else a) acc =
        acc + (l.filter (fun j => maskEdge m i j)).length := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc; simp only [List.foldl_cons, List.filter_cons]
        cases h : maskEdge m i x <;> simp [ih]; omega
    rw [hfold, zero_add]
    have hcard_adj : ((List.finRange 5).filter fun j => maskEdge m i j).length =
        (adjSet p S (v0 i)).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
      refine Finset.card_bij (fun j _ => v0 j) ?_ (fun _ _ _ _ h => hv0_inj h) ?_
      · intro j hj
        rw [List.mem_toFinset, List.mem_filter] at hj
        have hadj : Adj p (v0 i) (v0 j) := of_decide_eq_true (hmask_adj i j ▸ hj.2)
        exact Finset.mem_filter.mpr ⟨by rw [hS_eq]; exact Finset.mem_image_of_mem v0 (Finset.mem_univ j), hadj⟩
      · intro y hy
        have hyS := (Finset.mem_filter.mp hy).1
        have hyA := (Finset.mem_filter.mp hy).2
        rw [hS_eq] at hyS
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyS
        refine ⟨j, ?_, rfl⟩
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨List.mem_finRange j, by rw [hmask_adj]; exact decide_eq_true hyA⟩
    rw [hcard_adj]
    exact hdeg (v0 i) (by rw [hS_eq]; exact Finset.mem_image_of_mem v0 (Finset.mem_univ i))
  have hni3 : maskNoIndep3 m = true := by
    unfold maskNoIndep3
    rw [List.all_eq_true]; intro i _; rw [List.all_eq_true]; intro j _; rw [List.all_eq_true]; intro k _
    split_ifs with hlt
    · by_contra hf
      have h1 : maskEdge m i j = false := by cases h : maskEdge m i j <;> simp [h] at hf ⊢
      have h2 : maskEdge m i k = false := by cases h : maskEdge m i k <;> simp [h] at hf ⊢
      have h3 : maskEdge m j k = false := by cases h : maskEdge m j k <;> simp [h] at hf ⊢
      rw [hmask_adj, decide_eq_false_iff_not] at h1 h2 h3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
      have hij : i ≠ j := fun h => by omega
      have hik : i ≠ k := fun h => by omega
      have hjk : j ≠ k := fun h => by omega
      let I3 : Finset (Fin n) := {v0 i, v0 j, v0 k}
      let U2 : Finset (Fin n) := S \ I3
      have hI3_sub : I3 ⊆ S := by
        intro x hx; simp only [I3, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> rw [hS_eq] <;> exact Finset.mem_image_of_mem v0 (Finset.mem_univ _)
      have hI3_card : I3.card = 3 := by
        simp only [I3]
        rw [Finset.card_insert_of_notMem (by simp [hv0_inj.ne hij, hv0_inj.ne hik]),
            Finset.card_pair (hv0_inj.ne hjk)]
      have hU2_card : U2.card = 2 := by
        have := Finset.card_sdiff_add_card_eq_card hI3_sub
        change U2.card + I3.card = S.card at this
        omega
      apply hh
      refine ⟨I3, U2, hI3_sub, Finset.sdiff_subset, Finset.disjoint_sdiff, by omega, ?_, ?_⟩
      · intro a ha b hb hadj
        have hsym' : ∀ x y, Adj p x y → Adj p y x := fun _ _ ⟨d, hl, hx, hy, hne⟩ => ⟨d, hl, hy, hx, hne.symm⟩
        have hirr' : ∀ x, ¬ Adj p x x := fun _ ⟨_, _, _, _, hne⟩ => hne rfl
        simp only [I3, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact hirr' _ hadj
        · exact h1 hadj
        · exact h2 hadj
        · exact h1 (hsym' _ _ hadj)
        · exact hirr' _ hadj
        · exact h3 hadj
        · exact h2 (hsym' _ _ hadj)
        · exact h3 (hsym' _ _ hadj)
        · exact hirr' _ hadj
      · intro a ha r hr hadj
        refine Finset.mem_sdiff.mpr ⟨hr, fun hrI => ?_⟩
        have hsym' : ∀ x y, Adj p x y → Adj p y x := fun _ _ ⟨d, hl, hx, hy, hne⟩ => ⟨d, hl, hy, hx, hne.symm⟩
        have hirr' : ∀ x, ¬ Adj p x x := fun _ ⟨_, _, _, _, hne⟩ => hne rfl
        simp only [I3, Finset.mem_insert, Finset.mem_singleton] at ha hrI
        rcases ha with rfl | rfl | rfl <;> rcases hrI with rfl | rfl | rfl
        · exact hirr' _ hadj
        · exact h1 hadj
        · exact h2 hadj
        · exact h1 (hsym' _ _ hadj)
        · exact hirr' _ hadj
        · exact h3 hadj
        · exact h2 (hsym' _ _ hadj)
        · exact h3 (hsym' _ _ hadj)
        · exact hirr' _ hadj
    · rfl
  have hcl := List.all_eq_true.mp classify_1024 m (List.mem_range.mpr hm_lt)
  simp only [hpop, hmd, hni3, beq_self_eq_true, Bool.and_true, ↓reduceIte, Bool.or_eq_true] at hcl
  have hextract (target : Fin 5 → Fin 5 → Bool) (hiso : isIsoTo m target = true) :
      ∃ v : Fin 5 → Fin n, Function.Injective v ∧ S = Finset.univ.image v ∧
        ∀ i j : Fin 5, Adj p (v i) (v j) ↔ target i j = true := by
    unfold isIsoTo at hiso
    rw [List.any_eq_true] at hiso
    obtain ⟨σ, hσ_mem, hσ_ok⟩ := hiso
    have hσ_inj : Function.Injective σ := by
      have hinj := List.all_eq_true.mp allPerms5_inj σ hσ_mem
      intro i j hij
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hinj i (List.mem_finRange i)) j (List.mem_finRange j)
      rw [hij, beq_self_eq_true] at h1
      exact beq_iff_eq.mp (by simpa using h1)
    have hσ_surj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ_inj
    refine ⟨fun i => v0 (σ i), hv0_inj.comp hσ_inj, ?_, ?_⟩
    · rw [hS_eq]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩; obtain ⟨i, rfl⟩ := hσ_surj j; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨σ i, rfl⟩
    · intro i j
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hσ_ok i (List.mem_finRange i)) j (List.mem_finRange j)
      rw [beq_iff_eq, hmask_adj] at h1
      rw [← h1, decide_eq_true_eq]
  rcases hcl with h0 | h1
  · exact .inl (hextract adjG70 h0)
  · exact .inr (hextract adjG71 h1)

/-! ## 2. Lifting `≤ 6`-Edge 5-Player Profiles, `bin5_to_eval7`, `peel_eval7_edge`, `(mkQ7, mkT7)` -/

set_option maxHeartbeats 800000 in
lemma lift_bin5_floorPay_le {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n) (h5k : n = 5 + 2 * k)
    (q5 : Die 5 → I) (t5 : Table 5) (hlive : (live q5).card ≤ 6) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    min ((a : ℝ) ^ k * headPoly q5 t5) ((1 - (a : ℝ)) ^ k * tailPoly q5 t5) ≤ w := by
  classical
  by_contra hlt; push Not at hlt
  let emb : Fin 5 → Fin n := fun i => ⟨i.val, by omega⟩
  have hemb_inj : Function.Injective emb := fun i j h =>
    Fin.ext (by simpa [emb] using congrArg (Fin.val (n := n)) h)
  let S : Finset (Fin n) := Finset.univ.image emb
  have hScard : S.card = 5 := by rw [Finset.card_image_of_injective _ hemb_inj]; simp
  let dieE (d : Die 5) : Die n :=
    ⟨d.val.image emb, by rw [Finset.card_image_of_injective _ hemb_inj, d.property]⟩
  have hdieE_inj : Function.Injective dieE := fun d1 d2 h =>
    Subtype.ext (Finset.image_injective hemb_inj (congrArg Subtype.val h))
  let p' : Die n → I := fun d => if h : ∃ d5 : Die 5, dieE d5 = d then q5 h.choose else 0
  let t' : Table n := fun i f =>
    if hi : i.val < 5 then
      t5 ⟨i.val, hi⟩ fun d5 =>
        f ⟨dieE d5.1, Finset.mem_image.mpr ⟨⟨i.val, hi⟩, d5.2, rfl⟩⟩
    else 0
  have hlive_eq : liveIn p' S ⊆ (live q5).image dieE := by
    intro d hd
    have hdl := (Finset.mem_filter.mp hd).1
    rw [mem_live] at hdl
    by_cases hex : ∃ d5 : Die 5, dieE d5 = d
    · dsimp only [p'] at hdl; rw [dif_pos hex] at hdl
      exact Finset.mem_image.mpr ⟨hex.choose, mem_live.mpr hdl, hex.choose_spec⟩
    · dsimp only [p'] at hdl; rw [dif_neg hex] at hdl; norm_num at hdl
  have hcard6 : (liveIn p' S).card ≤ 6 :=
    (Finset.card_le_card hlive_eq).trans (Finset.card_image_le.trans hlive)
  have hcol_eq (bl : Bool) : col p' t' S bl =
      avg q5 (fun z => ∏ i : Fin 5, face bl (t5 i fun d => z d.val)) := by
    let E : Finset (Die n) := Finset.univ.image dieE
    have hstep := avg_eq_sum_over_edges E p' (unanimous t' S bl)
    unfold col; rw [hstep]
    let eE : Outcome 5 ≃ (E → Bool) :=
      { toFun := fun b d => b (Finset.mem_image.mp d.2).choose
        invFun := fun b d5 => b ⟨dieE d5, Finset.mem_image_of_mem dieE (Finset.mem_univ d5)⟩
        left_inv := fun b => funext fun d5 => by
          dsimp only; congr 1
          exact hdieE_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem dieE (Finset.mem_univ d5))).choose_spec.2)
        right_inv := fun b => funext fun ⟨d, hd⟩ => by
          dsimp only; congr 1; exact Subtype.ext ((Finset.mem_image.mp hd).choose_spec.2) }
    rw [← Equiv.sum_comp eE]; unfold avg
    apply Finset.sum_congr rfl; intro b _
    have hmu : (∏ d : E, prob (p' d.1) (eE b d)) = mass q5 b := by
      let eIdx : Die 5 ≃ E :=
        { toFun := fun d5 => ⟨dieE d5, Finset.mem_image_of_mem dieE (Finset.mem_univ d5)⟩
          invFun := fun d => (Finset.mem_image.mp d.2).choose
          left_inv := fun d5 => hdieE_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem dieE (Finset.mem_univ d5))).choose_spec.2)
          right_inv := fun d => Subtype.ext ((Finset.mem_image.mp d.2).choose_spec.2) }
      rw [← Equiv.prod_comp eIdx]; unfold mass
      apply Finset.prod_congr rfl; intro d5 _
      have hp_d : p' (dieE d5) = q5 d5 := by
        dsimp only [p']; rw [dif_pos ⟨d5, rfl⟩]; congr 1
        exact hdieE_inj (Exists.choose_spec (⟨d5, rfl⟩ : ∃ x, dieE x = dieE d5))
      have hv : eE b (eIdx d5) = b d5 := congrFun (eE.left_inv b) d5
      rw [hv]; exact congrArg (fun x => prob x (b d5)) hp_d
    let pB : Die n → I := fun d => if h : d ∈ E then (if eE b ⟨d, h⟩ then 1 else 0) else p' d
    have havg_b : avg pB (unanimous t' S bl) = ∏ i : Fin 5, face bl (t5 i fun d => b d.val) := by
      have hc (z : Outcome n) (hz : 0 < mass pB z) :
          unanimous t' S bl z = ∏ i : Fin 5, face bl (t5 i fun d => b d.val) := by
        unfold unanimous; rw [Finset.prod_image (fun _ _ _ _ h => hemb_inj h)]
        apply Finset.prod_congr rfl; intro i _
        have hi : (emb i).val < 5 := i.isLt
        dsimp only [t']; rw [dif_pos hi]
        have hi_eq : (⟨(emb i).val, hi⟩ : Fin 5) = i := Fin.ext rfl
        rw [hi_eq]
        apply congrArg (face bl); apply congrArg (t5 i); funext d5
        have hdE : dieE d5.1 ∈ E := Finset.mem_image_of_mem dieE (Finset.mem_univ d5.1)
        have hs := support.mp hz (dieE d5.1); dsimp only [pB] at hs; rw [dif_pos hdE] at hs
        have hv : eE b ⟨dieE d5.1, hdE⟩ = b d5.1 := congrFun (eE.left_inv b) d5.1
        rw [hv] at hs
        cases hb' : b d5.1 <;> cases hz' : z (dieE d5.1) <;> simp [hb', hz', prob] at hs ⊢
      change ∑ z, mass pB z * unanimous t' S bl z = _
      have hs : ∑ z, mass pB z * unanimous t' S bl z =
          ∑ z, mass pB z * ∏ i : Fin 5, face bl (t5 i fun d => b d.val) :=
        Finset.sum_congr rfl fun z _ => by
          rcases (mass_good pB z).eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · rw [hc z hpos]
      rw [hs, ← Finset.sum_mul, show ∑ z, mass pB z = 1 by simpa [avg] using avg_one pB, one_mul]
    rw [hmu]
    exact congrArg (mass q5 b * ·) havg_b
  have hfp : floorPay p' t' S k a =
      min ((a : ℝ) ^ k * headPoly q5 t5) ((1 - (a : ℝ)) ^ k * tailPoly q5 t5) := by
    unfold floorPay; rw [hcol_eq true, hcol_eq false]; rfl
  rw [← hfp] at hlt
  have ⟨_, _, h7⟩ := five_liveIn_ge_seven ho hn p' t' (by omega) hScard a hw hlt
  omega

def mu7 (p : Fin 7 → ℝ) (z : Fin 7 → Bool) : ℝ :=
  ∏ i : Fin 7, if z i then p i else 1 - p i

def eval7 (p : Fin 7 → ℝ) (f : (Fin 7 → Bool) → Bool) : ℝ :=
  ∑ z : Fin 7 → Bool, mu7 p z * if f z then 1 else 0

lemma mu7_nonneg {p : Fin 7 → ℝ} (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (z : Fin 7 → Bool) :
    0 ≤ mu7 p z :=
  Finset.prod_nonneg fun j _ => by cases z j; exact sub_nonneg.mpr (hp j).2; exact (hp j).1

lemma eval7_nonneg {p : Fin 7 → ℝ} (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (f : (Fin 7 → Bool) → Bool) :
    0 ≤ eval7 p f :=
  Finset.sum_nonneg fun z _ => mul_nonneg (mu7_nonneg hp z) (by split_ifs <;> norm_num)

lemma bin5_to_eval7 (q : Die 5 → I) (t : Table 5) (ht : Admissible t)
    (e : Fin 7 → Die 5) (he_inj : Function.Injective e) (hlive : live q ⊆ Finset.univ.image e) :
    ∃ g : Fin 5 → (Fin 7 → Bool) → Bool,
      (∀ i z z', (∀ j, z j = true → z' j = true) → g i z = true → g i z' = true) ∧
      (∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z') ∧
      headPoly q t = eval7 (fun j => (q (e j) : ℝ)) (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) ∧
      tailPoly q t = eval7 (fun j => (q (e j) : ℝ)) (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) := by
  classical
  obtain ⟨z0, hz0, _⟩ := avg_pos (p := q) (g := fun _ => 1) (by rw [avg_one]; exact zero_lt_one)
  let E : Finset (Die 5) := Finset.univ.image e
  let base (b : Fin 7 → Bool) : Outcome 5 := fun d =>
    if h : ∃ j : Fin 7, e j = d then b h.choose else z0 d
  let g (i : Fin 5) (b : Fin 7 → Bool) : Bool :=
    decide ((t i fun d => base b d.val : ℝ) = 1)
  have hbase_e (b : Fin 7 → Bool) (j : Fin 7) : base b (e j) = b j := by
    dsimp only [base]; rw [dif_pos (⟨j, rfl⟩ : ∃ k, e k = e j)]; congr 1
    exact he_inj (Exists.choose_spec (⟨j, rfl⟩ : ∃ k, e k = e j))
  have hbase_out (b : Fin 7 → Bool) (d : Die 5) (hd : d ∉ E) : base b d = z0 d := by
    dsimp only [base]; rw [dif_neg fun ⟨j, hj⟩ => hd (hj ▸ Finset.mem_image_of_mem e (Finset.mem_univ j))]
  have hg_mono : ∀ i z z', (∀ j, z j = true → z' j = true) → g i z = true → g i z' = true := by
    intro i z z' hle hg
    simp only [g, decide_eq_true_eq] at hg ⊢
    have hm := @ht.1 i (fun d => base z d.val) (fun d => base z' d.val) (fun d => by
      by_cases h : ∃ j : Fin 7, e j = d.val
      · simp only [base, h, ↓reduceDIte]
        cases hz : z h.choose
        · exact Bool.false_le _
        · rw [hle h.choose hz]
      · simp only [base, h, ↓reduceDIte]; exact le_rfl)
    exact le_antisymm (t i _).property.2 (hg ▸ hm)
  have hg_seen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z' := by
    intro i z z' hs
    dsimp only [g]
    have hteq : (t i fun d => base z d.val) = t i fun d => base z' d.val :=
      congrArg (t i) (funext fun d => by
        by_cases h : ∃ j : Fin 7, e j = d.val
        · simp only [base, h, ↓reduceDIte]
          exact hs h.choose ((Exists.choose_spec h).symm ▸ d.property)
        · simp only [base, h, ↓reduceDIte])
    rw [hteq]
  have heval_eq (bl : Bool) :
      avg q (fun z => ∏ i : Fin 5, face bl (t i fun d => z d.val)) =
      eval7 (fun j => (q (e j) : ℝ))
        (fun z => if bl then g 0 z && g 1 z && g 2 z && g 3 z && g 4 z
                  else (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) := by
    have hstep := avg_eq_sum_over_edges E q (fun z => ∏ i : Fin 5, face bl (t i fun d => z d.val))
    rw [hstep]
    let eE : (Fin 7 → Bool) ≃ (E → Bool) :=
      { toFun := fun b d => b (Finset.mem_image.mp d.2).choose
        invFun := fun b j => b ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
        left_inv := fun b => funext fun j => by
          dsimp only; congr 1
          exact he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2)
        right_inv := fun b => funext fun ⟨d, hd⟩ => by
          dsimp only; congr 1; exact Subtype.ext ((Finset.mem_image.mp hd).choose_spec.2) }
    rw [← Equiv.sum_comp eE]; unfold eval7
    apply Finset.sum_congr rfl; intro b _
    have hmu : (∏ d : E, prob (q d.1) (eE b d)) = mu7 (fun j => (q (e j) : ℝ)) b := by
      let eIdx : Fin 7 ≃ E :=
        { toFun := fun j => ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
          invFun := fun d => (Finset.mem_image.mp d.2).choose
          left_inv := fun j => he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2)
          right_inv := fun d => Subtype.ext ((Finset.mem_image.mp d.2).choose_spec.2) }
      rw [← Equiv.prod_comp eIdx]
      unfold mu7; apply Finset.prod_congr rfl; intro j _
      have hv : eE b (eIdx j) = b j := by
        dsimp only [eE, eIdx]; exact congrArg b (he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2))
      rw [hv]; cases b j <;> simp [prob, eIdx]
    let qB : Die 5 → I := fun d => if h : d ∈ E then (if eE b ⟨d, h⟩ then 1 else 0) else q d
    have hprod_b : avg qB (fun z => ∏ i : Fin 5, face bl (t i fun d => z d.val)) =
        if (if bl then g 0 b && g 1 b && g 2 b && g 3 b && g 4 b
            else (!g 0 b) && (!g 1 b) && (!g 2 b) && (!g 3 b) && (!g 4 b)) then 1 else 0 := by
      have hconst (z : Outcome 5) (hz : 0 < mass qB z) : z = base b := by
        funext d; by_cases hd : d ∈ E
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
          rw [hbase_e]
          have hs := support.mp hz (e j)
          dsimp only [qB] at hs; rw [dif_pos hd] at hs
          have hv : eE b ⟨e j, hd⟩ = b j := by
            dsimp only [eE]; exact congrArg b (he_inj ((Finset.mem_image.mp hd).choose_spec.2))
          rw [hv] at hs; cases hb : b j <;> cases hz' : z (e j) <;> simp [hb, hz', prob] at hs ⊢
        · rw [hbase_out _ d hd]
          have hs := support.mp hz d; dsimp only [qB] at hs; rw [dif_neg hd] at hs
          have hdead : d ∉ live q := fun hl => hd (hlive hl)
          rw [mem_live] at hdead; push Not at hdead
          rcases (q d).property.1.eq_or_lt with h0 | h0
          · have hz0f : z0 d = false := by
              have h' := support.mp hz0 d; cases h : z0 d <;> simp [h, prob, ← h0] at h' ⊢
            have hzf : z d = false := by cases h : z d <;> simp [h, prob, ← h0] at hs ⊢
            rw [hzf, hz0f]
          · have h1 : (q d : ℝ) = 1 := le_antisymm (q d).property.2 (hdead h0)
            have hz0t : z0 d = true := by
              have h' := support.mp hz0 d; cases h : z0 d <;> simp [h, prob, h1] at h' ⊢
            have hzt : z d = true := by cases h : z d <;> simp [h, prob, h1] at hs ⊢
            rw [hzt, hz0t]
      change ∑ z, mass qB z * (∏ i : Fin 5, face bl (t i fun d => z d.val)) = _
      have hsum : ∑ z, mass qB z * (∏ i : Fin 5, face bl (t i fun d => z d.val)) =
          ∑ z, mass qB z * (∏ i : Fin 5, face bl (t i fun d => base b d.val)) :=
        Finset.sum_congr rfl fun z _ => by
          rcases (mass_good qB z).eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · rw [hconst z hpos]
      rw [hsum, ← Finset.sum_mul, show ∑ z, mass qB z = 1 by simpa [avg] using avg_one qB, one_mul]
      rw [Fin.prod_univ_five]
      have hfi (i : Fin 5) : (t i fun d => base b d.val : ℝ) = if g i b then 1 else 0 := by
        rcases ht.2 i (fun d => base b d.val) with h0 | h1
        · simp [g, h0]
        · simp [g, h1]
      cases bl <;> simp only [face, Bool.false_eq_true, ↓reduceIte, hfi] <;>
        cases g 0 b <;> cases g 1 b <;> cases g 2 b <;> cases g 3 b <;> cases g 4 b <;> simp
    rw [hmu, hprod_b]
  refine ⟨g, hg_mono, hg_seen, ?_, ?_⟩
  · simpa [avg, headPoly, face] using heval_eq true
  · simpa [avg, tailPoly, face] using heval_eq false

lemma peel_eval7_edge (p : Fin 7 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (e : Fin 7 → Die 5) (he_inj : Function.Injective e)
    (g : Fin 5 → (Fin 7 → Bool) → Bool)
    (hseen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z')
    (i0 k0 : Fin 5) (hik : i0 ≠ k0) (j0 : Fin 7)
    (hpair : (e j0).val = {i0, k0})
    (hign : ∀ z, g i0 (Function.update z j0 false) = g i0 (Function.update z j0 true))
    (hcov' : BinaryReduction.Sparse.Covers ((Finset.univ.image e).erase (e j0))) :
    ∃ (q' : Die 5 → I) (t' : Table 5), Admissible t' ∧
      (live q').card ≤ 6 ∧
      eval7 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) ≤ headPoly q' t' ∧
      eval7 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) ≤ tailPoly q' t' := by
  classical
  let E : Finset (Die 5) := Finset.univ.image e
  let E' : Finset (Die 5) := E.erase (e j0)
  let q0 : Die 5 → I := fun d =>
    if h : ∃ j : Fin 7, e j = d then ⟨p h.choose, hp h.choose⟩ else 0
  let to7 (z : Outcome 5) : Fin 7 → Bool := fun j => z (e j)
  let F : Local 5 := fun i z =>
    if i = k0 then
      (1 - p j0) * (if g i (Function.update (to7 z) j0 false) then 1 else 0) +
      p j0 * (if g i (Function.update (to7 z) j0 true) then 1 else 0)
    else
      if g i (Function.update (to7 z) j0 false) then 1 else 0
  have hF_bd (i : Fin 5) (z : Outcome 5) : F i z ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hi : i = k0
    · simp only [F, hi, ↓reduceIte]
      have hp0 := (hp j0).1; have hp1 := (hp j0).2
      split_ifs <;> constructor <;> linarith
    · simp only [F, hi, ↓reduceIte]
      split_ifs <;> norm_num
  have hF_valid : Valid F := by
    refine ⟨hF_bd, fun i z u hzu => ?_⟩
    have hupd (b : Bool) : g i (Function.update (to7 z) j0 b) = g i (Function.update (to7 u) j0 b) :=
      hseen i _ _ fun j hj => by
        by_cases hjj : j = j0
        · subst j; simp
        · simp only [Function.update_of_ne hjj, to7]; exact hzu (e j) hj
    dsimp only [F]; simp only [hupd]
  have hF_on : ∀ i z u, (∀ d ∈ E', z d = u d) → (∀ d ∉ live q0, z d = u d) → F i z = F i u := by
    intro i z u hE' _
    have hupd (b : Bool) : g i (Function.update (to7 z) j0 b) = g i (Function.update (to7 u) j0 b) :=
      hseen i _ _ fun j _ => by
        by_cases hjj : j = j0
        · subst j; simp
        · simp only [Function.update_of_ne hjj, to7]
          exact hE' (e j) (Finset.mem_erase.mpr ⟨fun he => hjj (he_inj he), Finset.mem_image_of_mem e (Finset.mem_univ j)⟩)
    dsimp only [F]; simp only [hupd]
  obtain ⟨q', t', ht', hlive', hH', hT'⟩ :=
    BinaryReduction.Sparse.binary q0 hF_valid hcov' hF_on
  have hcard6 : (live q').card ≤ 6 := by
    have h1 := Finset.card_le_card hlive'
    have h2 : ((Finset.univ.image e).erase (e j0)).card = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem e (Finset.mem_univ j0)),
          Finset.card_image_of_injective _ he_inj]; simp
    omega
  have havg_eq (bl : Bool) :
      eval7 p (fun z => if bl then g 0 z && g 1 z && g 2 z && g 3 z && g 4 z
                        else (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) =
      avg q0 (fun z => ∏ i : Fin 5, face bl (⟨F i z, hF_bd i z⟩ : I)) := by
    let eB : (Fin 7 → Bool) ≃ (E → Bool) :=
      { toFun := fun b d => b (Finset.mem_image.mp d.2).choose
        invFun := fun b j => b ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
        left_inv := fun b => funext fun j => by
          dsimp only; congr 1
          exact he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2)
        right_inv := fun b => funext fun ⟨d, hd⟩ => by
          dsimp only; congr 1; exact Subtype.ext ((Finset.mem_image.mp hd).choose_spec.2) }
    have hgi_const (i : Fin 5) (hi : i ≠ k0) (b : Fin 7 → Bool) :
        g i b = g i (Function.update b j0 false) := by
      by_cases hi0 : i = i0
      · subst i
        cases hb : b j0
        · conv_lhs => rw [show b = Function.update b j0 false by funext j; by_cases h : j = j0 <;> simp [h, hb]]
        · conv_lhs => rw [show b = Function.update b j0 true by funext j; by_cases h : j = j0 <;> simp [h, hb], ← hign]
      · exact hseen i b _ fun j hj => by
          by_cases hjj : j = j0
          · subst j; rw [hpair] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact (hi0 rfl).elim
            · exact (hi rfl).elim
          · simp [hjj]
    have hrhs_sum : avg q0 (fun z => ∏ i : Fin 5, face bl (⟨F i z, hF_bd i z⟩ : I)) =
        ∑ b : Fin 7 → Bool, mu7 p b *
          ∏ i : Fin 5, face bl (if i = k0 then
            ⟨(1 - p j0) * (if g i (Function.update b j0 false) then 1 else 0) +
              p j0 * (if g i (Function.update b j0 true) then 1 else 0), by
                have := (hp j0).1; have := sub_nonneg.mpr (hp j0).2
                constructor <;> split_ifs <;> linarith⟩
            else (if g i (Function.update b j0 false) then (1 : I) else 0)) := by
      rw [avg_eq_sum_over_edges E q0, ← Equiv.sum_comp eB]
      apply Finset.sum_congr rfl; intro b _
      have hmu : (∏ d : E, prob (q0 d.1) (eB b d)) = mu7 p b := by
        let eIdx : Fin 7 ≃ E :=
          { toFun := fun j => ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
            invFun := fun d => (Finset.mem_image.mp d.2).choose
            left_inv := fun j => he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2)
            right_inv := fun d => Subtype.ext ((Finset.mem_image.mp d.2).choose_spec.2) }
        rw [← Equiv.prod_comp eIdx]; unfold mu7
        apply Finset.prod_congr rfl; intro j _
        have hq : (q0 (e j) : ℝ) = p j := by
          dsimp only [q0]; rw [dif_pos ⟨j, rfl⟩]
          exact congrArg p (he_inj (Exists.choose_spec (⟨j, rfl⟩ : ∃ x, e x = e j)))
        have hv : eB b (eIdx j) = b j := by
          change b (Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose = b j
          congr 1
          exact he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2)
        rw [hv]; cases b j <;> simp [prob, eIdx, hq]
      let qB : Die 5 → I := fun d => if h : d ∈ E then (if eB b ⟨d, h⟩ then 1 else 0) else q0 d
      let rhs : ℝ :=
        ∏ i : Fin 5, face bl (if i = k0 then
          ⟨(1 - p j0) * (if g i (Function.update b j0 false) then 1 else 0) +
            p j0 * (if g i (Function.update b j0 true) then 1 else 0), by
              have := (hp j0).1; have := sub_nonneg.mpr (hp j0).2
              constructor <;> split_ifs <;> linarith⟩
          else (if g i (Function.update b j0 false) then (1 : I) else 0))
      have hpure : avg qB (fun z => ∏ i : Fin 5, face bl (⟨F i z, hF_bd i z⟩ : I)) = rhs := by
        have hc (z : Outcome 5) (hz : 0 < mass qB z) :
            (∏ i : Fin 5, face bl (⟨F i z, hF_bd i z⟩ : I)) = rhs := by
          have hz_e (j : Fin 7) : z (e j) = b j := by
            have hd : e j ∈ E := Finset.mem_image_of_mem e (Finset.mem_univ j)
            have hs := support.mp hz (e j); dsimp only [qB] at hs; rw [dif_pos hd] at hs
            have hv : eB b ⟨e j, hd⟩ = b j := by
              change b (Finset.mem_image.mp hd).choose = b j
              congr 1; exact he_inj ((Finset.mem_image.mp hd).choose_spec.2)
            rw [hv] at hs; cases hb : b j <;> cases hzj : z (e j) <;> simp [hb, hzj, prob] at hs ⊢
          have ht7 : to7 z = b := funext hz_e
          dsimp only [rhs]
          apply Finset.prod_congr rfl; intro i _
          congr 1; apply Subtype.ext; dsimp only [F]; rw [ht7]
          by_cases hi : i = k0
          · simp only [hi, ↓reduceIte]
          · simp only [hi, ↓reduceIte]; cases g i (Function.update b j0 false) <;> simp
        change ∑ z, mass qB z * (∏ i : Fin 5, face bl (⟨F i z, hF_bd i z⟩ : I)) = rhs
        have hs : ∑ z, mass qB z * (∏ i : Fin 5, face bl (⟨F i z, hF_bd i z⟩ : I)) =
            ∑ z, mass qB z * rhs :=
          Finset.sum_congr rfl fun z _ => by
            rcases (mass_good qB z).eq_or_lt with h0 | hp'
            · rw [← h0, zero_mul, zero_mul]
            · rw [hc z hp']
        rw [hs, ← Finset.sum_mul, show ∑ z, mass qB z = 1 by simpa [avg] using avg_one qB, one_mul]
      rw [hmu, hpure]
    rw [hrhs_sum]
    have hface_aff (i : Fin 5) (b : Fin 7 → Bool) (hi : i = k0) :
        face bl (⟨(1 - p j0) * (if g i (Function.update b j0 false) then 1 else 0) +
                  p j0 * (if g i (Function.update b j0 true) then 1 else 0), by
                    have := (hp j0).1; have := sub_nonneg.mpr (hp j0).2
                    constructor <;> split_ifs <;> linarith⟩ : I) =
        (1 - p j0) * face bl (if g i (Function.update b j0 false) then (1 : I) else 0) +
        p j0 * face bl (if g i (Function.update b j0 true) then (1 : I) else 0) := by
      cases bl <;> cases g i (Function.update b j0 false) <;> cases g i (Function.update b j0 true) <;>
        simp [face]
    let fB (i : Fin 5) (b : Fin 7 → Bool) : ℝ := face bl (if g i b then (1 : I) else 0)
    have hlhs_f : eval7 p (fun z => if bl then g 0 z && g 1 z && g 2 z && g 3 z && g 4 z
                                    else (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) =
        ∑ b : Fin 7 → Bool, mu7 p b * ∏ i : Fin 5, fB i b := by
      unfold eval7; apply Finset.sum_congr rfl; intro b _; congr 1
      rw [Fin.prod_univ_five]; dsimp only [fB]
      cases bl <;> simp only [face, Bool.false_eq_true, ↓reduceIte] <;>
        cases g 0 b <;> cases g 1 b <;> cases g 2 b <;> cases g 3 b <;> cases g 4 b <;> simp
    rw [hlhs_f]
    let eS : (Bool × ({j : Fin 7 // j ≠ j0} → Bool)) ≃ (Fin 7 → Bool) :=
      { toFun := fun ⟨b0, br⟩ j => if h : j = j0 then b0 else br ⟨j, h⟩
        invFun := fun b => (b j0, fun j => b j.1)
        left_inv := fun ⟨b0, br⟩ => by
          apply Prod.ext
          · simp
          · funext ⟨j, hj⟩; simp [hj]
        right_inv := fun b => funext fun j => by
          by_cases h : j = j0
          · subst j; simp
          · simp [h] }
    rw [← Equiv.sum_comp eS, ← Equiv.sum_comp eS, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_bool, Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro br _
    let bF := eS (false, br); let bT := eS (true, br)
    have hupdF (x : Bool) : Function.update (eS (x, br)) j0 false = bF := funext fun j => by
      by_cases h : j = j0 <;> simp [h, bF, eS]
    have hupdT (x : Bool) : Function.update (eS (x, br)) j0 true = bT := funext fun j => by
      by_cases h : j = j0 <;> simp [h, bT, eS]
    have hmu_split (x : Bool) :
        mu7 p (eS (x, br)) = (if x then p j0 else 1 - p j0) *
          ∏ j : {j : Fin 7 // j ≠ j0}, (if br j then p j.1 else 1 - p j.1) := by
      unfold mu7
      rw [← Finset.mul_prod_erase Finset.univ (fun j => if eS (x, br) j then p j else 1 - p j) (Finset.mem_univ j0)]
      congr 1
      · simp [eS]
      · rw [← Finset.prod_coe_sort (Finset.univ.erase j0)]
        let eErase : {j : Fin 7 // j ≠ j0} ≃ ↥(Finset.univ.erase j0) :=
          { toFun := fun j => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
            invFun := fun j => ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [← Equiv.prod_comp eErase]
        apply Finset.prod_congr rfl; intro ⟨j, hj⟩ _; simp [eErase, eS, hj]
    have hprod_split (x : Bool) (y : Bool) :
        (∏ i : Fin 5, fB i (Function.update (eS (x, br)) j0 y)) =
        fB k0 (if y then bT else bF) * ∏ i ∈ Finset.univ.erase k0, fB i bF := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
      congr 1
      · cases y <;> simp [hupdF, hupdT]
      · apply Finset.prod_congr rfl; intro i hi
        have hne : i ≠ k0 := (Finset.mem_erase.mp hi).1
        dsimp only [fB]
        rw [hgi_const i hne (Function.update (eS (x, br)) j0 y)]
        have : Function.update (Function.update (eS (x, br)) j0 y) j0 false = bF := by
          rw [Function.update_idem, hupdF]
        rw [this]
    have hL_eq (x : Bool) :
        ∏ i : Fin 5, fB i (eS (x, br)) = fB k0 (if x then bT else bF) * ∏ i ∈ Finset.univ.erase k0, fB i bF := by
      have : eS (x, br) = Function.update (eS (x, br)) j0 x := funext fun j => by
        by_cases h : j = j0 <;> simp [h, eS]
      rw [this]; exact hprod_split x x
    have hR_eq (x : Bool) :
        (∏ i : Fin 5, face bl (if i = k0 then
          ⟨(1 - p j0) * (if g i (Function.update (eS (x, br)) j0 false) then 1 else 0) +
            p j0 * (if g i (Function.update (eS (x, br)) j0 true) then 1 else 0), by
              have := (hp j0).1; have := sub_nonneg.mpr (hp j0).2
              constructor <;> split_ifs <;> linarith⟩
          else (if g i (Function.update (eS (x, br)) j0 false) then (1 : I) else 0))) =
        ((1 - p j0) * fB k0 bF + p j0 * fB k0 bT) * ∏ i ∈ Finset.univ.erase k0, fB i bF := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
      congr 1
      · rw [if_pos rfl, hface_aff k0 _ rfl, hupdF, hupdT]
      · apply Finset.prod_congr rfl; intro i hi
        have hne : i ≠ k0 := (Finset.mem_erase.mp hi).1
        rw [if_neg hne, hupdF]
    rw [hmu_split true, hmu_split false, hL_eq true, hL_eq false, hR_eq true, hR_eq false]
    simp only [Bool.false_eq_true, ↓reduceIte]; ring
  refine ⟨q', t', ht', hcard6, ?_, ?_⟩
  · have h1 := havg_eq true; simp only [↓reduceIte] at h1
    rw [h1]; simpa [BinaryReduction.Rigidity.allProb, face] using hH'
  · have h2 := havg_eq false; simp only [Bool.false_eq_true, ↓reduceIte] at h2
    rw [h2]; simpa [BinaryReduction.Rigidity.allProb, face] using hT'

/-- Realize any concrete 7-edge gate tuple `(p, e, g)` as a 5-player `(Die 5 → I, Table 5)`. -/
private def mkQ7 (p : Fin 7 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (e : Fin 7 → Die 5) : Die 5 → I :=
  fun d => if h : ∃ j : Fin 7, e j = d then ⟨p h.choose, hp h.choose⟩ else 0

private def mkT7 (e : Fin 7 → Die 5) (g : Fin 5 → (Fin 7 → Bool) → Bool) : Table 5 :=
  fun i f => if g i (fun j => if h : i ∈ (e j).val then f ⟨e j, h⟩ else false) then 1 else 0

private lemma col_mkQ7_mkT7 (p : Fin 7 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (e : Fin 7 → Die 5) (he_inj : Function.Injective e)
    (g : Fin 5 → (Fin 7 → Bool) → Bool)
    (hseen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z')
    (S5 : Finset (Fin 5)) (bl : Bool) :
    col (mkQ7 p hp e) (mkT7 e g) S5 bl =
      ∑ b : Fin 7 → Bool, mu7 p b * ∏ i ∈ S5, (if g i b = bl then (1 : ℝ) else 0) := by
  classical
  let E : Finset (Die 5) := Finset.univ.image e
  let eE : (Fin 7 → Bool) ≃ (E → Bool) :=
    { toFun := fun b d => b (Finset.mem_image.mp d.2).choose
      invFun := fun b j => b ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
      left_inv := fun b => funext fun j => by
        dsimp only; congr 1
        exact he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2)
      right_inv := fun b => funext fun ⟨d, hd⟩ => by
        dsimp only; congr 1; exact Subtype.ext ((Finset.mem_image.mp hd).choose_spec.2) }
  unfold col
  rw [avg_eq_sum_over_edges E (mkQ7 p hp e), ← Equiv.sum_comp eE]
  apply Finset.sum_congr rfl; intro b _
  have hmu : (∏ d : E, prob (mkQ7 p hp e d.1) (eE b d)) = mu7 p b := by
    let eIdx : Fin 7 ≃ E :=
      { toFun := fun j => ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
        invFun := fun d => (Finset.mem_image.mp d.2).choose
        left_inv := fun j => he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2)
        right_inv := fun d => Subtype.ext ((Finset.mem_image.mp d.2).choose_spec.2) }
    rw [← Equiv.prod_comp eIdx]; unfold mu7
    apply Finset.prod_congr rfl; intro j _
    have hq : (mkQ7 p hp e (e j) : ℝ) = p j := by
      dsimp only [mkQ7]; rw [dif_pos ⟨j, rfl⟩]
      exact congrArg p (he_inj (Exists.choose_spec (⟨j, rfl⟩ : ∃ x, e x = e j)))
    have hv : eE b (eIdx j) = b j := by
      change b (Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose = b j
      congr 1
      exact he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2)
    rw [hv]; cases b j <;> simp [prob, eIdx, hq]
  let qB : Die 5 → I := fun d => if h : d ∈ E then (if eE b ⟨d, h⟩ then 1 else 0) else mkQ7 p hp e d
  have hpure : avg qB (unanimous (mkT7 e g) S5 bl) = ∏ i ∈ S5, (if g i b = bl then (1 : ℝ) else 0) := by
    have hc (z : Outcome 5) (hz : 0 < mass qB z) :
        unanimous (mkT7 e g) S5 bl z = ∏ i ∈ S5, (if g i b = bl then (1 : ℝ) else 0) := by
      unfold unanimous; apply Finset.prod_congr rfl; intro i _
      have hge : g i (fun j => if h : i ∈ (e j).val then z (e j) else false) = g i b := by
        apply hseen; intro j hj
        rw [dif_pos hj]
        have hd : e j ∈ E := Finset.mem_image_of_mem e (Finset.mem_univ j)
        have hs := support.mp hz (e j); dsimp only [qB] at hs; rw [dif_pos hd] at hs
        have hv : eE b ⟨e j, hd⟩ = b j := by
          change b (Finset.mem_image.mp hd).choose = b j
          congr 1; exact he_inj ((Finset.mem_image.mp hd).choose_spec.2)
        rw [hv] at hs; cases hb : b j <;> cases hzj : z (e j) <;> simp [hb, hzj, prob] at hs ⊢
      dsimp only [mkT7]; rw [hge]
      cases bl <;> cases g i b <;> simp [face]
    change ∑ z, mass qB z * unanimous (mkT7 e g) S5 bl z = _
    have hs : ∑ z, mass qB z * unanimous (mkT7 e g) S5 bl z =
        ∑ z, mass qB z * ∏ i ∈ S5, (if g i b = bl then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun z _ => by
        rcases (mass_good qB z).eq_or_lt with h0 | hp'
        · rw [← h0, zero_mul, zero_mul]
        · rw [hc z hp']
    rw [hs, ← Finset.sum_mul, show ∑ z, mass qB z = 1 by simpa [avg] using avg_one qB, one_mul]
  rw [hmu, hpure]

/-! ## 3. Universal Edge Reductions (Decoding, H-Independent, T-Independent) -/

/-- Decoding-edge reduction: if `WH → z j0 = true` and `WT → z j0 = false`,
peel the 2 endpoints of `e j0` into a 3-player subset via `TriMatch.col_tri_pareto` + `equalize_many`. -/
lemma decoding_edge_le {n k : ℕ} (hmk : (n - 3) / 2 = k + 1)
    (p : Fin 7 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (e : Fin 7 → Die 5) (he_inj : Function.Injective e)
    (g : Fin 5 → (Fin 7 → Bool) → Bool)
    (hseen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z')
    (j0 : Fin 7)
    (hdecH : ∀ z, (g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) = true → z j0 = true)
    (hdecT : ∀ z, ((!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) = true → z j0 = false)
    (a : I) {w : ℝ} (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    min ((a : ℝ) ^ k * eval7 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z))
        ((1 - (a : ℝ)) ^ k * eval7 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z))) ≤ w := by
  classical
  let T3 : Finset (Fin 5) := Finset.univ \ (e j0).val
  have hT3_card : T3.card = 3 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (e j0).val)
    have he2 : (e j0).val.card = 2 := (e j0).property
    simp only [Finset.card_univ, Fintype.card_fin] at this
    change T3.card + (e j0).val.card = 5 at this; omega
  let q0 := mkQ7 p hp e
  let t0 := mkT7 e g
  -- Factor `eval7` against `prob ⟨p j0, hp j0⟩ bl * col q0 t0 T3 bl`!
  have hfac (bl : Bool) :
      eval7 p (fun z => if bl then g 0 z && g 1 z && g 2 z && g 3 z && g 4 z
                        else (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) ≤
      prob ⟨p j0, hp j0⟩ bl * col q0 t0 T3 bl := by
    rw [col_mkQ7_mkT7 p hp e he_inj g hseen T3 bl]
    have hpt (z : Fin 7 → Bool) :
        (if (if bl then g 0 z && g 1 z && g 2 z && g 3 z && g 4 z
             else (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) then (1 : ℝ) else 0) ≤
        (if z j0 = bl then (1 : ℝ) else 0) * ∏ i ∈ T3, (if g i z = bl then (1 : ℝ) else 0) := by
      by_cases h1 : (if bl then g 0 z && g 1 z && g 2 z && g 3 z && g 4 z
                     else (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) = true
      · rw [if_pos h1]
        have hz0 : z j0 = bl := by
          cases bl
          · simp only [Bool.false_eq_true, ↓reduceIte] at h1; exact hdecT z h1
          · simp only [↓reduceIte] at h1; exact hdecH z h1
        rw [if_pos hz0, one_mul, Finset.prod_eq_one]; intro i _
        cases bl <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h1
        · fin_cases i <;> simp [h1]
        · fin_cases i <;> simp [h1]
      · rw [if_neg h1]
        exact mul_nonneg (by split_ifs <;> norm_num) (Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num)
    have h1 : eval7 p (fun z => if bl then g 0 z && g 1 z && g 2 z && g 3 z && g 4 z
                                else (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) ≤
        ∑ z : Fin 7 → Bool, mu7 p z * ((if z j0 = bl then (1 : ℝ) else 0) * ∏ i ∈ T3, (if g i z = bl then (1 : ℝ) else 0)) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (mu7_nonneg hp z)
    refine h1.trans_eq ?_
    -- Split `z` at coordinate `j0`: `∏ i ∈ T3` is independent of `z j0`!
    let eS : (Bool × ({j : Fin 7 // j ≠ j0} → Bool)) ≃ (Fin 7 → Bool) :=
      { toFun := fun ⟨b0, br⟩ j => if h : j = j0 then b0 else br ⟨j, h⟩
        invFun := fun z => (z j0, fun j => z j.1)
        left_inv := fun ⟨b0, br⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj])
        right_inv := fun z => funext fun j => by by_cases h : j = j0 <;> simp [h] }
    have hindep (br : {j : Fin 7 // j ≠ j0} → Bool) (x : Bool) :
        ∏ i ∈ T3, (if g i (eS (x, br)) = bl then (1 : ℝ) else 0) =
        ∏ i ∈ T3, (if g i (eS (false, br)) = bl then (1 : ℝ) else 0) := by
      apply Finset.prod_congr rfl; intro i hi
      have hni : i ∉ (e j0).val := (Finset.mem_sdiff.mp hi).2
      rw [hseen i (eS (x, br)) (eS (false, br)) fun j hj => by
        have hne : j ≠ j0 := fun h => hni (h ▸ hj)
        simp [eS, hne]]
    have hmu_sp (x : Bool) (br : {j : Fin 7 // j ≠ j0} → Bool) :
        mu7 p (eS (x, br)) = (if x then p j0 else 1 - p j0) *
          ∏ j : {j : Fin 7 // j ≠ j0}, (if br j then p j.1 else 1 - p j.1) := by
      unfold mu7
      rw [← Finset.mul_prod_erase Finset.univ (fun j => if eS (x, br) j then p j else 1 - p j) (Finset.mem_univ j0)]
      congr 1
      · simp [eS]
      · rw [← Finset.prod_coe_sort (Finset.univ.erase j0)]
        let eEr : {j : Fin 7 // j ≠ j0} ≃ ↥(Finset.univ.erase j0) :=
          { toFun := fun j => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
            invFun := fun j => ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [← Equiv.prod_comp eEr]; apply Finset.prod_congr rfl; intro ⟨j, hj⟩ _; simp [eEr, eS, hj]
    rw [← Equiv.sum_comp eS, ← Equiv.sum_comp eS, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_bool, Fintype.sum_bool, mul_add, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro br _
    rw [hmu_sp true br, hmu_sp false br, hindep br true]
    cases bl <;> simp [eS, prob] <;> ring
  have hH_le : eval7 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) ≤
      prob ⟨p j0, hp j0⟩ true * col q0 t0 T3 true := by simpa using hfac true
  have hT_le : eval7 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) ≤
      prob ⟨p j0, hp j0⟩ false * col q0 t0 T3 false := by simpa using hfac false
  obtain ⟨u, hu⟩ := equalize_many a ⟨p j0, hp j0⟩ k 1
  have huH : (a : ℝ) ^ k * p j0 ≤ (u : ℝ) ^ (k + 1) := by simpa [prob] using hu true
  have huT : (1 - (a : ℝ)) ^ k * (1 - p j0) ≤ (1 - (u : ℝ)) ^ (k + 1) := by simpa [prob] using hu false
  have h1H : (a : ℝ) ^ k * eval7 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) ≤
      (u : ℝ) ^ (k + 1) * col q0 t0 T3 true := by
    calc (a : ℝ) ^ k * eval7 p _
        ≤ (a : ℝ) ^ k * (p j0 * col q0 t0 T3 true) :=
          mul_le_mul_of_nonneg_left (by simpa [prob] using hH_le) (pow_nonneg a.property.1 k)
      _ = ((a : ℝ) ^ k * p j0) * col q0 t0 T3 true := by ring
      _ ≤ (u : ℝ) ^ (k + 1) * col q0 t0 T3 true := mul_le_mul_of_nonneg_right huH (col_nn _ _ _ _)
  have h1T : (1 - (a : ℝ)) ^ k * eval7 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) ≤
      (1 - (u : ℝ)) ^ (k + 1) * col q0 t0 T3 false := by
    calc (1 - (a : ℝ)) ^ k * eval7 p _
        ≤ (1 - (a : ℝ)) ^ k * ((1 - p j0) * col q0 t0 T3 false) :=
          mul_le_mul_of_nonneg_left (by simpa [prob] using hT_le) (pow_nonneg (sub_nonneg.mpr a.property.2) k)
      _ = ((1 - (a : ℝ)) ^ k * (1 - p j0)) * col q0 t0 T3 false := by ring
      _ ≤ (1 - (u : ℝ)) ^ (k + 1) * col q0 t0 T3 false := mul_le_mul_of_nonneg_right huT (col_nn _ _ _ _)
  obtain ⟨x, hx, htri⟩ := col_tri_pareto q0 t0 hT3_card
  rw [hmk] at hw
  apply (min_le_min h1H h1T).trans
  rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hmem : min (x ^ 3 * (u : ℝ) ^ (k + 1)) ((1 - x) ^ 2 * (1 + 2 * x) * (1 - (u : ℝ)) ^ (k + 1)) ∈
        groupPairsValues (k + 1) := by
      refine ⟨1 - x, ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩, (u : ℝ), u.property, ?_⟩
      congr 1 <;> ring
    calc min ((u : ℝ) ^ (k + 1) * col q0 t0 T3 true) ((1 - (u : ℝ)) ^ (k + 1) * col q0 t0 T3 false)
        ≤ min ((u : ℝ) ^ (k + 1) * x ^ 3) ((1 - (u : ℝ)) ^ (k + 1) * ((1 - x) ^ 2 * (1 + 2 * x))) :=
          min_le_min (mul_le_mul_of_nonneg_left h1 (pow_nonneg u.property.1 _))
            (mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.mpr u.property.2) _))
      _ = min (x ^ 3 * (u : ℝ) ^ (k + 1)) ((1 - x) ^ 2 * (1 + 2 * x) * (1 - (u : ℝ)) ^ (k + 1)) := by
          congr 1 <;> ring
      _ ≤ w := hw.2 hmem
  · have hmem : min (x ^ 3 * (1 - (u : ℝ)) ^ (k + 1)) ((1 - x) ^ 2 * (1 + 2 * x) * (u : ℝ) ^ (k + 1)) ∈
        groupPairsValues (k + 1) := by
      refine ⟨1 - x, ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩,
        1 - (u : ℝ), ⟨sub_nonneg.mpr u.property.2, sub_le_self _ u.property.1⟩, ?_⟩
      congr 1 <;> ring
    calc min ((u : ℝ) ^ (k + 1) * col q0 t0 T3 true) ((1 - (u : ℝ)) ^ (k + 1) * col q0 t0 T3 false)
        ≤ min ((u : ℝ) ^ (k + 1) * ((1 - x) ^ 2 * (1 + 2 * x))) ((1 - (u : ℝ)) ^ (k + 1) * x ^ 3) :=
          min_le_min (mul_le_mul_of_nonneg_left h1 (pow_nonneg u.property.1 _))
            (mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.mpr u.property.2) _))
      _ = min (x ^ 3 * (1 - (u : ℝ)) ^ (k + 1)) ((1 - x) ^ 2 * (1 + 2 * x) * (u : ℝ) ^ (k + 1)) := by
          rw [min_comm]; congr 1 <;> ring
      _ ≤ w := hw.2 hmem

private lemma prod_five_bool_H (b0 b1 b2 b3 b4 : Bool) :
    (if b0 = true then (1 : ℝ) else 0) * (if b1 = true then 1 else 0) *
    (if b2 = true then 1 else 0) * (if b3 = true then 1 else 0) *
    (if b4 = true then 1 else 0) = if (b0 && b1 && b2 && b3 && b4) = true then 1 else 0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp

private lemma prod_five_bool_T (b0 b1 b2 b3 b4 : Bool) :
    (if b0 = false then (1 : ℝ) else 0) * (if b1 = false then 1 else 0) *
    (if b2 = false then 1 else 0) * (if b3 = false then 1 else 0) *
    (if b4 = false then 1 else 0) = if ((!b0) && (!b1) && (!b2) && (!b3) && (!b4)) = true then 1 else 0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp

/-- `H`-independent edge reduction: freezing `p j0 := 0` keeps `H` unchanged, increases `T`,
and kills edge `j0` (`≤ 6` live edges → `lift_bin5_floorPay_le`). -/
lemma indepH_edge_le {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n) (h5k : n = 5 + 2 * k)
    (p : Fin 7 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (e : Fin 7 → Die 5) (he_inj : Function.Injective e)
    (g : Fin 5 → (Fin 7 → Bool) → Bool)
    (hg_mono : ∀ i z z', (∀ j, z j = true → z' j = true) → g i z = true → g i z' = true)
    (hseen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z')
    (j0 : Fin 7)
    (hindH : ∀ z, (g 0 (Function.update z j0 false) && g 1 (Function.update z j0 false) &&
                   g 2 (Function.update z j0 false) && g 3 (Function.update z j0 false) &&
                   g 4 (Function.update z j0 false)) =
                  (g 0 (Function.update z j0 true) && g 1 (Function.update z j0 true) &&
                   g 2 (Function.update z j0 true) && g 3 (Function.update z j0 true) &&
                   g 4 (Function.update z j0 true)))
    (a : I) {w : ℝ} (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    min ((a : ℝ) ^ k * eval7 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z))
        ((1 - (a : ℝ)) ^ k * eval7 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z))) ≤ w := by
  classical
  let p' : Fin 7 → ℝ := Function.update p j0 0
  have hp' : ∀ j, p' j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
    by_cases h : j = j0
    · subst h; simp [p']
    · simp only [p', Function.update_of_ne h]; exact hp j
  let q' := mkQ7 p' hp' e
  let t' := mkT7 e g
  have hlive6 : (live q').card ≤ 6 := by
    have hsub : live q' ⊆ (Finset.univ.image e).erase (e j0) := by
      intro d hd
      rw [mem_live] at hd
      by_cases hex : ∃ j : Fin 7, e j = d
      · obtain ⟨j, rfl⟩ := hex
        have hj0 : j ≠ j0 := by
          intro hj; rw [hj] at hd
          dsimp only [q', mkQ7] at hd; rw [dif_pos ⟨j0, rfl⟩] at hd
          have hch : (⟨j0, rfl⟩ : ∃ x, e x = e j0).choose = j0 :=
            he_inj (Exists.choose_spec (⟨j0, rfl⟩ : ∃ x, e x = e j0))
          simp only [Subtype.coe_mk] at hd; rw [hch] at hd; simp [p'] at hd
        exact Finset.mem_erase.mpr ⟨fun he => hj0 (he_inj he), Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
      · dsimp only [q', mkQ7] at hd; rw [dif_neg hex] at hd; norm_num at hd
    have hcard : ((Finset.univ.image e).erase (e j0)).card = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem e (Finset.mem_univ j0)),
          Finset.card_image_of_injective _ he_inj]; simp
    exact (Finset.card_le_card hsub).trans hcard.le
  -- Split `eval7` on coordinate `j0`!
  let eS : (Bool × ({j : Fin 7 // j ≠ j0} → Bool)) ≃ (Fin 7 → Bool) :=
    { toFun := fun ⟨b0, br⟩ j => if h : j = j0 then b0 else br ⟨j, h⟩
      invFun := fun z => (z j0, fun j => z j.1)
      left_inv := fun ⟨b0, br⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj])
      right_inv := fun z => funext fun j => by by_cases h : j = j0 <;> simp [h] }
  have hmu_sp (q : Fin 7 → ℝ) (x : Bool) (br : {j : Fin 7 // j ≠ j0} → Bool) :
      mu7 q (eS (x, br)) = (if x then q j0 else 1 - q j0) *
        ∏ j : {j : Fin 7 // j ≠ j0}, (if br j then q j.1 else 1 - q j.1) := by
    unfold mu7
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if eS (x, br) j then q j else 1 - q j) (Finset.mem_univ j0)]
    congr 1
    · simp [eS]
    · rw [← Finset.prod_coe_sort (Finset.univ.erase j0)]
      let eEr : {j : Fin 7 // j ≠ j0} ≃ ↥(Finset.univ.erase j0) :=
        { toFun := fun j => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
          invFun := fun j => ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [← Equiv.prod_comp eEr]; apply Finset.prod_congr rfl; intro ⟨j, hj⟩ _; simp [eEr, eS, hj]
  have hrest_eq (br : {j : Fin 7 // j ≠ j0} → Bool) :
      (∏ j : {j : Fin 7 // j ≠ j0}, if br j then p' j.1 else 1 - p' j.1) =
      ∏ j : {j : Fin 7 // j ≠ j0}, if br j then p j.1 else 1 - p j.1 :=
    Finset.prod_congr rfl fun ⟨j, hj⟩ _ => by simp [p', Function.update_of_ne hj]
  have hH_le : eval7 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) ≤ headPoly q' t' := by
    have hqH : headPoly q' t' = eval7 p' (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) := by
      have := col_mkQ7_mkT7 p' hp' e he_inj g hseen Finset.univ true
      change col q' t' Finset.univ true = _; rw [this]; unfold eval7
      apply Finset.sum_congr rfl; intro b _; congr 1
      dsimp only
      rw [Fin.prod_univ_five]
      first | exact prod_five_bool_H _ _ _ _ _ | exact prod_five_bool_T _ _ _ _ _
    rw [hqH]; apply le_of_eq; unfold eval7
    rw [← Equiv.sum_comp eS, ← Equiv.sum_comp eS, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_bool, Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro br _
    rw [hmu_sp p true br, hmu_sp p false br, hmu_sp p' true br, hmu_sp p' false br, hrest_eq br]
    have hF_eq : eS (false, br) = Function.update (eS (false, br)) j0 false := funext fun j => by by_cases h : j = j0 <;> simp [h, eS]
    have hT_eq : eS (true, br) = Function.update (eS (false, br)) j0 true := funext fun j => by by_cases h : j = j0 <;> simp [h, eS]
    have hind := hindH (eS (false, br))
    rw [← hF_eq, ← hT_eq] at hind
    dsimp only; simp only [hind, p', Function.update_self, Bool.false_eq_true, ↓reduceIte]; ring
  have hT_le : eval7 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) ≤ tailPoly q' t' := by
    have hqT : tailPoly q' t' = eval7 p' (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) := by
      have := col_mkQ7_mkT7 p' hp' e he_inj g hseen Finset.univ false
      change col q' t' Finset.univ false = _; rw [this]; unfold eval7
      apply Finset.sum_congr rfl; intro b _; congr 1
      dsimp only
      rw [Fin.prod_univ_five]
      first | exact prod_five_bool_H _ _ _ _ _ | exact prod_five_bool_T _ _ _ _ _
    rw [hqT]; unfold eval7
    rw [← Equiv.sum_comp eS, ← Equiv.sum_comp eS, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_bool, Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro br _
    rw [hmu_sp p true br, hmu_sp p false br, hmu_sp p' true br, hmu_sp p' false br, hrest_eq br]
    simp only [p', Function.update_self, Bool.false_eq_true, ↓reduceIte, sub_zero, zero_mul, one_mul, zero_add]
    have hprod_nn : 0 ≤ ∏ j : {j : Fin 7 // j ≠ j0}, (if br j then p j.1 else 1 - p j.1) :=
      Finset.prod_nonneg fun ⟨j, _⟩ _ => by cases br ⟨j, _⟩; exact sub_nonneg.mpr (hp j).2; exact (hp j).1
    have hmono_T : (if (!g 0 (eS (true, br))) && (!g 1 (eS (true, br))) && (!g 2 (eS (true, br))) &&
                       (!g 3 (eS (true, br))) && (!g 4 (eS (true, br))) then (1 : ℝ) else 0) ≤
                   (if (!g 0 (eS (false, br))) && (!g 1 (eS (false, br))) && (!g 2 (eS (false, br))) &&
                       (!g 3 (eS (false, br))) && (!g 4 (eS (false, br))) then (1 : ℝ) else 0) := by
      have hle_b : ∀ j, eS (false, br) j = true → eS (true, br) j = true := fun j hj => by
        by_cases h : j = j0
        · subst h; simp [eS]
        · simpa [eS, h] using hj
      have hgi (i : Fin 5) : g i (eS (true, br)) = false → g i (eS (false, br)) = false := fun hf => by
        cases h : g i (eS (false, br))
        · rfl
        · exfalso; have := hg_mono i _ _ hle_b h; rw [hf] at this; exact Bool.false_ne_true this
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 ⊢
        exact ⟨⟨⟨⟨hgi 0 h1.1.1.1.1, hgi 1 h1.1.1.1.2⟩, hgi 2 h1.1.1.2⟩, hgi 3 h1.1.2⟩, hgi 4 h1.2⟩
      · norm_num
      · exact le_rfl
    have hp0 := (hp j0).1
    nlinarith [mul_nonneg hp0 hprod_nn, hmono_T]
  exact (min_le_min (mul_le_mul_of_nonneg_left hH_le (pow_nonneg a.property.1 k))
    (mul_le_mul_of_nonneg_left hT_le (pow_nonneg (sub_nonneg.mpr a.property.2) k))).trans
    (lift_bin5_floorPay_le ho hn h5k q' t' hlive6 a hw)

/-- `T`-independent edge reduction: freezing `p j0 := 1` keeps `T` unchanged, increases `H`,
and kills edge `j0` (`≤ 6` live edges → `lift_bin5_floorPay_le`). -/
lemma indepT_edge_le {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n) (h5k : n = 5 + 2 * k)
    (p : Fin 7 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (e : Fin 7 → Die 5) (he_inj : Function.Injective e)
    (g : Fin 5 → (Fin 7 → Bool) → Bool)
    (hg_mono : ∀ i z z', (∀ j, z j = true → z' j = true) → g i z = true → g i z' = true)
    (hseen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z')
    (j0 : Fin 7)
    (hindT : ∀ z, ((!g 0 (Function.update z j0 false)) && (!g 1 (Function.update z j0 false)) &&
                   (!g 2 (Function.update z j0 false)) && (!g 3 (Function.update z j0 false)) &&
                   (!g 4 (Function.update z j0 false))) =
                  ((!g 0 (Function.update z j0 true)) && (!g 1 (Function.update z j0 true)) &&
                   (!g 2 (Function.update z j0 true)) && (!g 3 (Function.update z j0 true)) &&
                   (!g 4 (Function.update z j0 true))))
    (a : I) {w : ℝ} (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    min ((a : ℝ) ^ k * eval7 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z))
        ((1 - (a : ℝ)) ^ k * eval7 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z))) ≤ w := by
  classical
  let p' : Fin 7 → ℝ := Function.update p j0 1
  have hp' : ∀ j, p' j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
    by_cases h : j = j0
    · subst h; simp [p']
    · simp only [p', Function.update_of_ne h]; exact hp j
  let q' := mkQ7 p' hp' e
  let t' := mkT7 e g
  have hlive6 : (live q').card ≤ 6 := by
    have hsub : live q' ⊆ (Finset.univ.image e).erase (e j0) := by
      intro d hd
      rw [mem_live] at hd
      by_cases hex : ∃ j : Fin 7, e j = d
      · obtain ⟨j, rfl⟩ := hex
        have hj0 : j ≠ j0 := by
          intro hj; rw [hj] at hd
          dsimp only [q', mkQ7] at hd; rw [dif_pos ⟨j0, rfl⟩] at hd
          have hch : (⟨j0, rfl⟩ : ∃ x, e x = e j0).choose = j0 :=
            he_inj (Exists.choose_spec (⟨j0, rfl⟩ : ∃ x, e x = e j0))
          simp only [Subtype.coe_mk] at hd; rw [hch] at hd; simp [p'] at hd
        exact Finset.mem_erase.mpr ⟨fun he => hj0 (he_inj he), Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
      · dsimp only [q', mkQ7] at hd; rw [dif_neg hex] at hd; norm_num at hd
    have hcard : ((Finset.univ.image e).erase (e j0)).card = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem e (Finset.mem_univ j0)),
          Finset.card_image_of_injective _ he_inj]; simp
    exact (Finset.card_le_card hsub).trans hcard.le
  let eS : (Bool × ({j : Fin 7 // j ≠ j0} → Bool)) ≃ (Fin 7 → Bool) :=
    { toFun := fun ⟨b0, br⟩ j => if h : j = j0 then b0 else br ⟨j, h⟩
      invFun := fun z => (z j0, fun j => z j.1)
      left_inv := fun ⟨b0, br⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj])
      right_inv := fun z => funext fun j => by by_cases h : j = j0 <;> simp [h] }
  have hmu_sp (q : Fin 7 → ℝ) (x : Bool) (br : {j : Fin 7 // j ≠ j0} → Bool) :
      mu7 q (eS (x, br)) = (if x then q j0 else 1 - q j0) *
        ∏ j : {j : Fin 7 // j ≠ j0}, (if br j then q j.1 else 1 - q j.1) := by
    unfold mu7
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if eS (x, br) j then q j else 1 - q j) (Finset.mem_univ j0)]
    congr 1
    · simp [eS]
    · rw [← Finset.prod_coe_sort (Finset.univ.erase j0)]
      let eEr : {j : Fin 7 // j ≠ j0} ≃ ↥(Finset.univ.erase j0) :=
        { toFun := fun j => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
          invFun := fun j => ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [← Equiv.prod_comp eEr]; apply Finset.prod_congr rfl; intro ⟨j, hj⟩ _; simp [eEr, eS, hj]
  have hrest_eq (br : {j : Fin 7 // j ≠ j0} → Bool) :
      (∏ j : {j : Fin 7 // j ≠ j0}, if br j then p' j.1 else 1 - p' j.1) =
      ∏ j : {j : Fin 7 // j ≠ j0}, if br j then p j.1 else 1 - p j.1 :=
    Finset.prod_congr rfl fun ⟨j, hj⟩ _ => by simp [p', Function.update_of_ne hj]
  have hH_le : eval7 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) ≤ headPoly q' t' := by
    have hqH : headPoly q' t' = eval7 p' (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) := by
      have := col_mkQ7_mkT7 p' hp' e he_inj g hseen Finset.univ true
      change col q' t' Finset.univ true = _; rw [this]; unfold eval7
      apply Finset.sum_congr rfl; intro b _; congr 1
      dsimp only
      rw [Fin.prod_univ_five]
      first | exact prod_five_bool_H _ _ _ _ _ | exact prod_five_bool_T _ _ _ _ _
    rw [hqH]; unfold eval7
    rw [← Equiv.sum_comp eS, ← Equiv.sum_comp eS, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_bool, Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro br _
    rw [hmu_sp p true br, hmu_sp p false br, hmu_sp p' true br, hmu_sp p' false br, hrest_eq br]
    simp only [p', Function.update_self, Bool.false_eq_true, ↓reduceIte, sub_self, zero_mul, one_mul, add_zero]
    have hprod_nn : 0 ≤ ∏ j : {j : Fin 7 // j ≠ j0}, (if br j then p j.1 else 1 - p j.1) :=
      Finset.prod_nonneg fun ⟨j, _⟩ _ => by cases br ⟨j, _⟩; exact sub_nonneg.mpr (hp j).2; exact (hp j).1
    have hmono_H : (if g 0 (eS (false, br)) && g 1 (eS (false, br)) && g 2 (eS (false, br)) &&
                       g 3 (eS (false, br)) && g 4 (eS (false, br)) then (1 : ℝ) else 0) ≤
                   (if g 0 (eS (true, br)) && g 1 (eS (true, br)) && g 2 (eS (true, br)) &&
                       g 3 (eS (true, br)) && g 4 (eS (true, br)) then (1 : ℝ) else 0) := by
      have hle_b : ∀ j, eS (false, br) j = true → eS (true, br) j = true := fun j hj => by
        by_cases h : j = j0
        · subst h; simp [eS]
        · simpa [eS, h] using hj
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        simp only [Bool.and_eq_true] at h1 ⊢
        exact ⟨⟨⟨⟨hg_mono 0 _ _ hle_b h1.1.1.1.1, hg_mono 1 _ _ hle_b h1.1.1.1.2⟩,
          hg_mono 2 _ _ hle_b h1.1.1.2⟩, hg_mono 3 _ _ hle_b h1.1.2⟩, hg_mono 4 _ _ hle_b h1.2⟩
      · norm_num
      · exact le_rfl
    have hp1 := sub_nonneg.mpr (hp j0).2
    nlinarith [mul_nonneg hp1 hprod_nn, hmono_H]
  have hT_le : eval7 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) ≤ tailPoly q' t' := by
    have hqT : tailPoly q' t' = eval7 p' (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) := by
      have := col_mkQ7_mkT7 p' hp' e he_inj g hseen Finset.univ false
      change col q' t' Finset.univ false = _; rw [this]; unfold eval7
      apply Finset.sum_congr rfl; intro b _; congr 1
      dsimp only
      rw [Fin.prod_univ_five]
      first | exact prod_five_bool_H _ _ _ _ _ | exact prod_five_bool_T _ _ _ _ _
    rw [hqT]; apply le_of_eq; unfold eval7
    rw [← Equiv.sum_comp eS, ← Equiv.sum_comp eS, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_bool, Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro br _
    rw [hmu_sp p true br, hmu_sp p false br, hmu_sp p' true br, hmu_sp p' false br, hrest_eq br]
    have hF_eq : eS (false, br) = Function.update (eS (false, br)) j0 false := funext fun j => by by_cases h : j = j0 <;> simp [h, eS]
    have hT_eq : eS (true, br) = Function.update (eS (false, br)) j0 true := funext fun j => by by_cases h : j = j0 <;> simp [h, eS]
    have hind := hindT (eS (false, br))
    rw [← hF_eq, ← hT_eq] at hind
    dsimp only; simp only [hind, p', Function.update_self, Bool.false_eq_true, ↓reduceIte]; ring
  exact (min_le_min (mul_le_mul_of_nonneg_left hH_le (pow_nonneg a.property.1 k))
    (mul_le_mul_of_nonneg_left hT_le (pow_nonneg (sub_nonneg.mpr a.property.2) k))).trans
    (lift_bin5_floorPay_le ho hn h5k q' t' hlive6 a hw)

/-! ## 4. Monotone Gate Enumeration Completeness & Witness Table Soundness -/

private def isMonoMask (d m : ℕ) : Bool :=
  (List.range (2 ^ d)).all fun x =>
    (List.range d).all fun b =>
      if (x &&& (2 ^ b)) == 0 && m.testBit x then m.testBit (x ||| (2 ^ b)) else true

private def isEssMask (d m : ℕ) : Bool :=
  (List.range d).all fun b =>
    (List.range (2 ^ d)).any fun x =>
      (x &&& (2 ^ b)) == 0 && (m.testBit x != m.testBit (x ||| (2 ^ b)))

private lemma f2List_complete :
    (List.range 16).all (fun m => if isMonoMask 2 m && isEssMask 2 m then f2List.contains m else true) = true := by
  decide

set_option maxRecDepth 4000 in
private lemma mono3List_complete :
    (List.range 256).all (fun m => if isMonoMask 3 m then mono3List.contains m else true) = true := by
  decide

set_option maxRecDepth 4000 in
private lemma f3List_complete :
    mono3List.all (fun m => if isEssMask 3 m then f3List.contains m else true) = true := by
  decide

set_option maxRecDepth 4000 in
private lemma f4List_complete :
    mono3List.all (fun mLo =>
      mono3List.all fun mHi =>
        if (mLo &&& mHi) == mLo && isEssMask 4 (mLo + 256 * mHi) then
          f4List.contains (mLo + 256 * mHi)
        else true) = true := by
  decide

/-- Computational lifting of 2/3/4-input Boolean masks to 128-bit edge-assignment masks. -/
private def lift2 (e0 e1 m : ℕ) : ℕ :=
  (List.range 128).foldl (fun acc z =>
    let idx := ((z / 2 ^ e0) &&& 1) + 2 * ((z / 2 ^ e1) &&& 1)
    if m.testBit idx then acc ||| (2 ^ z) else acc) 0

private def lift3 (e0 e1 e2 m : ℕ) : ℕ :=
  (List.range 128).foldl (fun acc z =>
    let idx := ((z / 2 ^ e0) &&& 1) + 2 * ((z / 2 ^ e1) &&& 1) + 4 * ((z / 2 ^ e2) &&& 1)
    if m.testBit idx then acc ||| (2 ^ z) else acc) 0

private def lift4 (e0 e1 e2 e3 m : ℕ) : ℕ :=
  (List.range 128).foldl (fun acc z =>
    let idx := ((z / 2 ^ e0) &&& 1) + 2 * ((z / 2 ^ e1) &&& 1) + 4 * ((z / 2 ^ e2) &&& 1) + 8 * ((z / 2 ^ e3) &&& 1)
    if m.testBit idx then acc ||| (2 ^ z) else acc) 0

private def aut0Perm : ℕ → Fin 7 → Fin 7
  | 0 => id
  | _ => fun e => match e with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 6 | 6 => 5

private def aut1Perm : ℕ → Fin 7 → Fin 7
  | 0 => id
  | 1 => fun e => match e with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 2 | 5 => 5 | 6 => 6
  | 2 => fun e => match e with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 6 | 6 => 5
  | _ => fun e => match e with | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 6 | 6 => 5

private def pullbackMask (ep : Fin 7 → Fin 7) (fl : Bool) (orb : ℕ) : ℕ :=
  (List.range 128).foldl (fun acc z =>
    let z2 :=
      (List.finRange 7).foldl (fun a e =>
        let bit := (z / 2 ^ e.val) &&& 1
        let bit' := if fl then 1 - bit else bit
        a ||| (bit' * 2 ^ (ep e).val)) 0
    if orb.testBit z2 then acc ||| (2 ^ z) else acc) 0

set_option maxRecDepth 4000 in
private lemma g0V0_eq : g0V0 = f4List.map (lift4 0 1 2 3) := by decide
set_option maxRecDepth 4000 in
private lemma g0V1_eq : g0V1 = f3List.map (lift3 0 4 5) := by decide
set_option maxRecDepth 4000 in
private lemma g0V2_eq : g0V2 = f3List.map (lift3 1 4 6) := by decide
set_option maxRecDepth 4000 in
private lemma g0V3_eq : g0V3 = lift2 2 5 8 := by decide
set_option maxRecDepth 4000 in
private lemma g0V4_eq : g0V4 = f2List.map (lift2 3 6) := by decide
set_option maxRecDepth 4000 in
private lemma g0Slices_fst : g0Slices.map Prod.fst = g0V0 := by decide

set_option maxRecDepth 4000 in
private lemma g1V0_eq : g1V0 = f3List.map (lift3 0 1 2) := by decide
set_option maxRecDepth 4000 in
private lemma g1V1_eq : g1V1 = f3List.map (lift3 0 3 4) := by decide
set_option maxRecDepth 4000 in
private lemma g1V2_eq : g1V2 = f3List.map (lift3 1 3 5) := by decide
set_option maxRecDepth 4000 in
private lemma g1V3_eq : g1V3 = f3List.map (lift3 2 4 6) := by decide
set_option maxRecDepth 4000 in
private lemma g1V4_eq : g1V4 = lift2 5 6 8 := by decide
set_option maxRecDepth 4000 in
private lemma g1Slices_fst : g1Slices.map (fun x => (x.1, x.2.1)) =
    g1V0.flatMap (fun v0 => g1V1.map fun v1 => (v0, v1)) := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private lemma g0PbTree_valid :
    (List.range 84).all (fun k =>
      let sym := k / 21
      let oi := k % 21
      let ep := aut0Perm (sym % 2)
      let fl := (sym / 2) == 1
      let o := g0OrbsRaw.getD oi (0, 0)
      let pH := pullbackMask ep fl (if fl then o.2 else o.1)
      let pT := pullbackMask ep fl (if fl then o.1 else o.2)
      g0PbTree.get k == (pH, pT)) = true := by decide

private def g1PbCheck (k : ℕ) : Bool :=
  let sym := k / 36
  let oi := k % 36
  let ep := aut1Perm (sym % 4)
  let fl := (sym / 4) == 1
  let o := g1OrbsRaw.getD oi (0, 0)
  let pH := pullbackMask ep fl (if fl then o.2 else o.1)
  let pT := pullbackMask ep fl (if fl then o.1 else o.2)
  g1PbTree.get k == (pH, pT)

set_option maxRecDepth 4000 in
private lemma g1PbTree_valid_0 : (List.range 36).all (fun i => g1PbCheck i) = true := by decide
set_option maxRecDepth 4000 in
private lemma g1PbTree_valid_1 : (List.range 36).all (fun i => g1PbCheck (36 + i)) = true := by decide
set_option maxRecDepth 4000 in
private lemma g1PbTree_valid_2 : (List.range 36).all (fun i => g1PbCheck (72 + i)) = true := by decide
set_option maxRecDepth 4000 in
private lemma g1PbTree_valid_3 : (List.range 36).all (fun i => g1PbCheck (108 + i)) = true := by decide
set_option maxRecDepth 4000 in
private lemma g1PbTree_valid_4 : (List.range 36).all (fun i => g1PbCheck (144 + i)) = true := by decide
set_option maxRecDepth 4000 in
private lemma g1PbTree_valid_5 : (List.range 36).all (fun i => g1PbCheck (180 + i)) = true := by decide
set_option maxRecDepth 4000 in
private lemma g1PbTree_valid_6 : (List.range 36).all (fun i => g1PbCheck (216 + i)) = true := by decide
set_option maxRecDepth 4000 in
private lemma g1PbTree_valid_7 : (List.range 36).all (fun i => g1PbCheck (252 + i)) = true := by decide

private lemma g1PbTree_valid :
    (List.range 288).all (fun k =>
      let sym := k / 36
      let oi := k % 36
      let ep := aut1Perm (sym % 4)
      let fl := (sym / 4) == 1
      let o := g1OrbsRaw.getD oi (0, 0)
      let pH := pullbackMask ep fl (if fl then o.2 else o.1)
      let pT := pullbackMask ep fl (if fl then o.1 else o.2)
      g1PbTree.get k == (pH, pT)) = true := by
  rw [List.all_eq_true]; intro k hk
  rw [List.mem_range] at hk
  change g1PbCheck k = true
  have hsub : k / 36 < 8 := by omega
  have hrem : k % 36 < 36 := Nat.mod_lt k (by decide)
  have hdiv : 36 * (k / 36) + k % 36 = k := Nat.div_add_mod k 36
  have hq := k / 36
  generalize hqv : k / 36 = q at hsub hdiv
  interval_cases q
  · have hk' : k % 36 = k := by omega
    rw [← hk']; exact List.all_eq_true.mp g1PbTree_valid_0 (k % 36) (List.mem_range.mpr hrem)
  · have hk' : 36 + k % 36 = k := by omega
    rw [← hk']; exact List.all_eq_true.mp g1PbTree_valid_1 (k % 36) (List.mem_range.mpr hrem)
  · have hk' : 72 + k % 36 = k := by omega
    rw [← hk']; exact List.all_eq_true.mp g1PbTree_valid_2 (k % 36) (List.mem_range.mpr hrem)
  · have hk' : 108 + k % 36 = k := by omega
    rw [← hk']; exact List.all_eq_true.mp g1PbTree_valid_3 (k % 36) (List.mem_range.mpr hrem)
  · have hk' : 144 + k % 36 = k := by omega
    rw [← hk']; exact List.all_eq_true.mp g1PbTree_valid_4 (k % 36) (List.mem_range.mpr hrem)
  · have hk' : 180 + k % 36 = k := by omega
    rw [← hk']; exact List.all_eq_true.mp g1PbTree_valid_5 (k % 36) (List.mem_range.mpr hrem)
  · have hk' : 216 + k % 36 = k := by omega
    rw [← hk']; exact List.all_eq_true.mp g1PbTree_valid_6 (k % 36) (List.mem_range.mpr hrem)
  · have hk' : 252 + k % 36 = k := by omega
    rw [← hk']; exact List.all_eq_true.mp g1PbTree_valid_7 (k % 36) (List.mem_range.mpr hrem)

set_option maxRecDepth 4000 in
private lemma g0PbTree_oob :
    (List.range 106).all (fun k => if k < 84 then true else g0PbTree.get k == (0, 0)) = true := by decide

set_option maxRecDepth 4000 in
private lemma g1PbTree_oob :
    (List.range 490).all (fun k => if k < 288 then true else g1PbTree.get k == (0, 0)) = true := by decide

private lemma testBit_foldl_or (P : ℕ → Bool) (r : ℕ) :
    ((List.range 128).foldl (fun acc z => if P z then acc ||| (2 ^ z) else acc) 0).testBit r =
    (decide (r < 128) && P r) := by
  have hgen : ∀ (l : List ℕ) (acc : ℕ),
      (l.foldl (fun a z => if P z then a ||| (2 ^ z) else a) acc).testBit r =
      (acc.testBit r || (decide (r ∈ l) && P r)) := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc; simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      cases hPx : P x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hrx : r = x
        · subst hrx; simp [hPx]
        · simp [hrx]
      · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow]
        by_cases hrx : r = x
        · subst hrx; simp [hPx]
        · have hne : x ≠ r := fun h => hrx h.symm
          simp [hrx, hne]
  rw [hgen, Nat.zero_testBit, Bool.false_or]
  simp [List.mem_range]

private lemma testBit_bits7_lt (u : Fin 7 → Bool) : bits7 u < 128 := by
  unfold bits7; cases u 0 <;> cases u 1 <;> cases u 2 <;> cases u 3 <;> cases u 4 <;> cases u 5 <;> cases u 6 <;> decide

private lemma testBit_bits7_coord (u : Fin 7 → Bool) (e : Fin 7) :
    ((bits7 u / 2 ^ e.val) &&& 1) = if u e then 1 else 0 := by
  rw [Nat.and_one_is_mod]; unfold bits7
  set a0 := if u 0 then 1 else 0
  set a1 := if u 1 then 1 else 0
  set a2 := if u 2 then 1 else 0
  set a3 := if u 3 then 1 else 0
  set a4 := if u 4 then 1 else 0
  set a5 := if u 5 then 1 else 0
  set a6 := if u 6 then 1 else 0
  have h0 : a0 ≤ 1 := by simp only [a0]; split_ifs <;> decide
  have h1 : a1 ≤ 1 := by simp only [a1]; split_ifs <;> decide
  have h2 : a2 ≤ 1 := by simp only [a2]; split_ifs <;> decide
  have h3 : a3 ≤ 1 := by simp only [a3]; split_ifs <;> decide
  have h4 : a4 ≤ 1 := by simp only [a4]; split_ifs <;> decide
  have h5 : a5 ≤ 1 := by simp only [a5]; split_ifs <;> decide
  have h6 : a6 ≤ 1 := by simp only [a6]; split_ifs <;> decide
  have s1 : (if u 1 then 2 else 0) = 2 * a1 := by simp only [a1]; split_ifs <;> rfl
  have s2 : (if u 2 then 4 else 0) = 4 * a2 := by simp only [a2]; split_ifs <;> rfl
  have s3 : (if u 3 then 8 else 0) = 8 * a3 := by simp only [a3]; split_ifs <;> rfl
  have s4 : (if u 4 then 16 else 0) = 16 * a4 := by simp only [a4]; split_ifs <;> rfl
  have s5 : (if u 5 then 32 else 0) = 32 * a5 := by simp only [a5]; split_ifs <;> rfl
  have s6 : (if u 6 then 64 else 0) = 64 * a6 := by simp only [a6]; split_ifs <;> rfl
  rw [s1, s2, s3, s4, s5, s6]
  fin_cases e
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 1 % 2 = a0; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 2 % 2 = a1; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 4 % 2 = a2; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 8 % 2 = a3; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 16 % 2 = a4; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 32 % 2 = a5; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 64 % 2 = a6; omega

private lemma coord0 (u : Fin 7 → Bool) : (bits7 u / 2 ^ 0 &&& 1) = if u 0 then 1 else 0 := testBit_bits7_coord u 0
private lemma coord1 (u : Fin 7 → Bool) : (bits7 u / 2 ^ 1 &&& 1) = if u 1 then 1 else 0 := testBit_bits7_coord u 1
private lemma coord2 (u : Fin 7 → Bool) : (bits7 u / 2 ^ 2 &&& 1) = if u 2 then 1 else 0 := testBit_bits7_coord u 2
private lemma coord3 (u : Fin 7 → Bool) : (bits7 u / 2 ^ 3 &&& 1) = if u 3 then 1 else 0 := testBit_bits7_coord u 3
private lemma coord4 (u : Fin 7 → Bool) : (bits7 u / 2 ^ 4 &&& 1) = if u 4 then 1 else 0 := testBit_bits7_coord u 4
private lemma coord5 (u : Fin 7 → Bool) : (bits7 u / 2 ^ 5 &&& 1) = if u 5 then 1 else 0 := testBit_bits7_coord u 5
private lemma coord6 (u : Fin 7 → Bool) : (bits7 u / 2 ^ 6 &&& 1) = if u 6 then 1 else 0 := testBit_bits7_coord u 6

set_option maxRecDepth 4000 in
private lemma mask0_testBit_nat :
    (List.range 7).all (fun e =>
      (List.range 128).all fun z =>
        (mask0 e).testBit z == (((z / 2 ^ e) &&& 1) == 0)) = true := by decide

set_option maxRecDepth 4000 in
private lemma mask1_testBit_nat :
    (List.range 7).all (fun e =>
      (List.range 128).all fun z =>
        (mask1 e).testBit z == (((z / 2 ^ e) &&& 1) == 1)) = true := by decide

private lemma mask0_testBit (e : Fin 7) (u : Fin 7 → Bool) :
    (mask0 e.val).testBit (bits7 u) = !(u e) := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp mask0_testBit_nat e.val (List.mem_range.mpr e.isLt))
    (bits7 u) (List.mem_range.mpr (testBit_bits7_lt u))
  rw [beq_iff_eq, testBit_bits7_coord u e] at h1
  rw [h1]; cases u e <;> rfl

private lemma mask1_testBit (e : Fin 7) (u : Fin 7 → Bool) :
    (mask1 e.val).testBit (bits7 u) = u e := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp mask1_testBit_nat e.val (List.mem_range.mpr e.isLt))
    (bits7 u) (List.mem_range.mpr (testBit_bits7_lt u))
  rw [beq_iff_eq, testBit_bits7_coord u e] at h1
  rw [h1]; cases u e <;> rfl

private lemma bits7_update_add (u : Fin 7 → Bool) (e : Fin 7) (hu : u e = false) :
    bits7 (Function.update u e true) = bits7 u + (1 <<< e.val) := by
  unfold bits7
  match e with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [hu] <;> omega

private lemma testBit_ALL128 (r : ℕ) (hr : r < 128) : ALL128.testBit r = true := by
  have h : ALL128 = 2 ^ 128 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hr

private lemma testBit_sub_ALL128 (x : ℕ) (hx : x ≤ ALL128) (r : ℕ) (hr : r < 128) :
    (ALL128 - x).testBit r = !(x.testBit r) := by
  have h1 : ALL128 = 2 ^ 128 - 1 := by decide
  have hxlt : x < 2 ^ 128 := by rw [h1] at hx; omega
  have hxor : ALL128 - x = ALL128 ^^^ x := by
    have hadd : x + (ALL128 ^^^ x) = ALL128 := by
      have hdisj : (x &&& (ALL128 ^^^ x)) = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
        by_cases hk : k < 128
        · rw [testBit_ALL128 k hk]; cases x.testBit k <;> rfl
        · have hx0 : x.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hxlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
          rw [hx0]; rfl
      rw [nat_add_eq_or hdisj]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or, Nat.testBit_xor]
      by_cases hk : k < 128
      · rw [testBit_ALL128 k hk]; cases x.testBit k <;> rfl
      · have hx0 : x.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hxlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        have hA0 : ALL128.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : ALL128 < 2 ^ 128) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        rw [hx0, hA0]; rfl
    exact Nat.sub_eq_of_eq_add' hadd.symm
  rw [hxor, Nat.testBit_xor, testBit_ALL128 r hr]; cases x.testBit r <;> rfl

private lemma foldl_or_le_ALL128 (P : ℕ → Bool) :
    (List.range 128).foldl (fun acc z => if P z then acc ||| (2 ^ z) else acc) 0 ≤ ALL128 := by
  have hlt : (List.range 128).foldl (fun acc z => if P z then acc ||| (2 ^ z) else acc) 0 < 2 ^ 128 := by
    by_contra hc; push Not at hc
    -- Wait: prove via `testBit` bound: every bit `≥ 128` is `false`!
    have hge : ∀ k ≥ 128, ((List.range 128).foldl (fun acc z => if P z then acc ||| (2 ^ z) else acc) 0).testBit k = false := by
      intro k hk; rw [testBit_foldl_or]; simp [show ¬ k < 128 by omega]
    set X := (List.range 128).foldl (fun acc z => if P z then acc ||| (2 ^ z) else acc) 0
    have hpos : 0 < X / 2 ^ 128 := Nat.div_pos hc (by positivity)
    let k := Nat.log2 (X / 2 ^ 128)
    have hk_bit : (X / 2 ^ 128).testBit k = true := Nat.testBit_log2 (Nat.ne_of_gt hpos)
    have hX_bit : X.testBit (128 + k) = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul]
      simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hk_bit
    have := hge (128 + k) (by omega)
    rw [hX_bit] at this; exact Bool.false_ne_true this.symm
  have hA : ALL128 = 2 ^ 128 - 1 := by decide
  omega

private lemma evalMask_mono {m1 m2 : ℕ} (h : (m1 &&& m2) = m1)
    (p : Fin 7 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) :
    evalMask m1 p ≤ evalMask m2 p := by
  unfold evalMask
  apply Finset.sum_le_sum; intro u _
  apply mul_le_mul_of_nonneg_left _ (mu7_nonneg hp u)
  cases h1 : m1.testBit (bits7 u)
  · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
  · have hb := congrArg (fun x => x.testBit (bits7 u)) h
    rw [Nat.testBit_and, h1, Bool.true_and] at hb
    rw [hb]

private lemma evalMask_pullback (σ : Equiv.Perm (Fin 7)) (fl : Bool) (orb : ℕ)
    (p : Fin 7 → ℝ) :
    evalMask (pullbackMask σ fl orb) p =
    evalMask orb (fun e => if fl then 1 - p (σ.symm e) else p (σ.symm e)) := by
  let act : (Fin 7 → Bool) ≃ (Fin 7 → Bool) :=
    { toFun := fun u e => if fl then !(u (σ.symm e)) else u (σ.symm e)
      invFun := fun v e => if fl then !(v (σ e)) else v (σ e)
      left_inv := fun u => funext fun e => by cases fl <;> simp
      right_inv := fun v => funext fun e => by cases fl <;> simp }
  unfold evalMask
  rw [← Equiv.sum_comp act.symm]
  apply Finset.sum_congr rfl; intro v _
  -- Check `pullbackMask` testBit matches `orb.testBit (bits7 v)` AND product weights match!
  set u := act.symm v
  have hwt : (∏ e : Fin 7, if u e then p e else 1 - p e) =
      ∏ e : Fin 7, if v e then (if fl then 1 - p (σ.symm e) else p (σ.symm e))
                   else 1 - (if fl then 1 - p (σ.symm e) else p (σ.symm e)) := by
    conv_rhs => rw [← Equiv.prod_comp σ]
    apply Finset.prod_congr rfl; intro e _
    simp only [u, act, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply]
    cases fl
    · simp
    · simp only [↓reduceIte, Bool.not_eq_true']
      by_cases hv : v (σ e) = true <;> simp [hv]
  have hbit : (pullbackMask σ fl orb).testBit (bits7 u) = orb.testBit (bits7 v) := by
    unfold pullbackMask
    rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and]
    congr 1
    -- Show the inner `foldl` computes `bits7 v`!
    have hfold_bit : ∀ r : ℕ,
        ((List.finRange 7).foldl (fun a e =>
          let bit := (bits7 u / 2 ^ e.val) &&& 1
          let bit' := if fl then 1 - bit else bit
          a ||| (bit' * 2 ^ (σ e).val)) 0).testBit r = (bits7 v).testBit r := by
      intro r
      have hgen : ∀ (l : List (Fin 7)) (acc : ℕ),
          (l.foldl (fun a e =>
            let bit := (bits7 u / 2 ^ e.val) &&& 1
            let bit' := if fl then 1 - bit else bit
            a ||| (bit' * 2 ^ (σ e).val)) acc).testBit r =
          (acc.testBit r || l.any (fun e => decide ((σ e).val = r) && v (σ e))) := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons x xs ih =>
          intro acc; simp only [List.foldl_cons, List.any_cons]
          rw [ih]
          have hbit_x : (if fl then 1 - ((bits7 u / 2 ^ x.val) &&& 1) else ((bits7 u / 2 ^ x.val) &&& 1)) =
              if v (σ x) then 1 else 0 := by
            rw [testBit_bits7_coord u x]
            simp only [u, act, Equiv.coe_fn_symm_mk]
            by_cases hfl : fl = true <;> by_cases hvx : v (σ x) = true <;> simp [hfl, hvx]
          rw [hbit_x]
          cases hvx : v (σ x)
          · simp
          · simp only [↓reduceIte, one_mul, Nat.testBit_or, Nat.testBit_two_pow, Bool.and_true]
            ac_rfl
      rw [hgen, Nat.zero_testBit, Bool.false_or]
      by_cases hr : r < 7
      · let fr : Fin 7 := ⟨r, hr⟩
        have hlhs : (List.finRange 7).any (fun e => decide ((σ e).val = r) && v (σ e)) = v fr := by
          cases hvr : v fr
          · rw [Bool.eq_false_iff]; intro h
            rw [List.any_eq_true] at h
            obtain ⟨e, _, he⟩ := h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at he
            have hse : σ e = fr := Fin.ext he.1
            rw [hse, hvr] at he; exact Bool.false_ne_true he.2
          · rw [List.any_eq_true]
            refine ⟨σ.symm fr, List.mem_finRange _, ?_⟩
            simp [fr, hvr]
        rw [hlhs]
        have hv_bit : (bits7 v).testBit r = v fr := by
          have := testBit_bits7_coord v fr
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, this]; cases v fr <;> rfl
        exact hv_bit.symm
      · have hlhs : (List.finRange 7).any (fun e => decide ((σ e).val = r) && v (σ e)) = false := by
          rw [Bool.eq_false_iff]; intro h; rw [List.any_eq_true] at h
          obtain ⟨e, _, he⟩ := h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at he
          have := (σ e).isLt; omega
        have hrhs : (bits7 v).testBit r = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (testBit_bits7_lt v) (Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ r by omega)))
        rw [hlhs, hrhs]
    exact Nat.eq_of_testBit_eq hfold_bit
  rw [hwt, hbit]

/-- Soundness of `checkOne` for both `G_7_0` (21 orbits, 4 syms) and `G_7_1` (36 orbits, 8 syms)! -/
private lemma checkOne_dispatch {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n) (h5k : n = 5 + 2 * k)
    (hmk : (n - 3) / 2 = k + 1)
    (p : Fin 7 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (e : Fin 7 → Die 5) (he_inj : Function.Injective e)
    (g : Fin 5 → (Fin 7 → Bool) → Bool)
    (hg_mono : ∀ i z z', (∀ j, z j = true → z' j = true) → g i z = true → g i z' = true)
    (hseen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z')
    (H T : ℕ)
    (hH_bits : ∀ u : Fin 7 → Bool, H.testBit (bits7 u) = (g 0 u && g 1 u && g 2 u && g 3 u && g 4 u))
    (hT_bits : ∀ u : Fin 7 → Bool, T.testBit (bits7 u) = ((!g 0 u) && (!g 1 u) && (!g 2 u) && (!g 3 u) && (!g 4 u)))
    (hH_lt : H < 2 ^ 128) (hT_lt : T < 2 ^ 128)
    (pbTree : PairTree) (wit : ℕ)
    (hchk : checkOne pbTree H T wit = true)
    (hpb_dom : 22 ≤ wit →
      (H &&& (pbTree.get (wit - 22)).1) = H →
      (T &&& (pbTree.get (wit - 22)).2) = T →
      ∀ (a : I) {w : ℝ}, IsGreatest (groupPairsValues ((n - 3) / 2)) w →
        min ((a : ℝ) ^ k * evalMask H p) ((1 - (a : ℝ)) ^ k * evalMask T p) ≤ w)
    (a : I) {w : ℝ} (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    min ((a : ℝ) ^ k * eval7 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z))
        ((1 - (a : ℝ)) ^ k * eval7 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z))) ≤ w := by
  have hH_ev : eval7 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) = evalMask H p := by
    unfold eval7 evalMask mu7; apply Finset.sum_congr rfl; intro u _; rw [hH_bits u]
  have hT_ev : eval7 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) = evalMask T p := by
    unfold eval7 evalMask mu7; apply Finset.sum_congr rfl; intro u _; rw [hT_bits u]
  have hw0 : 0 ≤ w := by
    have hmem : min ((1 - (0 : ℝ)) ^ 3 * (0 : ℝ) ^ ((n - 3) / 2))
        ((3 * (0 : ℝ) ^ 2 - 2 * (0 : ℝ) ^ 3) * (1 - (0 : ℝ)) ^ ((n - 3) / 2)) ∈
        groupPairsValues ((n - 3) / 2) :=
      ⟨0, by simp, 0, by simp, rfl⟩
    have h0 := hw.2 hmem
    simp at h0; exact h0
  unfold checkOne at hchk
  split_ifs at hchk with hw0_eq hw8 hw15 hw22
  · -- Case 0: `H = 0 ∨ T = 0`!
    simp only [Bool.or_eq_true, beq_iff_eq] at hchk
    rw [hH_ev, hT_ev]
    rcases hchk with rfl | rfl
    · have h0 : evalMask 0 p = 0 := by unfold evalMask; simp
      rw [h0, mul_zero]; exact (min_le_left _ _).trans hw0
    · have h0 : evalMask 0 p = 0 := by unfold evalMask; simp
      rw [h0, mul_zero]; exact (min_le_right _ _).trans hw0
  · -- Case 1..7: Decoding edge `e0 = wit - 1`!
    have he_lt : wit - 1 < 7 := by omega
    let j0 : Fin 7 := ⟨wit - 1, he_lt⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    refine decoding_edge_le hmk p hp e he_inj g hseen j0 ?_ ?_ a hw
    · intro u hu
      have hb := congrArg (fun x => x.testBit (bits7 u)) hchk.1
      rw [Nat.testBit_and, Nat.zero_testBit, hH_bits u, hu, Bool.true_and, mask0_testBit j0 u] at hb
      cases h : u j0 <;> simp [h] at hb ⊢
    · intro u hu
      have hb := congrArg (fun x => x.testBit (bits7 u)) hchk.2
      rw [Nat.testBit_and, Nat.zero_testBit, hT_bits u, hu, Bool.true_and, mask1_testBit j0 u] at hb
      exact hb
  · -- Case 8..14: `H`-independent edge `j0 = wit - 8`!
    have he_lt : wit - 8 < 7 := by omega
    let j0 : Fin 7 := ⟨wit - 8, he_lt⟩
    simp only [beq_iff_eq] at hchk
    refine indepH_edge_le ho hn h5k p hp e he_inj g hg_mono hseen j0 ?_ a hw
    intro z
    let uF := Function.update z j0 false
    let uT := Function.update z j0 true
    have huF_j : uF j0 = false := Function.update_self j0 false z
    have huT_eq : uT = Function.update uF j0 true := by
      funext j; by_cases h : j = j0 <;> simp [uT, uF, h]
    have hb := congrArg (fun x => x.testBit (bits7 uF)) hchk
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, mask0_testBit j0 uF, huF_j] at hb
    simp only [Bool.not_false, Bool.and_true] at hb
    rw [add_comm, ← bits7_update_add uF j0 huF_j, ← huT_eq, hH_bits uF, hH_bits uT] at hb
    exact hb
  · -- Case 15..21: `T`-independent edge `j0 = wit - 15`!
    have he_lt : wit - 15 < 7 := by omega
    let j0 : Fin 7 := ⟨wit - 15, he_lt⟩
    simp only [beq_iff_eq] at hchk
    refine indepT_edge_le ho hn h5k p hp e he_inj g hg_mono hseen j0 ?_ a hw
    intro z
    let uF := Function.update z j0 false
    let uT := Function.update z j0 true
    have huF_j : uF j0 = false := Function.update_self j0 false z
    have huT_eq : uT = Function.update uF j0 true := by
      funext j; by_cases h : j = j0 <;> simp [uT, uF, h]
    have hb := congrArg (fun x => x.testBit (bits7 uF)) hchk
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, mask0_testBit j0 uF, huF_j] at hb
    simp only [Bool.not_false, Bool.and_true] at hb
    rw [add_comm, ← bits7_update_add uF j0 huF_j, ← huT_eq, hT_bits uF, hT_bits uT] at hb
    exact hb
  · -- Case ≥ 22: Pareto-orbit domination via `hpb_dom`!
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rw [hH_ev, hT_ev]
    exact hpb_dom (by omega) hchk.1 hchk.2 a hw

/-! ## 5. Helper Extraction of Witness from `checkG0Slice` and `checkG1Slice` -/

private lemma checkG0Slice_extract {v0 wits : ℕ} (h : checkG0Slice v0 wits = true)
    {v1 v2 v4 : ℕ} (h1 : v1 ∈ g0V1) (h2 : v2 ∈ g0V2) (h4 : v4 ∈ g0V4) :
    ∃ wit < 128, checkOne g0PbTree (v0 &&& v1 &&& v2 &&& g0V3 &&& v4)
      ((ALL128 - v0) &&& (ALL128 - v1) &&& (ALL128 - v2) &&& (ALL128 - g0V3) &&& (ALL128 - v4)) wit = true := by
  unfold checkG0Slice at h
  -- Walk the nested `loop1`, `loop2`, `loop4`!
  have hloop4 : ∀ (l4 : List ℕ) (h0123 t0123 w4 : ℕ),
      (checkG0Slice.loop1.loop2.loop4 h0123 t0123 l4 w4).1 = true →
      ∀ x4 ∈ l4, ∃ wit < 128, checkOne g0PbTree (h0123 &&& x4) (t0123 &&& (ALL128 - x4)) wit = true := by
    intro l4; induction l4 with
    | nil => intro _ _ _ _ _ hx; cases hx
    | cons a4 r4 ih =>
      intro h0123 t0123 w4 hok x4 hx
      unfold checkG0Slice.loop1.loop2.loop4 at hok; dsimp only at hok
      cases hc : checkOne g0PbTree (h0123 &&& a4) (t0123 &&& (ALL128 - a4)) (w4 &&& 127)
      · simp [hc] at hok
      · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        rcases List.mem_cons.mp hx with rfl | hr
        · exact ⟨w4 &&& 127, by
            have : w4 &&& 127 = w4 % 128 := Nat.and_two_pow_sub_one_eq_mod w4 7
            rw [this]; exact Nat.mod_lt _ (by decide), hc⟩
        · exact ih h0123 t0123 (w4 >>> 7) hok x4 hr
  have hloop2 : ∀ (l2 : List ℕ) (h01 t01 w : ℕ),
      (checkG0Slice.loop1.loop2 (ALL128 - g0V3) h01 t01 l2 w).1 = true →
      ∀ x2 ∈ l2, ∀ x4 ∈ g0V4,
        ∃ wit < 128, checkOne g0PbTree (h01 &&& x2 &&& g0V3 &&& x4)
          (t01 &&& (ALL128 - x2) &&& (ALL128 - g0V3) &&& (ALL128 - x4)) wit = true := by
    intro l2; induction l2 with
    | nil => intro _ _ _ _ _ hx; cases hx
    | cons a2 r2 ih =>
      intro h01 t01 w hok x2 hx x4 hx4
      unfold checkG0Slice.loop1.loop2 at hok; dsimp only at hok
      cases hc : (checkG0Slice.loop1.loop2.loop4 (h01 &&& a2 &&& g0V3) (t01 &&& (ALL128 - a2) &&& (ALL128 - g0V3)) g0V4 w).1
      · simp [hc] at hok
      · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        rcases List.mem_cons.mp hx with rfl | hr
        · exact hloop4 g0V4 _ _ w hc x4 hx4
        · exact ih h01 t01 _ hok x2 hr x4 hx4
  have hloop1 : ∀ (l1 : List ℕ) (w1 : ℕ),
      checkG0Slice.loop1 v0 (ALL128 - v0) (ALL128 - g0V3) l1 w1 = true →
      ∀ x1 ∈ l1, ∀ x2 ∈ g0V2, ∀ x4 ∈ g0V4,
        ∃ wit < 128, checkOne g0PbTree (v0 &&& x1 &&& x2 &&& g0V3 &&& x4)
          ((ALL128 - v0) &&& (ALL128 - x1) &&& (ALL128 - x2) &&& (ALL128 - g0V3) &&& (ALL128 - x4)) wit = true := by
    intro l1; induction l1 with
    | nil => intro _ _ _ hx; cases hx
    | cons a1 r1 ih =>
      intro w1 hok x1 hx x2 hx2 x4 hx4
      unfold checkG0Slice.loop1 at hok; simp only [Bool.and_eq_true] at hok
      rcases List.mem_cons.mp hx with rfl | hr
      · exact hloop2 g0V2 _ _ w1 hok.1 x2 hx2 x4 hx4
      · exact ih _ hok.2 x1 hr x2 hx2 x4 hx4
  exact hloop1 g0V1 wits h v1 h1 v2 h2 v4 h4

private lemma checkG1Slice_extract {v0 v1 wits : ℕ} (h : checkG1Slice v0 v1 wits = true)
    {v2 v3 : ℕ} (h2 : v2 ∈ g1V2) (h3 : v3 ∈ g1V3) :
    ∃ wit < 512, checkOne g1PbTree (v0 &&& v1 &&& g1V4 &&& v2 &&& v3)
      ((ALL128 - v0) &&& (ALL128 - v1) &&& (ALL128 - g1V4) &&& (ALL128 - v2) &&& (ALL128 - v3)) wit = true := by
  unfold checkG1Slice at h
  have hloop3 : ∀ (l3 : List ℕ) (h0124 t0124 w3 : ℕ),
      (checkG1Slice.loop2.loop3 h0124 t0124 l3 w3).1 = true →
      ∀ x3 ∈ l3, ∃ wit < 512, checkOne g1PbTree (h0124 &&& x3) (t0124 &&& (ALL128 - x3)) wit = true := by
    intro l3; induction l3 with
    | nil => intro _ _ _ _ _ hx; cases hx
    | cons a3 r3 ih =>
      intro h0124 t0124 w3 hok x3 hx
      unfold checkG1Slice.loop2.loop3 at hok; dsimp only at hok
      cases hc : checkOne g1PbTree (h0124 &&& a3) (t0124 &&& (ALL128 - a3)) (w3 &&& 511)
      · simp [hc] at hok
      · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        rcases List.mem_cons.mp hx with rfl | hr
        · exact ⟨w3 &&& 511, by
            have : w3 &&& 511 = w3 % 512 := Nat.and_two_pow_sub_one_eq_mod w3 9
            rw [this]; exact Nat.mod_lt _ (by decide), hc⟩
        · exact ih h0124 t0124 (w3 >>> 9) hok x3 hr
  have hloop2 : ∀ (l2 : List ℕ) (w2 : ℕ),
      checkG1Slice.loop2 (v0 &&& v1 &&& g1V4) ((ALL128 - v0) &&& (ALL128 - v1) &&& (ALL128 - g1V4)) l2 w2 = true →
      ∀ x2 ∈ l2, ∀ x3 ∈ g1V3,
        ∃ wit < 512, checkOne g1PbTree (v0 &&& v1 &&& g1V4 &&& x2 &&& x3)
          ((ALL128 - v0) &&& (ALL128 - v1) &&& (ALL128 - g1V4) &&& (ALL128 - x2) &&& (ALL128 - x3)) wit = true := by
    intro l2; induction l2 with
    | nil => intro _ _ _ hx; cases hx
    | cons a2 r2 ih =>
      intro w2 hok x2 hx x3 hx3
      unfold checkG1Slice.loop2 at hok; simp only [Bool.and_eq_true] at hok
      rcases List.mem_cons.mp hx with rfl | hr
      · exact hloop3 g1V3 _ _ w2 hok.1 x3 hx3
      · exact ih _ hok.2 x2 hr x3 hx3
  exact hloop2 g1V2 wits h v2 h2 v3 h3

/-! ## 6. Gate-Mask Bridge Helpers & Complete `G_7_0` / `G_7_1` Theorems -/

private def mask2Of (f : Bool → Bool → Bool) : ℕ :=
  (if f false false then 1 else 0) + (if f true false then 2 else 0) +
  (if f false true then 4 else 0) + (if f true true then 8 else 0)

private def mask3Of (f : Bool → Bool → Bool → Bool) : ℕ :=
  mask2Of (fun x y => f x y false) + 16 * mask2Of (fun x y => f x y true)

private def mask4Of (f : Bool → Bool → Bool → Bool → Bool) : ℕ :=
  mask3Of (fun x y z => f x y z false) + 256 * mask3Of (fun x y z => f x y z true)

private lemma mask2Of_testBit (f : Bool → Bool → Bool) (x y : Bool) :
    (mask2Of f).testBit ((if x then 1 else 0) + 2 * (if y then 1 else 0)) = f x y := by
  unfold mask2Of
  cases h0 : f false false <;> cases h1 : f true false <;> cases h2 : f false true <;> cases h3 : f true true <;>
    cases x <;> cases y <;> simp only [h0, h1, h2, h3] <;> decide

private lemma mask3Of_testBit (f : Bool → Bool → Bool → Bool) (x y z : Bool) :
    (mask3Of f).testBit ((if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0)) = f x y z := by
  unfold mask3Of
  have hlt (g : Bool → Bool → Bool) : mask2Of g < 16 := by
    unfold mask2Of; split_ifs <;> omega
  cases z
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
    rw [show 16 * mask2Of (fun x y => f x y true) = mask2Of (fun x y => f x y true) <<< 4 by rw [Nat.shiftLeft_eq]; ring]
    have hdisj : (mask2Of (fun x y => f x y false) &&& (mask2Of (fun x y => f x y true) <<< 4)) = 0 := by
      apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
      by_cases hk : k < 4
      · simp [show ¬ 4 ≤ k by omega]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlt _) (Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ k by omega)))]; simp
    rw [nat_add_eq_or hdisj, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hi : (if x then 1 else 0) + 2 * (if y then 1 else 0) < 4 := by cases x <;> cases y <;> decide
    simp only [show ¬ 4 ≤ (if x then 1 else 0) + 2 * (if y then 1 else 0) by omega, decide_false, Bool.false_and, Bool.or_false]
    exact mask2Of_testBit _ x y
  · simp only [↓reduceIte, mul_one]
    rw [show 16 * mask2Of (fun x y => f x y true) = mask2Of (fun x y => f x y true) <<< 4 by rw [Nat.shiftLeft_eq]; ring]
    have hdisj : (mask2Of (fun x y => f x y false) &&& (mask2Of (fun x y => f x y true) <<< 4)) = 0 := by
      apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
      by_cases hk : k < 4
      · simp [show ¬ 4 ≤ k by omega]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlt _) (Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ k by omega)))]; simp
    rw [nat_add_eq_or hdisj, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hi : 4 ≤ (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 := by omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlt _) (Nat.pow_le_pow_right (by decide : 0 < 2) hi)),
        Bool.false_or, decide_eq_true hi, Bool.true_and, Nat.add_sub_cancel]
    exact mask2Of_testBit _ x y

private lemma mask4Of_testBit (f : Bool → Bool → Bool → Bool → Bool) (x y z w : Bool) :
    (mask4Of f).testBit ((if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) + 8 * (if w then 1 else 0)) =
      f x y z w := by
  unfold mask4Of
  have hlt (g : Bool → Bool → Bool → Bool) : mask3Of g < 256 := by
    unfold mask3Of mask2Of; split_ifs <;> omega
  have hsh : 256 * mask3Of (fun x y z => f x y z true) = mask3Of (fun x y z => f x y z true) <<< 8 := by
    rw [Nat.shiftLeft_eq]; ring
  have hdisj : (mask3Of (fun x y z => f x y z false) &&& (mask3Of (fun x y z => f x y z true) <<< 8)) = 0 := by
    apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
    by_cases hk : k < 8
    · simp [show ¬ 8 ≤ k by omega]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlt _) (Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ k by omega)))]; simp
  rw [hsh, nat_add_eq_or hdisj, Nat.testBit_or, Nat.testBit_shiftLeft]
  cases w
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
    have hi : (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) < 8 := by
      cases x <;> cases y <;> cases z <;> decide
    simp only [show ¬ 8 ≤ (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) by omega,
      decide_false, Bool.false_and, Bool.or_false]
    exact mask3Of_testBit _ x y z
  · simp only [↓reduceIte, mul_one]
    have hi : 8 ≤ (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) + 8 := by omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlt _) (Nat.pow_le_pow_right (by decide : 0 < 2) hi)),
        Bool.false_or, decide_eq_true hi, Bool.true_and, Nat.add_sub_cancel]
    exact mask3Of_testBit _ x y z

private lemma mask2Of_mem_f2List {f : Bool → Bool → Bool}
    (hm : ∀ x x' y y', (x = true → x' = true) → (y = true → y' = true) → f x y = true → f x' y' = true)
    (he0 : ∃ y, f false y ≠ f true y) (he1 : ∃ x, f x false ≠ f x true) :
    mask2Of f ∈ f2List := by
  have hlt : mask2Of f < 16 := by unfold mask2Of; split_ifs <;> omega
  have hmono : isMonoMask 2 (mask2Of f) = true := by
    unfold isMonoMask; rw [List.all_eq_true]; intro x hx
    rw [List.all_eq_true]; intro b hb
    rw [List.mem_range] at hx hb
    have hx' : x < 4 := by simpa using hx
    have hb' : b < 2 := hb
    split_ifs with hc
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have h1 := mask2Of_testBit f
      interval_cases b <;> interval_cases x
      · exact (show (mask2Of f).testBit 1 = true by
          rw [show (1 : ℕ) = (if true then 1 else 0) + 2 * (if false then 1 else 0) by rfl, h1]
          have h0 := hc.2
          rw [show (0 : ℕ) = (if false then 1 else 0) + 2 * (if false then 1 else 0) by rfl, h1] at h0
          exact hm false true false false (by simp) (by simp) h0)
      · exact absurd hc.1 (by decide)
      · exact (show (mask2Of f).testBit 3 = true by
          rw [show (3 : ℕ) = (if true then 1 else 0) + 2 * (if true then 1 else 0) by rfl, h1]
          have h0 := hc.2
          rw [show (2 : ℕ) = (if false then 1 else 0) + 2 * (if true then 1 else 0) by rfl, h1] at h0
          exact hm false true true true (by simp) (by simp) h0)
      · exact absurd hc.1 (by decide)
      · exact (show (mask2Of f).testBit 2 = true by
          rw [show (2 : ℕ) = (if false then 1 else 0) + 2 * (if true then 1 else 0) by rfl, h1]
          have h0 := hc.2
          rw [show (0 : ℕ) = (if false then 1 else 0) + 2 * (if false then 1 else 0) by rfl, h1] at h0
          exact hm false false false true (by simp) (by simp) h0)
      · exact (show (mask2Of f).testBit 3 = true by
          rw [show (3 : ℕ) = (if true then 1 else 0) + 2 * (if true then 1 else 0) by rfl, h1]
          have h0 := hc.2
          rw [show (1 : ℕ) = (if true then 1 else 0) + 2 * (if false then 1 else 0) by rfl, h1] at h0
          exact hm true true false true (by simp) (by simp) h0)
      · exact absurd hc.1 (by decide)
      · exact absurd hc.1 (by decide)
    · rfl
  have hess : isEssMask 2 (mask2Of f) = true := by
    unfold isEssMask; rw [List.all_eq_true]; intro b hb; rw [List.mem_range] at hb
    rw [List.any_eq_true]
    interval_cases b
    · obtain ⟨y, hy⟩ := he0
      refine ⟨2 * (if y then 1 else 0), List.mem_range.mpr (by cases y <;> decide), ?_⟩
      have h0 : (2 * (if y then 1 else 0)) = (if false then 1 else 0) + 2 * (if y then 1 else 0) := by simp
      have h1 : ((2 * (if y then 1 else 0)) ||| 1) = (if true then 1 else 0) + 2 * (if y then 1 else 0) := by cases y <;> decide
      have ha : ((2 * (if y then 1 else 0)) &&& 1) = 0 := by cases y <;> decide
      simp only [pow_zero, ha, beq_self_eq_true, Bool.true_and, bne_iff_ne]
      rw [h1, mask2Of_testBit, h0, mask2Of_testBit]; exact hy
    · obtain ⟨x, hx⟩ := he1
      refine ⟨if x then 1 else 0, List.mem_range.mpr (by cases x <;> decide), ?_⟩
      have h0 : (if x then 1 else 0) = (if x then 1 else 0) + 2 * (if false then 1 else 0) := by simp
      have h1 : ((if x then 1 else 0) ||| 2) = (if x then 1 else 0) + 2 * (if true then 1 else 0) := by cases x <;> decide
      have ha : ((if x then 1 else 0) &&& 2) = 0 := by cases x <;> decide
      simp only [pow_one, ha, beq_self_eq_true, Bool.true_and, bne_iff_ne]
      rw [h1, mask2Of_testBit, h0, mask2Of_testBit]; exact hx
  have h := List.all_eq_true.mp f2List_complete (mask2Of f) (List.mem_range.mpr hlt)
  simp only [hmono, hess, Bool.and_self, ↓reduceIte, List.contains_iff_mem] at h
  exact h

private lemma mask3Of_mem_mono3List {f : Bool → Bool → Bool → Bool}
    (hm : ∀ x x' y y' z z', (x = true → x' = true) → (y = true → y' = true) → (z = true → z' = true) →
      f x y z = true → f x' y' z' = true) :
    mask3Of f ∈ mono3List := by
  have hlt : mask3Of f < 256 := by unfold mask3Of mask2Of; split_ifs <;> omega
  have hmono : isMonoMask 3 (mask3Of f) = true := by
    unfold isMonoMask; rw [List.all_eq_true]; intro x hx; rw [List.all_eq_true]; intro b hb
    rw [List.mem_range] at hx hb
    split_ifs with hc
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hx8 : x < 8 := by simpa using hx
      have hxb8 : (x ||| (2 ^ b)) < 8 := by interval_cases b <;> interval_cases x <;> decide
      have h1 : (mask3Of f).testBit x = f (x.testBit 0) (x.testBit 1) (x.testBit 2) := by
        have hx_eq : x = (if x.testBit 0 then 1 else 0) + 2 * (if x.testBit 1 then 1 else 0) + 4 * (if x.testBit 2 then 1 else 0) := by
          interval_cases x <;> decide
        conv_lhs => rw [hx_eq]
        exact mask3Of_testBit f _ _ _
      have h2 : (mask3Of f).testBit (x ||| (2 ^ b)) =
          f ((x ||| (2 ^ b)).testBit 0) ((x ||| (2 ^ b)).testBit 1) ((x ||| (2 ^ b)).testBit 2) := by
        have hy_eq : (x ||| (2 ^ b)) = (if (x ||| (2 ^ b)).testBit 0 then 1 else 0) +
            2 * (if (x ||| (2 ^ b)).testBit 1 then 1 else 0) + 4 * (if (x ||| (2 ^ b)).testBit 2 then 1 else 0) := by
          interval_cases b <;> interval_cases x <;> decide
        conv_lhs => rw [hy_eq]
        exact mask3Of_testBit f _ _ _
      rw [h1] at hc; rw [h2]
      exact hm _ _ _ _ _ _
        (fun h => by rw [Nat.testBit_or, h]; simp)
        (fun h => by rw [Nat.testBit_or, h]; simp)
        (fun h => by rw [Nat.testBit_or, h]; simp)
        hc.2
    · rfl
  have h := List.all_eq_true.mp mono3List_complete (mask3Of f) (List.mem_range.mpr hlt)
  simp only [hmono, ↓reduceIte, List.contains_iff_mem] at h
  exact h

private lemma mask3Of_mem_f3List {f : Bool → Bool → Bool → Bool}
    (hm : ∀ x x' y y' z z', (x = true → x' = true) → (y = true → y' = true) → (z = true → z' = true) →
      f x y z = true → f x' y' z' = true)
    (he0 : ∃ y z, f false y z ≠ f true y z)
    (he1 : ∃ x z, f x false z ≠ f x true z)
    (he2 : ∃ x y, f x y false ≠ f x y true) :
    mask3Of f ∈ f3List := by
  have hm3 := mask3Of_mem_mono3List hm
  have hess : isEssMask 3 (mask3Of f) = true := by
    unfold isEssMask; rw [List.all_eq_true]; intro b hb; rw [List.mem_range] at hb
    rw [List.any_eq_true]
    interval_cases b
    · obtain ⟨y, z, hne⟩ := he0
      let x0 := 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0)
      refine ⟨x0, List.mem_range.mpr (by cases y <;> cases z <;> decide), ?_⟩
      have ha : (x0 &&& (2 ^ 0)) = 0 := by cases y <;> cases z <;> decide
      have h0 : x0 = (if false then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) := by simp [x0]
      have h1 : (x0 ||| (2 ^ 0)) = (if true then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) := by
        cases y <;> cases z <;> decide
      simp only [ha, beq_self_eq_true, Bool.true_and, bne_iff_ne]
      rw [h1, h0, mask3Of_testBit, mask3Of_testBit]; exact hne
    · obtain ⟨x, z, hne⟩ := he1
      let x0 := (if x then 1 else 0) + 4 * (if z then 1 else 0)
      refine ⟨x0, List.mem_range.mpr (by cases x <;> cases z <;> decide), ?_⟩
      have ha : (x0 &&& (2 ^ 1)) = 0 := by cases x <;> cases z <;> decide
      have h0 : x0 = (if x then 1 else 0) + 2 * (if false then 1 else 0) + 4 * (if z then 1 else 0) := by simp [x0]
      have h1 : (x0 ||| (2 ^ 1)) = (if x then 1 else 0) + 2 * (if true then 1 else 0) + 4 * (if z then 1 else 0) := by
        cases x <;> cases z <;> decide
      simp only [ha, beq_self_eq_true, Bool.true_and, bne_iff_ne]
      rw [h1, h0, mask3Of_testBit, mask3Of_testBit]; exact hne
    · obtain ⟨x, y, hne⟩ := he2
      let x0 := (if x then 1 else 0) + 2 * (if y then 1 else 0)
      refine ⟨x0, List.mem_range.mpr (by cases x <;> cases y <;> decide), ?_⟩
      have ha : (x0 &&& (2 ^ 2)) = 0 := by cases x <;> cases y <;> decide
      have h0 : x0 = (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if false then 1 else 0) := by simp [x0]
      have h1 : (x0 ||| (2 ^ 2)) = (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if true then 1 else 0) := by
        cases x <;> cases y <;> decide
      simp only [ha, beq_self_eq_true, Bool.true_and, bne_iff_ne]
      rw [h1, h0, mask3Of_testBit, mask3Of_testBit]; exact hne
  have h := List.all_eq_true.mp f3List_complete (mask3Of f) hm3
  simp only [hess, ↓reduceIte, List.contains_iff_mem] at h
  exact h

private lemma mask4Of_mem_f4List {f : Bool → Bool → Bool → Bool → Bool}
    (hm : ∀ a a' b b' c c' d d', (a = true → a' = true) → (b = true → b' = true) →
      (c = true → c' = true) → (d = true → d' = true) → f a b c d = true → f a' b' c' d' = true)
    (he0 : ∃ b c d, f false b c d ≠ f true b c d)
    (he1 : ∃ a c d, f a false c d ≠ f a true c d)
    (he2 : ∃ a b d, f a b false d ≠ f a b true d)
    (he3 : ∃ a b c, f a b c false ≠ f a b c true) :
    mask4Of f ∈ f4List := by
  let mLo := mask3Of (fun x y z => f x y z false)
  let mHi := mask3Of (fun x y z => f x y z true)
  have hLo : mLo ∈ mono3List := mask3Of_mem_mono3List fun _ _ _ _ _ _ h1 h2 h3 => hm _ _ _ _ _ _ _ _ h1 h2 h3 id
  have hHi : mHi ∈ mono3List := mask3Of_mem_mono3List fun _ _ _ _ _ _ h1 h2 h3 => hm _ _ _ _ _ _ _ _ h1 h2 h3 id
  have hle_and : (mLo &&& mHi) = mLo := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    by_cases hk : k < 8
    · have hk_eq : k = (if k.testBit 0 then 1 else 0) + 2 * (if k.testBit 1 then 1 else 0) + 4 * (if k.testBit 2 then 1 else 0) := by
        interval_cases k <;> decide
      conv_lhs => rw [hk_eq]
      conv_rhs => rw [hk_eq]
      rw [mask3Of_testBit, mask3Of_testBit]
      cases h1 : f (k.testBit 0) (k.testBit 1) (k.testBit 2) false
      · simp
      · rw [hm _ _ _ _ _ _ _ _ id id id (by simp) h1]; simp
    · have hlt : mLo < 256 := by unfold mLo mask3Of mask2Of; split_ifs <;> omega
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ k by omega)))]; simp
  have hess : isEssMask 4 (mask4Of f) = true := by
    unfold isEssMask; rw [List.all_eq_true]; intro b hb; rw [List.mem_range] at hb
    rw [List.any_eq_true]
    interval_cases b
    · obtain ⟨y, z, w, hne⟩ := he0
      let x0 := 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) + 8 * (if w then 1 else 0)
      refine ⟨x0, List.mem_range.mpr (by cases y <;> cases z <;> cases w <;> decide), ?_⟩
      have ha : (x0 &&& (2 ^ 0)) = 0 := by cases y <;> cases z <;> cases w <;> decide
      have h0 : x0 = (if false then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) + 8 * (if w then 1 else 0) := by simp [x0]
      have h1 : (x0 ||| (2 ^ 0)) = (if true then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) + 8 * (if w then 1 else 0) := by
        cases y <;> cases z <;> cases w <;> decide
      simp only [ha, beq_self_eq_true, Bool.true_and, bne_iff_ne]
      rw [h1, h0, mask4Of_testBit, mask4Of_testBit]; exact hne
    · obtain ⟨x, z, w, hne⟩ := he1
      let x0 := (if x then 1 else 0) + 4 * (if z then 1 else 0) + 8 * (if w then 1 else 0)
      refine ⟨x0, List.mem_range.mpr (by cases x <;> cases z <;> cases w <;> decide), ?_⟩
      have ha : (x0 &&& (2 ^ 1)) = 0 := by cases x <;> cases z <;> cases w <;> decide
      have h0 : x0 = (if x then 1 else 0) + 2 * (if false then 1 else 0) + 4 * (if z then 1 else 0) + 8 * (if w then 1 else 0) := by simp [x0]
      have h1 : (x0 ||| (2 ^ 1)) = (if x then 1 else 0) + 2 * (if true then 1 else 0) + 4 * (if z then 1 else 0) + 8 * (if w then 1 else 0) := by
        cases x <;> cases z <;> cases w <;> decide
      simp only [ha, beq_self_eq_true, Bool.true_and, bne_iff_ne]
      rw [h1, h0, mask4Of_testBit, mask4Of_testBit]; exact hne
    · obtain ⟨x, y, w, hne⟩ := he2
      let x0 := (if x then 1 else 0) + 2 * (if y then 1 else 0) + 8 * (if w then 1 else 0)
      refine ⟨x0, List.mem_range.mpr (by cases x <;> cases y <;> cases w <;> decide), ?_⟩
      have ha : (x0 &&& (2 ^ 2)) = 0 := by cases x <;> cases y <;> cases w <;> decide
      have h0 : x0 = (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if false then 1 else 0) + 8 * (if w then 1 else 0) := by simp [x0]
      have h1 : (x0 ||| (2 ^ 2)) = (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if true then 1 else 0) + 8 * (if w then 1 else 0) := by
        cases x <;> cases y <;> cases w <;> decide
      simp only [ha, beq_self_eq_true, Bool.true_and, bne_iff_ne]
      rw [h1, h0, mask4Of_testBit, mask4Of_testBit]; exact hne
    · obtain ⟨x, y, z, hne⟩ := he3
      let x0 := (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0)
      refine ⟨x0, List.mem_range.mpr (by cases x <;> cases y <;> cases z <;> decide), ?_⟩
      have ha : (x0 &&& (2 ^ 3)) = 0 := by cases x <;> cases y <;> cases z <;> decide
      have h0 : x0 = (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) + 8 * (if false then 1 else 0) := by simp [x0]
      have h1 : (x0 ||| (2 ^ 3)) = (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) + 8 * (if true then 1 else 0) := by
        cases x <;> cases y <;> cases z <;> decide
      simp only [ha, beq_self_eq_true, Bool.true_and, bne_iff_ne]
      rw [h1, h0, mask4Of_testBit, mask4Of_testBit]; exact hne
  have h := List.all_eq_true.mp (List.all_eq_true.mp f4List_complete mLo hLo) mHi hHi
  change (if (mLo &&& mHi) == mLo && isEssMask 4 (mask4Of f) then f4List.contains (mask4Of f) else true) = true at h
  simp only [hle_and, beq_self_eq_true, hess, Bool.and_self, ↓reduceIte, List.contains_iff_mem] at h
  exact h

private def aut0Equiv (s : ℕ) : Equiv.Perm (Fin 7) :=
  if s % 2 == 0 then Equiv.refl _
  else
    { toFun := aut0Perm 1, invFun := aut0Perm 1
      left_inv := fun e => by fin_cases e <;> rfl
      right_inv := fun e => by fin_cases e <;> rfl }

private def aut1Equiv (s : ℕ) : Equiv.Perm (Fin 7) :=
  match s % 4 with
  | 0 => Equiv.refl _
  | 1 => { toFun := aut1Perm 1, invFun := aut1Perm 1, left_inv := fun e => by fin_cases e <;> rfl, right_inv := fun e => by fin_cases e <;> rfl }
  | 2 => { toFun := aut1Perm 2, invFun := aut1Perm 2, left_inv := fun e => by fin_cases e <;> rfl, right_inv := fun e => by fin_cases e <;> rfl }
  | _ => { toFun := aut1Perm 3, invFun := aut1Perm 3, left_inv := fun e => by fin_cases e <;> rfl, right_inv := fun e => by fin_cases e <;> rfl }

private lemma aut0Equiv_apply (s : ℕ) (e : Fin 7) : (aut0Equiv s) e = aut0Perm (s % 2) e := by
  unfold aut0Equiv; have h : s % 2 = 0 ∨ s % 2 = 1 := by omega
  rcases h with h | h <;> simp [h, aut0Perm]

private lemma aut1Equiv_apply (s : ℕ) (e : Fin 7) : (aut1Equiv s) e = aut1Perm (s % 4) e := by
  unfold aut1Equiv; have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [h, aut1Perm]

/-! ## 7. Complete Elimination of `G_7_0` and `G_7_1` -/

private lemma g70_core_le {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n) (h5k : n = 5 + 2 * k)
    (hmk : (n - 3) / 2 = k + 1)
    (p : Fin 7 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (e : Fin 7 → Die 5) (he_inj : Function.Injective e)
    (he0 : (e 0).val = {0, 1}) (he1 : (e 1).val = {0, 2}) (he2 : (e 2).val = {0, 3})
    (he3 : (e 3).val = {0, 4}) (he4 : (e 4).val = {1, 2}) (he5 : (e 5).val = {1, 3})
    (he6 : (e 6).val = {2, 4})
    (g : Fin 5 → (Fin 7 → Bool) → Bool)
    (hg_mono : ∀ i z z', (∀ j, z j = true → z' j = true) → g i z = true → g i z' = true)
    (hseen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z')
    (a : I) {w : ℝ} (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    min ((a : ℝ) ^ k * eval7 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z))
        ((1 - (a : ℝ)) ^ k * eval7 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z))) ≤ w := by
  classical
  have hm_pos : 0 < (n - 3) / 2 := by omega
  -- Helper: removing ANY edge from `G_7_0` still leaves `Covers E'` (every vertex has deg ≥ 2)!
  have hcov_erase (j0 : Fin 7) : BinaryReduction.Sparse.Covers ((Finset.univ.image e).erase (e j0)) := by
    intro i
    have hmem (j : Fin 7) (hj : j ≠ j0) (hi : i ∈ (e j).val) :
        ∃ d ∈ (Finset.univ.image e).erase (e j0), i ∈ d.val :=
      ⟨e j, Finset.mem_erase.mpr ⟨fun he => hj (he_inj he), Finset.mem_image_of_mem e (Finset.mem_univ j)⟩, hi⟩
    fin_cases i <;> fin_cases j0 <;> dsimp only
    all_goals first
      | (refine hmem 0 (by decide) ?_; rw [he0]; decide)
      | (refine hmem 1 (by decide) ?_; rw [he1]; decide)
      | (refine hmem 2 (by decide) ?_; rw [he2]; decide)
      | (refine hmem 3 (by decide) ?_; rw [he3]; decide)
      | (refine hmem 4 (by decide) ?_; rw [he4]; decide)
      | (refine hmem 5 (by decide) ?_; rw [he5]; decide)
      | (refine hmem 6 (by decide) ?_; rw [he6]; decide)
  have hpeel (i0 k0 : Fin 5) (hik : i0 ≠ k0) (j0 : Fin 7) (hpj : (e j0).val = {i0, k0})
      (hign : ∀ z, g i0 (Function.update z j0 false) = g i0 (Function.update z j0 true)) :
      min ((a : ℝ) ^ k * eval7 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z))
          ((1 - (a : ℝ)) ^ k * eval7 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z))) ≤ w := by
    obtain ⟨q', t', _, hcard6, hH', hT'⟩ := peel_eval7_edge p hp e he_inj g hseen i0 k0 hik j0 hpj hign (hcov_erase j0)
    exact (min_le_min (mul_le_mul_of_nonneg_left hH' (pow_nonneg a.property.1 k))
      (mul_le_mul_of_nonneg_left hT' (pow_nonneg (sub_nonneg.mpr a.property.2) k))).trans
      (lift_bin5_floorPay_le ho hn h5k q' t' hcard6 a hw)
  -- First, check essentiality of all 5 vertices in every incident edge; if any is ignored, peel immediately!
  let zOf (b0 b1 b2 b3 b4 b5 b6 : Bool) : Fin 7 → Bool :=
    fun j => match j with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6
  let f0 (x0 x1 x2 x3 : Bool) : Bool := g 0 (zOf x0 x1 x2 x3 false false false)
  let f1 (x0 x4 x5 : Bool) : Bool := g 1 (zOf x0 false false false x4 x5 false)
  let f2 (x1 x4 x6 : Bool) : Bool := g 2 (zOf false x1 false false x4 false x6)
  let f3 (x2 x5 : Bool) : Bool := g 3 (zOf false false x2 false false x5 false)
  let f4 (x3 x6 : Bool) : Bool := g 4 (zOf false false false x3 false false x6)
  have hf0_eq (z : Fin 7 → Bool) : g 0 z = f0 (z 0) (z 1) (z 2) (z 3) :=
    hseen 0 z _ fun j hj => by fin_cases j <;> simp [he0, he1, he2, he3, he4, he5, he6, zOf] at hj ⊢
  have hf1_eq (z : Fin 7 → Bool) : g 1 z = f1 (z 0) (z 4) (z 5) :=
    hseen 1 z _ fun j hj => by fin_cases j <;> simp [he0, he1, he2, he3, he4, he5, he6, zOf] at hj ⊢
  have hf2_eq (z : Fin 7 → Bool) : g 2 z = f2 (z 1) (z 4) (z 6) :=
    hseen 2 z _ fun j hj => by fin_cases j <;> simp [he0, he1, he2, he3, he4, he5, he6, zOf] at hj ⊢
  have hf3_eq (z : Fin 7 → Bool) : g 3 z = f3 (z 2) (z 5) :=
    hseen 3 z _ fun j hj => by fin_cases j <;> simp [he0, he1, he2, he3, he4, he5, he6, zOf] at hj ⊢
  have hf4_eq (z : Fin 7 → Bool) : g 4 z = f4 (z 3) (z 6) :=
    hseen 4 z _ fun j hj => by fin_cases j <;> simp [he0, he1, he2, he3, he4, he5, he6, zOf] at hj ⊢
  -- Check essentiality of all 14 vertex-edge incidences!
  by_cases h00 : ∃ b c d, f0 false b c d ≠ f0 true b c d; swap
  · push Not at h00; exact hpeel 0 1 (by decide) 0 he0 fun z => by rw [hf0_eq, hf0_eq]; simpa using h00 (z 1) (z 2) (z 3)
  by_cases h01 : ∃ a' c d, f0 a' false c d ≠ f0 a' true c d; swap
  · push Not at h01; exact hpeel 0 2 (by decide) 1 he1 fun z => by rw [hf0_eq, hf0_eq]; simpa using h01 (z 0) (z 2) (z 3)
  by_cases h02 : ∃ a' b d, f0 a' b false d ≠ f0 a' b true d; swap
  · push Not at h02; exact hpeel 0 3 (by decide) 2 he2 fun z => by rw [hf0_eq, hf0_eq]; simpa using h02 (z 0) (z 1) (z 3)
  by_cases h03 : ∃ a' b c, f0 a' b c false ≠ f0 a' b c true; swap
  · push Not at h03; exact hpeel 0 4 (by decide) 3 he3 fun z => by rw [hf0_eq, hf0_eq]; simpa using h03 (z 0) (z 1) (z 2)
  by_cases h10 : ∃ y z', f1 false y z' ≠ f1 true y z'; swap
  · push Not at h10; exact hpeel 1 0 (by decide) 0 (by rw [he0, Finset.pair_comm]) fun z => by rw [hf1_eq, hf1_eq]; simpa using h10 (z 4) (z 5)
  by_cases h14 : ∃ x z', f1 x false z' ≠ f1 x true z'; swap
  · push Not at h14; exact hpeel 1 2 (by decide) 4 he4 fun z => by rw [hf1_eq, hf1_eq]; simpa using h14 (z 0) (z 5)
  by_cases h15 : ∃ x y, f1 x y false ≠ f1 x y true; swap
  · push Not at h15; exact hpeel 1 3 (by decide) 5 he5 fun z => by rw [hf1_eq, hf1_eq]; simpa using h15 (z 0) (z 4)
  by_cases h21 : ∃ y z', f2 false y z' ≠ f2 true y z'; swap
  · push Not at h21; exact hpeel 2 0 (by decide) 1 (by rw [he1, Finset.pair_comm]) fun z => by rw [hf2_eq, hf2_eq]; simpa using h21 (z 4) (z 6)
  by_cases h24 : ∃ x z', f2 x false z' ≠ f2 x true z'; swap
  · push Not at h24; exact hpeel 2 1 (by decide) 4 (by rw [he4, Finset.pair_comm]) fun z => by rw [hf2_eq, hf2_eq]; simpa using h24 (z 1) (z 6)
  by_cases h26 : ∃ x y, f2 x y false ≠ f2 x y true; swap
  · push Not at h26; exact hpeel 2 4 (by decide) 6 he6 fun z => by rw [hf2_eq, hf2_eq]; simpa using h26 (z 1) (z 4)
  by_cases h32 : ∃ y, f3 false y ≠ f3 true y; swap
  · push Not at h32; exact hpeel 3 0 (by decide) 2 (by rw [he2, Finset.pair_comm]) fun z => by rw [hf3_eq, hf3_eq]; simpa using h32 (z 5)
  by_cases h35 : ∃ x, f3 x false ≠ f3 x true; swap
  · push Not at h35; exact hpeel 3 1 (by decide) 5 (by rw [he5, Finset.pair_comm]) fun z => by rw [hf3_eq, hf3_eq]; simpa using h35 (z 2)
  by_cases h43 : ∃ y, f4 false y ≠ f4 true y; swap
  · push Not at h43; exact hpeel 4 0 (by decide) 3 (by rw [he3, Finset.pair_comm]) fun z => by rw [hf4_eq, hf4_eq]; simpa using h43 (z 6)
  by_cases h46 : ∃ x, f4 x false ≠ f4 x true; swap
  · push Not at h46; exact hpeel 4 2 (by decide) 6 (by rw [he6, Finset.pair_comm]) fun z => by rw [hf4_eq, hf4_eq]; simpa using h46 (z 3)
  -- Helper proving the core `v3 = AND` case for ANY essential monotone `(p', g', a')`!
  have hcase_and (p' : Fin 7 → ℝ) (hp' : ∀ j, p' j ∈ Set.Icc (0 : ℝ) 1)
      (g' : Fin 5 → (Fin 7 → Bool) → Bool)
      (hg'_mono : ∀ i z z', (∀ j, z j = true → z' j = true) → g' i z = true → g' i z' = true)
      (hseen' : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g' i z = g' i z')
      (m0 : ℕ) (hm0 : m0 ∈ f4List) (hg0' : ∀ u, (lift4 0 1 2 3 m0).testBit (bits7 u) = g' 0 u)
      (m1 : ℕ) (hm1 : m1 ∈ f3List) (hg1' : ∀ u, (lift3 0 4 5 m1).testBit (bits7 u) = g' 1 u)
      (m2 : ℕ) (hm2 : m2 ∈ f3List) (hg2' : ∀ u, (lift3 1 4 6 m2).testBit (bits7 u) = g' 2 u)
      (hg3' : ∀ u, (lift2 2 5 8).testBit (bits7 u) = g' 3 u)
      (m4 : ℕ) (hm4 : m4 ∈ f2List) (hg4' : ∀ u, (lift2 3 6 m4).testBit (bits7 u) = g' 4 u)
      (a' : I) :
      min ((a' : ℝ) ^ k * eval7 p' (fun z => g' 0 z && g' 1 z && g' 2 z && g' 3 z && g' 4 z))
          ((1 - (a' : ℝ)) ^ k * eval7 p' (fun z => (!g' 0 z) && (!g' 1 z) && (!g' 2 z) && (!g' 3 z) && (!g' 4 z))) ≤ w := by
    let v0 := lift4 0 1 2 3 m0
    let v1 := lift3 0 4 5 m1
    let v2 := lift3 1 4 6 m2
    let v4 := lift2 3 6 m4
    have hv0_mem : v0 ∈ g0V0 := by rw [g0V0_eq]; exact List.mem_map_of_mem hm0
    have hv1_mem : v1 ∈ g0V1 := by rw [g0V1_eq]; exact List.mem_map_of_mem hm1
    have hv2_mem : v2 ∈ g0V2 := by rw [g0V2_eq]; exact List.mem_map_of_mem hm2
    have hv4_mem : v4 ∈ g0V4 := by rw [g0V4_eq]; exact List.mem_map_of_mem hm4
    rw [← g0Slices_fst] at hv0_mem
    obtain ⟨⟨v0', wits⟩, hmem_sl, hv0_eq⟩ := List.mem_map.mp hv0_mem
    dsimp only at hv0_eq
    have hsl_ok : checkG0Slice v0 wits = true := by
      rw [← hv0_eq]; exact List.all_eq_true.mp checkAllG0_ok (v0', wits) hmem_sl
    obtain ⟨wit, hwit_lt, hchk⟩ := checkG0Slice_extract hsl_ok hv1_mem hv2_mem hv4_mem
    let H := v0 &&& v1 &&& v2 &&& g0V3 &&& v4
    let T := (ALL128 - v0) &&& (ALL128 - v1) &&& (ALL128 - v2) &&& (ALL128 - g0V3) &&& (ALL128 - v4)
    have hleA : ∀ (P : ℕ → Bool), (List.range 128).foldl (fun acc z => if P z then acc ||| (2 ^ z) else acc) 0 ≤ ALL128 :=
      foldl_or_le_ALL128
    have hv0_le : v0 ≤ ALL128 := hleA _
    have hv1_le : v1 ≤ ALL128 := hleA _
    have hv2_le : v2 ≤ ALL128 := hleA _
    have hv3_le : g0V3 ≤ ALL128 := by rw [g0V3_eq]; exact hleA _
    have hv4_le : v4 ≤ ALL128 := hleA _
    have hH_bits : ∀ u : Fin 7 → Bool, H.testBit (bits7 u) = (g' 0 u && g' 1 u && g' 2 u && g' 3 u && g' 4 u) := fun u => by
      simp only [H, v0, v1, v2, v4, Nat.testBit_and, g0V3_eq, hg0' u, hg1' u, hg2' u, hg3' u, hg4' u]
    have hT_bits : ∀ u : Fin 7 → Bool, T.testBit (bits7 u) = ((!g' 0 u) && (!g' 1 u) && (!g' 2 u) && (!g' 3 u) && (!g' 4 u)) := fun u => by
      have hlt := testBit_bits7_lt u
      simp only [T, Nat.testBit_and, testBit_sub_ALL128 _ hv0_le _ hlt, testBit_sub_ALL128 _ hv1_le _ hlt,
        testBit_sub_ALL128 _ hv2_le _ hlt, testBit_sub_ALL128 _ hv3_le _ hlt, testBit_sub_ALL128 _ hv4_le _ hlt]
      simp only [v0, v1, v2, v4, g0V3_eq, hg0' u, hg1' u, hg2' u, hg3' u, hg4' u]
    have hland_lt : ∀ x y : ℕ, x < 2 ^ 128 → (x &&& y) < 2 ^ 128 := fun x y hx =>
      lt_of_le_of_lt (Nat.and_le_left) hx
    have hA_lt : ALL128 < 2 ^ 128 := by decide
    have hH_lt : H < 2 ^ 128 :=
      hland_lt _ _ (hland_lt _ _ (hland_lt _ _ (hland_lt _ _ (lt_of_le_of_lt hv0_le hA_lt))))
    have hT_lt : T < 2 ^ 128 :=
      hland_lt _ _ (hland_lt _ _ (hland_lt _ _ (hland_lt _ _ (lt_of_le_of_lt (Nat.sub_le _ _) hA_lt))))
    refine checkOne_dispatch ho hn h5k hmk p' hp' e he_inj g' hg'_mono hseen' H T hH_bits hT_bits hH_lt hT_lt g0PbTree wit hchk ?_ a' hw
    intro hw22 hHsub hTsub b0 w0 hw0
    have hk_lt : wit - 22 < 106 := by omega
    by_cases hk84 : wit - 22 < 84
    · have hval := List.all_eq_true.mp g0PbTree_valid (wit - 22) (List.mem_range.mpr hk84)
      dsimp only at hval
      simp only [beq_iff_eq] at hval
      set sym := (wit - 22) / 21
      let oi : Fin 21 := ⟨(wit - 22) % 21, Nat.mod_lt _ (by decide)⟩
      let σ := aut0Equiv sym
      set fl := (sym / 2 == 1)
      have hep : aut0Perm (sym % 2) = σ := funext fun j => (aut0Equiv_apply sym j).symm
      rw [hval, hep] at hHsub hTsub
      have hmH := evalMask_mono hHsub p' hp'
      have hmT := evalMask_mono hTsub p' hp'
      rw [evalMask_pullback] at hmH hmT
      let q7 : Fin 7 → ℝ := fun j => if fl then 1 - p' (σ.symm j) else p' (σ.symm j)
      have hq7 : ∀ j, q7 j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
        dsimp only [q7]; cases fl <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact hp' _
        · exact ⟨sub_nonneg.mpr (hp' _).2, sub_le_self _ (hp' _).1⟩
      have hq7_def : (fun j => if fl = true then 1 - p' (σ.symm j) else p' (σ.symm j)) = q7 := rfl
      rw [hq7_def] at hmH hmT
      by_cases hfl : sym / 2 = 1
      · rw [if_pos hfl] at hmH hmT
        let b1 : I := ⟨1 - (b0 : ℝ), sub_nonneg.mpr b0.property.2, sub_le_self _ b0.property.1⟩
        have hcert := g0OrbsRaw_sound oi q7 hq7 hmk hm_pos (b := b1) hw0
        have hsw : min ((b1 : ℝ) ^ k * evalMask (g0OrbsRaw.getD oi.val (0, 0)).1 q7)
            ((1 - (b1 : ℝ)) ^ k * evalMask (g0OrbsRaw.getD oi.val (0, 0)).2 q7) =
            min ((b0 : ℝ) ^ k * evalMask (g0OrbsRaw.getD oi.val (0, 0)).2 q7)
            ((1 - (b0 : ℝ)) ^ k * evalMask (g0OrbsRaw.getD oi.val (0, 0)).1 q7) := by
          dsimp only [b1]; rw [show (1 : ℝ) - (1 - (b0 : ℝ)) = (b0 : ℝ) by ring, min_comm]
        rw [hsw] at hcert
        exact (min_le_min (mul_le_mul_of_nonneg_left hmH (pow_nonneg b0.property.1 k))
          (mul_le_mul_of_nonneg_left hmT (pow_nonneg (sub_nonneg.mpr b0.property.2) k))).trans hcert
      · rw [if_neg hfl] at hmH hmT
        have hcert := g0OrbsRaw_sound oi q7 hq7 hmk hm_pos (b := b0) hw0
        exact (min_le_min (mul_le_mul_of_nonneg_left hmH (pow_nonneg b0.property.1 k))
          (mul_le_mul_of_nonneg_left hmT (pow_nonneg (sub_nonneg.mpr b0.property.2) k))).trans hcert
    · -- `84 ≤ wit - 22 < 106` → `g0PbTree.get (wit - 22) = (0, 0)` → `H = 0 ∧ T = 0`!
      have hoob := List.all_eq_true.mp g0PbTree_oob (wit - 22) (List.mem_range.mpr hk_lt)
      rw [if_neg hk84, beq_iff_eq] at hoob
      rw [hoob] at hHsub; simp at hHsub; rw [← hHsub]
      have h0 : evalMask 0 p' = 0 := by unfold evalMask; simp
      rw [h0, mul_zero]
      have hw_nn : 0 ≤ w0 := by
        have hmem : min ((1 - (0 : ℝ)) ^ 3 * (0 : ℝ) ^ ((n - 3) / 2))
            ((3 * (0 : ℝ) ^ 2 - 2 * (0 : ℝ) ^ 3) * (1 - (0 : ℝ)) ^ ((n - 3) / 2)) ∈
            groupPairsValues ((n - 3) / 2) := ⟨0, by simp, 0, by simp, rfl⟩
        have := hw0.2 hmem; simp at this; exact this
      exact (min_le_left _ _).trans hw_nn
  -- Verify monotonicity of `f0..f4` and extract their masks!
  have hf0_m : ∀ a1 a2 b1 b2 c1 c2 d1 d2, (a1 = true → a2 = true) → (b1 = true → b2 = true) →
      (c1 = true → c2 = true) → (d1 = true → d2 = true) → f0 a1 b1 c1 d1 = true → f0 a2 b2 c2 d2 = true :=
    fun _ _ _ _ _ _ _ _ ha hb hc hd => hg_mono 0 _ _ fun j => by fin_cases j <;> intro hj <;> simp only [zOf] at hj ⊢ <;> first | exact ha hj | exact hb hj | exact hc hj | exact hd hj | exact hj
  have hf1_m : ∀ a1 a2 b1 b2 c1 c2, (a1 = true → a2 = true) → (b1 = true → b2 = true) →
      (c1 = true → c2 = true) → f1 a1 b1 c1 = true → f1 a2 b2 c2 = true :=
    fun _ _ _ _ _ _ ha hb hc => hg_mono 1 _ _ fun j => by fin_cases j <;> intro hj <;> simp only [zOf] at hj ⊢ <;> first | exact ha hj | exact hb hj | exact hc hj | exact hj
  have hf2_m : ∀ a1 a2 b1 b2 c1 c2, (a1 = true → a2 = true) → (b1 = true → b2 = true) →
      (c1 = true → c2 = true) → f2 a1 b1 c1 = true → f2 a2 b2 c2 = true :=
    fun _ _ _ _ _ _ ha hb hc => hg_mono 2 _ _ fun j => by fin_cases j <;> intro hj <;> simp only [zOf] at hj ⊢ <;> first | exact ha hj | exact hb hj | exact hc hj | exact hj
  have hf3_m : ∀ a1 a2 b1 b2, (a1 = true → a2 = true) → (b1 = true → b2 = true) → f3 a1 b1 = true → f3 a2 b2 = true :=
    fun _ _ _ _ ha hb => hg_mono 3 _ _ fun j => by fin_cases j <;> intro hj <;> simp only [zOf] at hj ⊢ <;> first | exact ha hj | exact hb hj | exact hj
  have hf4_m : ∀ a1 a2 b1 b2, (a1 = true → a2 = true) → (b1 = true → b2 = true) → f4 a1 b1 = true → f4 a2 b2 = true :=
    fun _ _ _ _ ha hb => hg_mono 4 _ _ fun j => by fin_cases j <;> intro hj <;> simp only [zOf] at hj ⊢ <;> first | exact ha hj | exact hb hj | exact hj
  have hm3 : mask2Of f3 ∈ f2List := mask2Of_mem_f2List hf3_m h32 h35
  simp only [f2List, List.mem_cons, List.not_mem_nil, or_false] at hm3
  rcases hm3 with hm3_and | hm3_or
  · -- Direct `v3 = AND` (`mask2Of f3 = 8`)!
    refine hcase_and p hp g hg_mono hseen
      (mask4Of f0) (mask4Of_mem_f4List hf0_m h00 h01 h02 h03)
      (fun u => by unfold lift4; rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and,
        coord0 u, coord1 u, coord2 u, coord3 u,
        mask4Of_testBit, hf0_eq])
      (mask3Of f1) (mask3Of_mem_f3List hf1_m h10 h14 h15)
      (fun u => by unfold lift3; rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and,
        coord0 u, coord4 u, coord5 u, mask3Of_testBit, hf1_eq])
      (mask3Of f2) (mask3Of_mem_f3List hf2_m h21 h24 h26)
      (fun u => by unfold lift3; rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and,
        coord1 u, coord4 u, coord6 u, mask3Of_testBit, hf2_eq])
      (fun u => by unfold lift2; rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and,
        coord2 u, coord5 u, ← hm3_and, mask2Of_testBit, hf3_eq])
      (mask2Of f4) (mask2Of_mem_f2List hf4_m h43 h46)
      (fun u => by unfold lift2; rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and,
        coord3 u, coord6 u, mask2Of_testBit, hf4_eq]) a
  · -- Dual `v3 = OR` (`mask2Of f3 = 14`): bitflip + H/T swap sends `OR` to `AND`!
    let pF : Fin 7 → ℝ := fun j => 1 - p j
    have hpF : ∀ j, pF j ∈ Set.Icc (0 : ℝ) 1 := fun j => ⟨sub_nonneg.mpr (hp j).2, sub_le_self _ (hp j).1⟩
    let gF : Fin 5 → (Fin 7 → Bool) → Bool := fun i z => !(g i (fun j => !(z j)))
    have hgF_mono : ∀ i z z', (∀ j, z j = true → z' j = true) → gF i z = true → gF i z' = true := by
      intro i z z' hle h1
      simp only [gF, Bool.not_eq_true'] at h1 ⊢
      cases hc : g i (fun j => !z' j)
      · rfl
      · exfalso
        have hle' : ∀ j, (!z' j) = true → (!z j) = true := fun j hj => by
          cases hz : z j
          · rfl
          · rw [hle j hz] at hj; simp at hj
        have := hg_mono i _ _ hle' hc; rw [h1] at this; exact Bool.false_ne_true this
    have hseenF : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → gF i z = gF i z' := fun i z z' hs => by
      dsimp only [gF]; congr 1; exact hseen i _ _ fun j hj => congrArg (!·) (hs j hj)
    let f0F := fun a1 b1 c1 d1 => !(f0 (!a1) (!b1) (!c1) (!d1))
    let f1F := fun a1 b1 c1 => !(f1 (!a1) (!b1) (!c1))
    let f2F := fun a1 b1 c1 => !(f2 (!a1) (!b1) (!c1))
    let f3F := fun a1 b1 => !(f3 (!a1) (!b1))
    let f4F := fun a1 b1 => !(f4 (!a1) (!b1))
    have hf0F_eq (z : Fin 7 → Bool) : gF 0 z = f0F (z 0) (z 1) (z 2) (z 3) := by simp [gF, f0F, hf0_eq]
    have hf1F_eq (z : Fin 7 → Bool) : gF 1 z = f1F (z 0) (z 4) (z 5) := by simp [gF, f1F, hf1_eq]
    have hf2F_eq (z : Fin 7 → Bool) : gF 2 z = f2F (z 1) (z 4) (z 6) := by simp [gF, f2F, hf2_eq]
    have hf3F_eq (z : Fin 7 → Bool) : gF 3 z = f3F (z 2) (z 5) := by simp [gF, f3F, hf3_eq]
    have hf4F_eq (z : Fin 7 → Bool) : gF 4 z = f4F (z 3) (z 6) := by simp [gF, f4F, hf4_eq]
    have hm3F : mask2Of f3F = 8 := by
      have hbit (x y : Bool) : f3 x y = (x || y) := by
        have := mask2Of_testBit f3 x y; rw [hm3_or] at this; cases x <;> cases y <;> exact this.symm.trans (by decide)
      unfold mask2Of f3F; simp [hbit]
    have hflip_eval (bl : Bool) :
        eval7 pF (fun z => if bl then gF 0 z && gF 1 z && gF 2 z && gF 3 z && gF 4 z
                           else (!gF 0 z) && (!gF 1 z) && (!gF 2 z) && (!gF 3 z) && (!gF 4 z)) =
        eval7 p (fun z => if bl then (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)
                          else g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) := by
      let flE : (Fin 7 → Bool) ≃ (Fin 7 → Bool) :=
        { toFun := fun z j => !(z j), invFun := fun z j => !(z j),
          left_inv := fun z => funext fun j => Bool.not_not _, right_inv := fun z => funext fun j => Bool.not_not _ }
      unfold eval7; rw [← Equiv.sum_comp flE]
      apply Finset.sum_congr rfl; intro z _
      have hmu : mu7 pF (flE z) = mu7 p z := by
        unfold mu7; apply Finset.prod_congr rfl; intro j _
        simp only [pF, flE, Equiv.coe_fn_mk]; cases z j <;> simp
      rw [hmu]; congr 1
      simp only [gF, flE, Equiv.coe_fn_mk, Bool.not_not]
    let aF : I := ⟨1 - (a : ℝ), sub_nonneg.mpr a.property.2, sub_le_self _ a.property.1⟩
    have hsub := hcase_and pF hpF gF hgF_mono hseenF
      (mask4Of f0F) (mask4Of_mem_f4List
        (fun a1 a2 b1 b2 c1 c2 d1 d2 ha hb hc hd h => by
          have := hgF_mono 0 (zOf a1 b1 c1 d1 false false false) (zOf a2 b2 c2 d2 false false false)
            (fun j => by fin_cases j <;> intro hj <;> simp only [zOf] at hj ⊢ <;> first | exact ha hj | exact hb hj | exact hc hj | exact hd hj | exact hj) (by simpa [hf0F_eq] using h)
          simpa [hf0F_eq] using this)
        (by obtain ⟨b, c, d, h⟩ := h00; exact ⟨!b, !c, !d, by simp [f0F, h.symm]⟩)
        (by obtain ⟨a', c, d, h⟩ := h01; exact ⟨!a', !c, !d, by simp [f0F, h.symm]⟩)
        (by obtain ⟨a', b, d, h⟩ := h02; exact ⟨!a', !b, !d, by simp [f0F, h.symm]⟩)
        (by obtain ⟨a', b, c, h⟩ := h03; exact ⟨!a', !b, !c, by simp [f0F, h.symm]⟩))
      (fun u => by unfold lift4; rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and,
        coord0 u, coord1 u, coord2 u, coord3 u,
        mask4Of_testBit, hf0F_eq])
      (mask3Of f1F) (mask3Of_mem_f3List
        (fun a1 a2 b1 b2 c1 c2 ha hb hc h => by
          have := hgF_mono 1 (zOf a1 false false false b1 c1 false) (zOf a2 false false false b2 c2 false)
            (fun j => by fin_cases j <;> intro hj <;> simp only [zOf] at hj ⊢ <;> first | exact ha hj | exact hb hj | exact hc hj | exact hj) (by simpa [hf1F_eq] using h)
          simpa [hf1F_eq] using this)
        (by obtain ⟨y, z', h⟩ := h10; exact ⟨!y, !z', by simp [f1F, h.symm]⟩)
        (by obtain ⟨x, z', h⟩ := h14; exact ⟨!x, !z', by simp [f1F, h.symm]⟩)
        (by obtain ⟨x, y, h⟩ := h15; exact ⟨!x, !y, by simp [f1F, h.symm]⟩))
      (fun u => by unfold lift3; rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and,
        coord0 u, coord4 u, coord5 u, mask3Of_testBit, hf1F_eq])
      (mask3Of f2F) (mask3Of_mem_f3List
        (fun a1 a2 b1 b2 c1 c2 ha hb hc h => by
          have := hgF_mono 2 (zOf false a1 false false b1 false c1) (zOf false a2 false false b2 false c2)
            (fun j => by fin_cases j <;> intro hj <;> simp only [zOf] at hj ⊢ <;> first | exact ha hj | exact hb hj | exact hc hj | exact hj) (by simpa [hf2F_eq] using h)
          simpa [hf2F_eq] using this)
        (by obtain ⟨y, z', h⟩ := h21; exact ⟨!y, !z', by simp [f2F, h.symm]⟩)
        (by obtain ⟨x, z', h⟩ := h24; exact ⟨!x, !z', by simp [f2F, h.symm]⟩)
        (by obtain ⟨x, y, h⟩ := h26; exact ⟨!x, !y, by simp [f2F, h.symm]⟩))
      (fun u => by unfold lift3; rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and,
        coord1 u, coord4 u, coord6 u, mask3Of_testBit, hf2F_eq])
      (fun u => by unfold lift2; rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and,
        coord2 u, coord5 u, ← hm3F, mask2Of_testBit, hf3F_eq])
      (mask2Of f4F) (mask2Of_mem_f2List
        (fun a1 a2 b1 b2 ha hb h => by
          have := hgF_mono 4 (zOf false false false a1 false false b1) (zOf false false false a2 false false b2)
            (fun j => by fin_cases j <;> intro hj <;> simp only [zOf] at hj ⊢ <;> first | exact ha hj | exact hb hj | exact hj) (by simpa [hf4F_eq] using h)
          simpa [hf4F_eq] using this)
        (by obtain ⟨y, h⟩ := h43; exact ⟨!y, by simp [f4F, h.symm]⟩)
        (by obtain ⟨x, h⟩ := h46; exact ⟨!x, by simp [f4F, h.symm]⟩))
      (fun u => by unfold lift2; rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and,
        coord3 u, coord6 u, mask2Of_testBit, hf4F_eq]) aF
    have hH_fl : eval7 pF (fun z => gF 0 z && gF 1 z && gF 2 z && gF 3 z && gF 4 z) =
        eval7 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) := by simpa using hflip_eval true
    have hT_fl : eval7 pF (fun z => (!gF 0 z) && (!gF 1 z) && (!gF 2 z) && (!gF 3 z) && (!gF 4 z)) =
        eval7 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) := by simpa using hflip_eval false
    rw [hH_fl, hT_fl] at hsub
    have hsw : min ((aF : ℝ) ^ k * eval7 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)))
        ((1 - (aF : ℝ)) ^ k * eval7 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z)) =
        min ((a : ℝ) ^ k * eval7 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z))
        ((1 - (a : ℝ)) ^ k * eval7 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z))) := by
      dsimp only [aF]; rw [show (1 : ℝ) - (1 - (a : ℝ)) = (a : ℝ) by ring, min_comm]
    rwa [hsw] at hsub

private lemma g71_core_le {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n) (h5k : n = 5 + 2 * k)
    (hmk : (n - 3) / 2 = k + 1)
    (p : Fin 7 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (e : Fin 7 → Die 5) (he_inj : Function.Injective e)
    (he0 : (e 0).val = {0, 1}) (he1 : (e 1).val = {0, 2}) (he2 : (e 2).val = {0, 3})
    (he3 : (e 3).val = {1, 2}) (he4 : (e 4).val = {1, 3}) (he5 : (e 5).val = {2, 4})
    (he6 : (e 6).val = {3, 4})
    (g : Fin 5 → (Fin 7 → Bool) → Bool)
    (hg_mono : ∀ i z z', (∀ j, z j = true → z' j = true) → g i z = true → g i z' = true)
    (hseen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z')
    (a : I) {w : ℝ} (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    min ((a : ℝ) ^ k * eval7 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z))
        ((1 - (a : ℝ)) ^ k * eval7 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z))) ≤ w := by
  classical
  have hm_pos : 0 < (n - 3) / 2 := by omega
  have hcov_erase (j0 : Fin 7) : BinaryReduction.Sparse.Covers ((Finset.univ.image e).erase (e j0)) := by
    intro i
    have hmem (j : Fin 7) (hj : j ≠ j0) (hi : i ∈ (e j).val) :
        ∃ d ∈ (Finset.univ.image e).erase (e j0), i ∈ d.val :=
      ⟨e j, Finset.mem_erase.mpr ⟨fun he => hj (he_inj he), Finset.mem_image_of_mem e (Finset.mem_univ j)⟩, hi⟩
    fin_cases i <;> fin_cases j0 <;> dsimp only
    all_goals first
      | (refine hmem 0 (by decide) ?_; rw [he0]; decide)
      | (refine hmem 1 (by decide) ?_; rw [he1]; decide)
      | (refine hmem 2 (by decide) ?_; rw [he2]; decide)
      | (refine hmem 3 (by decide) ?_; rw [he3]; decide)
      | (refine hmem 4 (by decide) ?_; rw [he4]; decide)
      | (refine hmem 5 (by decide) ?_; rw [he5]; decide)
      | (refine hmem 6 (by decide) ?_; rw [he6]; decide)
  have hpeel (i0 k0 : Fin 5) (hik : i0 ≠ k0) (j0 : Fin 7) (hpj : (e j0).val = {i0, k0})
      (hign : ∀ z, g i0 (Function.update z j0 false) = g i0 (Function.update z j0 true)) :
      min ((a : ℝ) ^ k * eval7 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z))
          ((1 - (a : ℝ)) ^ k * eval7 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z))) ≤ w := by
    obtain ⟨q', t', _, hcard6, hH', hT'⟩ := peel_eval7_edge p hp e he_inj g hseen i0 k0 hik j0 hpj hign (hcov_erase j0)
    exact (min_le_min (mul_le_mul_of_nonneg_left hH' (pow_nonneg a.property.1 k))
      (mul_le_mul_of_nonneg_left hT' (pow_nonneg (sub_nonneg.mpr a.property.2) k))).trans
      (lift_bin5_floorPay_le ho hn h5k q' t' hcard6 a hw)
  let zOf (b0 b1 b2 b3 b4 b5 b6 : Bool) : Fin 7 → Bool :=
    fun j => match j with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6
  let f0 (x0 x1 x2 : Bool) : Bool := g 0 (zOf x0 x1 x2 false false false false)
  let f1 (x0 x3 x4 : Bool) : Bool := g 1 (zOf x0 false false x3 x4 false false)
  let f2 (x1 x3 x5 : Bool) : Bool := g 2 (zOf false x1 false x3 false x5 false)
  let f3 (x2 x4 x6 : Bool) : Bool := g 3 (zOf false false x2 false x4 false x6)
  let f4 (x5 x6 : Bool) : Bool := g 4 (zOf false false false false false x5 x6)
  have hf0_eq (z : Fin 7 → Bool) : g 0 z = f0 (z 0) (z 1) (z 2) :=
    hseen 0 z _ fun j hj => by fin_cases j <;> simp [he0, he1, he2, he3, he4, he5, he6, zOf] at hj ⊢
  have hf1_eq (z : Fin 7 → Bool) : g 1 z = f1 (z 0) (z 3) (z 4) :=
    hseen 1 z _ fun j hj => by fin_cases j <;> simp [he0, he1, he2, he3, he4, he5, he6, zOf] at hj ⊢
  have hf2_eq (z : Fin 7 → Bool) : g 2 z = f2 (z 1) (z 3) (z 5) :=
    hseen 2 z _ fun j hj => by fin_cases j <;> simp [he0, he1, he2, he3, he4, he5, he6, zOf] at hj ⊢
  have hf3_eq (z : Fin 7 → Bool) : g 3 z = f3 (z 2) (z 4) (z 6) :=
    hseen 3 z _ fun j hj => by fin_cases j <;> simp [he0, he1, he2, he3, he4, he5, he6, zOf] at hj ⊢
  have hf4_eq (z : Fin 7 → Bool) : g 4 z = f4 (z 5) (z 6) :=
    hseen 4 z _ fun j hj => by fin_cases j <;> simp [he0, he1, he2, he3, he4, he5, he6, zOf] at hj ⊢
  by_cases h00 : ∃ y z', f0 false y z' ≠ f0 true y z'; swap
  · push Not at h00; exact hpeel 0 1 (by decide) 0 he0 fun z => by rw [hf0_eq, hf0_eq]; simpa using h00 (z 1) (z 2)
  by_cases h01 : ∃ x z', f0 x false z' ≠ f0 x true z'; swap
  · push Not at h01; exact hpeel 0 2 (by decide) 1 he1 fun z => by rw [hf0_eq, hf0_eq]; simpa using h01 (z 0) (z 2)
  by_cases h02 : ∃ x y, f0 x y false ≠ f0 x y true; swap
  · push Not at h02; exact hpeel 0 3 (by decide) 2 he2 fun z => by rw [hf0_eq, hf0_eq]; simpa using h02 (z 0) (z 1)
  by_cases h10 : ∃ y z', f1 false y z' ≠ f1 true y z'; swap
  · push Not at h10; exact hpeel 1 0 (by decide) 0 (by rw [he0, Finset.pair_comm]) fun z => by rw [hf1_eq, hf1_eq]; simpa using h10 (z 3) (z 4)
  by_cases h13 : ∃ x z', f1 x false z' ≠ f1 x true z'; swap
  · push Not at h13; exact hpeel 1 2 (by decide) 3 he3 fun z => by rw [hf1_eq, hf1_eq]; simpa using h13 (z 0) (z 4)
  by_cases h14 : ∃ x y, f1 x y false ≠ f1 x y true; swap
  · push Not at h14; exact hpeel 1 3 (by decide) 4 he4 fun z => by rw [hf1_eq, hf1_eq]; simpa using h14 (z 0) (z 3)
  by_cases h21 : ∃ y z', f2 false y z' ≠ f2 true y z'; swap
  · push Not at h21; exact hpeel 2 0 (by decide) 1 (by rw [he1, Finset.pair_comm]) fun z => by rw [hf2_eq, hf2_eq]; simpa using h21 (z 3) (z 5)
  by_cases h23 : ∃ x z', f2 x false z' ≠ f2 x true z'; swap
  · push Not at h23; exact hpeel 2 1 (by decide) 3 (by rw [he3, Finset.pair_comm]) fun z => by rw [hf2_eq, hf2_eq]; simpa using h23 (z 1) (z 5)
  by_cases h25 : ∃ x y, f2 x y false ≠ f2 x y true; swap
  · push Not at h25; exact hpeel 2 4 (by decide) 5 he5 fun z => by rw [hf2_eq, hf2_eq]; simpa using h25 (z 1) (z 3)
  by_cases h32 : ∃ y z', f3 false y z' ≠ f3 true y z'; swap
  · push Not at h32; exact hpeel 3 0 (by decide) 2 (by rw [he2, Finset.pair_comm]) fun z => by rw [hf3_eq, hf3_eq]; simpa using h32 (z 4) (z 6)
  by_cases h34 : ∃ x z', f3 x false z' ≠ f3 x true z'; swap
  · push Not at h34; exact hpeel 3 1 (by decide) 4 (by rw [he4, Finset.pair_comm]) fun z => by rw [hf3_eq, hf3_eq]; simpa using h34 (z 2) (z 6)
  by_cases h36 : ∃ x y, f3 x y false ≠ f3 x y true; swap
  · push Not at h36; exact hpeel 3 4 (by decide) 6 he6 fun z => by rw [hf3_eq, hf3_eq]; simpa using h36 (z 2) (z 4)
  by_cases h45 : ∃ y, f4 false y ≠ f4 true y; swap
  · push Not at h45; exact hpeel 4 2 (by decide) 5 (by rw [he5, Finset.pair_comm]) fun z => by rw [hf4_eq, hf4_eq]; simpa using h45 (z 6)
  by_cases h46 : ∃ x, f4 x false ≠ f4 x true; swap
  · push Not at h46; exact hpeel 4 3 (by decide) 6 (by rw [he6, Finset.pair_comm]) fun z => by rw [hf4_eq, hf4_eq]; simpa using h46 (z 5)
  have hcase_and (p' : Fin 7 → ℝ) (hp' : ∀ j, p' j ∈ Set.Icc (0 : ℝ) 1)
      (g' : Fin 5 → (Fin 7 → Bool) → Bool)
      (hg'_mono : ∀ i z z', (∀ j, z j = true → z' j = true) → g' i z = true → g' i z' = true)
      (hseen' : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g' i z = g' i z')
      (m0 : ℕ) (hm0 : m0 ∈ f3List) (hg0' : ∀ u, (lift3 0 1 2 m0).testBit (bits7 u) = g' 0 u)
      (m1 : ℕ) (hm1 : m1 ∈ f3List) (hg1' : ∀ u, (lift3 0 3 4 m1).testBit (bits7 u) = g' 1 u)
      (m2 : ℕ) (hm2 : m2 ∈ f3List) (hg2' : ∀ u, (lift3 1 3 5 m2).testBit (bits7 u) = g' 2 u)
      (m3 : ℕ) (hm3 : m3 ∈ f3List) (hg3' : ∀ u, (lift3 2 4 6 m3).testBit (bits7 u) = g' 3 u)
      (hg4' : ∀ u, (lift2 5 6 8).testBit (bits7 u) = g' 4 u)
      (a' : I) :
      min ((a' : ℝ) ^ k * eval7 p' (fun z => g' 0 z && g' 1 z && g' 2 z && g' 3 z && g' 4 z))
          ((1 - (a' : ℝ)) ^ k * eval7 p' (fun z => (!g' 0 z) && (!g' 1 z) && (!g' 2 z) && (!g' 3 z) && (!g' 4 z))) ≤ w := by
    let v0 := lift3 0 1 2 m0
    let v1 := lift3 0 3 4 m1
    let v2 := lift3 1 3 5 m2
    let v3 := lift3 2 4 6 m3
    have hv0_mem : v0 ∈ g1V0 := by rw [g1V0_eq]; exact List.mem_map_of_mem hm0
    have hv1_mem : v1 ∈ g1V1 := by rw [g1V1_eq]; exact List.mem_map_of_mem hm1
    have hv2_mem : v2 ∈ g1V2 := by rw [g1V2_eq]; exact List.mem_map_of_mem hm2
    have hv3_mem : v3 ∈ g1V3 := by rw [g1V3_eq]; exact List.mem_map_of_mem hm3
    have hpair_mem : (v0, v1) ∈ g1Slices.map (fun x => (x.1, x.2.1)) := by
      rw [g1Slices_fst, List.mem_flatMap]
      exact ⟨v0, hv0_mem, List.mem_map_of_mem hv1_mem⟩
    obtain ⟨⟨v0', v1', wits⟩, hmem_sl, hpair_eq⟩ := List.mem_map.mp hpair_mem
    have h0eq : v0' = v0 := congrArg Prod.fst hpair_eq
    have h1eq : v1' = v1 := congrArg Prod.snd hpair_eq
    have hsl_ok : checkG1Slice v0 v1 wits = true := by
      rw [← h0eq, ← h1eq]; exact List.all_eq_true.mp checkAllG1_ok (v0', v1', wits) hmem_sl
    obtain ⟨wit, hwit_lt, hchk⟩ := checkG1Slice_extract hsl_ok hv2_mem hv3_mem
    let H := v0 &&& v1 &&& g1V4 &&& v2 &&& v3
    let T := (ALL128 - v0) &&& (ALL128 - v1) &&& (ALL128 - g1V4) &&& (ALL128 - v2) &&& (ALL128 - v3)
    have hleA : ∀ (P : ℕ → Bool), (List.range 128).foldl (fun acc z => if P z then acc ||| (2 ^ z) else acc) 0 ≤ ALL128 :=
      foldl_or_le_ALL128
    have hv0_le : v0 ≤ ALL128 := hleA _
    have hv1_le : v1 ≤ ALL128 := hleA _
    have hv2_le : v2 ≤ ALL128 := hleA _
    have hv3_le : v3 ≤ ALL128 := hleA _
    have hv4_le : g1V4 ≤ ALL128 := by rw [g1V4_eq]; exact hleA _
    have hH_bits : ∀ u : Fin 7 → Bool, H.testBit (bits7 u) = (g' 0 u && g' 1 u && g' 2 u && g' 3 u && g' 4 u) := fun u => by
      simp only [H, v0, v1, v2, v3, Nat.testBit_and, g1V4_eq, hg0' u, hg1' u, hg2' u, hg3' u, hg4' u]; ac_rfl
    have hT_bits : ∀ u : Fin 7 → Bool, T.testBit (bits7 u) = ((!g' 0 u) && (!g' 1 u) && (!g' 2 u) && (!g' 3 u) && (!g' 4 u)) := fun u => by
      have hlt := testBit_bits7_lt u
      simp only [T, Nat.testBit_and, testBit_sub_ALL128 _ hv0_le _ hlt, testBit_sub_ALL128 _ hv1_le _ hlt,
        testBit_sub_ALL128 _ hv2_le _ hlt, testBit_sub_ALL128 _ hv3_le _ hlt, testBit_sub_ALL128 _ hv4_le _ hlt]
      simp only [v0, v1, v2, v3, g1V4_eq, hg0' u, hg1' u, hg2' u, hg3' u, hg4' u]; ac_rfl
    have hland_lt : ∀ x y : ℕ, x < 2 ^ 128 → (x &&& y) < 2 ^ 128 := fun x y hx =>
      lt_of_le_of_lt (Nat.and_le_left) hx
    have hA_lt : ALL128 < 2 ^ 128 := by decide
    have hH_lt : H < 2 ^ 128 :=
      hland_lt _ _ (hland_lt _ _ (hland_lt _ _ (hland_lt _ _ (lt_of_le_of_lt hv0_le hA_lt))))
    have hT_lt : T < 2 ^ 128 :=
      hland_lt _ _ (hland_lt _ _ (hland_lt _ _ (hland_lt _ _ (lt_of_le_of_lt (Nat.sub_le _ _) hA_lt))))
    refine checkOne_dispatch ho hn h5k hmk p' hp' e he_inj g' hg'_mono hseen' H T hH_bits hT_bits hH_lt hT_lt g1PbTree wit hchk ?_ a' hw
    intro hw22 hHsub hTsub b0 w0 hw0
    have hk_lt : wit - 22 < 490 := by omega
    by_cases hk288 : wit - 22 < 288
    · have hval := List.all_eq_true.mp g1PbTree_valid (wit - 22) (List.mem_range.mpr hk288)
      dsimp only at hval
      simp only [beq_iff_eq] at hval
      set sym := (wit - 22) / 36
      let oi : Fin 36 := ⟨(wit - 22) % 36, Nat.mod_lt _ (by decide)⟩
      let σ := aut1Equiv sym
      set fl := (sym / 4 == 1)
      have hep : aut1Perm (sym % 4) = σ := funext fun j => (aut1Equiv_apply sym j).symm
      rw [hval, hep] at hHsub hTsub
      have hmH := evalMask_mono hHsub p' hp'
      have hmT := evalMask_mono hTsub p' hp'
      rw [evalMask_pullback] at hmH hmT
      let q7 : Fin 7 → ℝ := fun j => if fl then 1 - p' (σ.symm j) else p' (σ.symm j)
      have hq7 : ∀ j, q7 j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
        dsimp only [q7]; cases fl <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact hp' _
        · exact ⟨sub_nonneg.mpr (hp' _).2, sub_le_self _ (hp' _).1⟩
      have hq7_def : (fun j => if fl = true then 1 - p' (σ.symm j) else p' (σ.symm j)) = q7 := rfl
      rw [hq7_def] at hmH hmT
      by_cases hfl : sym / 4 = 1
      · rw [if_pos hfl] at hmH hmT
        let b1 : I := ⟨1 - (b0 : ℝ), sub_nonneg.mpr b0.property.2, sub_le_self _ b0.property.1⟩
        have hcert := g1OrbsRaw_sound oi q7 hq7 hmk hm_pos (b := b1) hw0
        have hsw : min ((b1 : ℝ) ^ k * evalMask (g1OrbsRaw.getD oi.val (0, 0)).1 q7)
            ((1 - (b1 : ℝ)) ^ k * evalMask (g1OrbsRaw.getD oi.val (0, 0)).2 q7) =
            min ((b0 : ℝ) ^ k * evalMask (g1OrbsRaw.getD oi.val (0, 0)).2 q7)
            ((1 - (b0 : ℝ)) ^ k * evalMask (g1OrbsRaw.getD oi.val (0, 0)).1 q7) := by
          dsimp only [b1]; rw [show (1 : ℝ) - (1 - (b0 : ℝ)) = (b0 : ℝ) by ring, min_comm]
        rw [hsw] at hcert
        exact (min_le_min (mul_le_mul_of_nonneg_left hmH (pow_nonneg b0.property.1 k))
          (mul_le_mul_of_nonneg_left hmT (pow_nonneg (sub_nonneg.mpr b0.property.2) k))).trans hcert
      · rw [if_neg hfl] at hmH hmT
        have hcert := g1OrbsRaw_sound oi q7 hq7 hmk hm_pos (b := b0) hw0
        exact (min_le_min (mul_le_mul_of_nonneg_left hmH (pow_nonneg b0.property.1 k))
          (mul_le_mul_of_nonneg_left hmT (pow_nonneg (sub_nonneg.mpr b0.property.2) k))).trans hcert
    · have hoob := List.all_eq_true.mp g1PbTree_oob (wit - 22) (List.mem_range.mpr hk_lt)
      rw [if_neg hk288, beq_iff_eq] at hoob
      rw [hoob] at hHsub; simp at hHsub; rw [← hHsub]
      have h0 : evalMask 0 p' = 0 := by unfold evalMask; simp
      rw [h0, mul_zero]
      have hw_nn : 0 ≤ w0 := by
        have hmem : min ((1 - (0 : ℝ)) ^ 3 * (0 : ℝ) ^ ((n - 3) / 2))
            ((3 * (0 : ℝ) ^ 2 - 2 * (0 : ℝ) ^ 3) * (1 - (0 : ℝ)) ^ ((n - 3) / 2)) ∈
            groupPairsValues ((n - 3) / 2) := ⟨0, by simp, 0, by simp, rfl⟩
        have := hw0.2 hmem; simp at this; exact this
      exact (min_le_left _ _).trans hw_nn
  have hf0_m : ∀ a1 a2 b1 b2 c1 c2, (a1 = true → a2 = true) → (b1 = true → b2 = true) →
      (c1 = true → c2 = true) → f0 a1 b1 c1 = true → f0 a2 b2 c2 = true :=
    fun _ _ _ _ _ _ ha hb hc => hg_mono 0 _ _ fun j => by fin_cases j <;> intro hj <;> simp only [zOf] at hj ⊢ <;> first | exact ha hj | exact hb hj | exact hc hj | exact hj
  have hf1_m : ∀ a1 a2 b1 b2 c1 c2, (a1 = true → a2 = true) → (b1 = true → b2 = true) →
      (c1 = true → c2 = true) → f1 a1 b1 c1 = true → f1 a2 b2 c2 = true :=
    fun _ _ _ _ _ _ ha hb hc => hg_mono 1 _ _ fun j => by fin_cases j <;> intro hj <;> simp only [zOf] at hj ⊢ <;> first | exact ha hj | exact hb hj | exact hc hj | exact hj
  have hf2_m : ∀ a1 a2 b1 b2 c1 c2, (a1 = true → a2 = true) → (b1 = true → b2 = true) →
      (c1 = true → c2 = true) → f2 a1 b1 c1 = true → f2 a2 b2 c2 = true :=
    fun _ _ _ _ _ _ ha hb hc => hg_mono 2 _ _ fun j => by fin_cases j <;> intro hj <;> simp only [zOf] at hj ⊢ <;> first | exact ha hj | exact hb hj | exact hc hj | exact hj
  have hf3_m : ∀ a1 a2 b1 b2 c1 c2, (a1 = true → a2 = true) → (b1 = true → b2 = true) →
      (c1 = true → c2 = true) → f3 a1 b1 c1 = true → f3 a2 b2 c2 = true :=
    fun _ _ _ _ _ _ ha hb hc => hg_mono 3 _ _ fun j => by fin_cases j <;> intro hj <;> simp only [zOf] at hj ⊢ <;> first | exact ha hj | exact hb hj | exact hc hj | exact hj
  have hf4_m : ∀ a1 a2 b1 b2, (a1 = true → a2 = true) → (b1 = true → b2 = true) → f4 a1 b1 = true → f4 a2 b2 = true :=
    fun _ _ _ _ ha hb => hg_mono 4 _ _ fun j => by fin_cases j <;> intro hj <;> simp only [zOf] at hj ⊢ <;> first | exact ha hj | exact hb hj | exact hj
  have hm4 : mask2Of f4 ∈ f2List := mask2Of_mem_f2List hf4_m h45 h46
  simp only [f2List, List.mem_cons, List.not_mem_nil, or_false] at hm4
  rcases hm4 with hm4_and | hm4_or
  · refine hcase_and p hp g hg_mono hseen
      (mask3Of f0) (mask3Of_mem_f3List hf0_m h00 h01 h02)
      (fun u => by unfold lift3; rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and,
        coord0 u, coord1 u, coord2 u, mask3Of_testBit, hf0_eq])
      (mask3Of f1) (mask3Of_mem_f3List hf1_m h10 h13 h14)
      (fun u => by unfold lift3; rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and,
        coord0 u, coord3 u, coord4 u, mask3Of_testBit, hf1_eq])
      (mask3Of f2) (mask3Of_mem_f3List hf2_m h21 h23 h25)
      (fun u => by unfold lift3; rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and,
        coord1 u, coord3 u, coord5 u, mask3Of_testBit, hf2_eq])
      (mask3Of f3) (mask3Of_mem_f3List hf3_m h32 h34 h36)
      (fun u => by unfold lift3; rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and,
        coord2 u, coord4 u, coord6 u, mask3Of_testBit, hf3_eq])
      (fun u => by unfold lift2; rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and,
        coord5 u, coord6 u, ← hm4_and, mask2Of_testBit, hf4_eq]) a
  · let pF : Fin 7 → ℝ := fun j => 1 - p j
    have hpF : ∀ j, pF j ∈ Set.Icc (0 : ℝ) 1 := fun j => ⟨sub_nonneg.mpr (hp j).2, sub_le_self _ (hp j).1⟩
    let gF : Fin 5 → (Fin 7 → Bool) → Bool := fun i z => !(g i (fun j => !(z j)))
    have hgF_mono : ∀ i z z', (∀ j, z j = true → z' j = true) → gF i z = true → gF i z' = true := by
      intro i z z' hle h1
      simp only [gF, Bool.not_eq_true'] at h1 ⊢
      cases hc : g i (fun j => !z' j)
      · rfl
      · exfalso
        have hle' : ∀ j, (!z' j) = true → (!z j) = true := fun j hj => by
          cases hz : z j
          · rfl
          · rw [hle j hz] at hj; simp at hj
        have := hg_mono i _ _ hle' hc; rw [h1] at this; exact Bool.false_ne_true this
    have hseenF : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → gF i z = gF i z' := fun i z z' hs => by
      dsimp only [gF]; congr 1; exact hseen i _ _ fun j hj => congrArg (!·) (hs j hj)
    let f0F := fun a1 b1 c1 => !(f0 (!a1) (!b1) (!c1))
    let f1F := fun a1 b1 c1 => !(f1 (!a1) (!b1) (!c1))
    let f2F := fun a1 b1 c1 => !(f2 (!a1) (!b1) (!c1))
    let f3F := fun a1 b1 c1 => !(f3 (!a1) (!b1) (!c1))
    let f4F := fun a1 b1 => !(f4 (!a1) (!b1))
    have hf0F_eq (z : Fin 7 → Bool) : gF 0 z = f0F (z 0) (z 1) (z 2) := by simp [gF, f0F, hf0_eq]
    have hf1F_eq (z : Fin 7 → Bool) : gF 1 z = f1F (z 0) (z 3) (z 4) := by simp [gF, f1F, hf1_eq]
    have hf2F_eq (z : Fin 7 → Bool) : gF 2 z = f2F (z 1) (z 3) (z 5) := by simp [gF, f2F, hf2_eq]
    have hf3F_eq (z : Fin 7 → Bool) : gF 3 z = f3F (z 2) (z 4) (z 6) := by simp [gF, f3F, hf3_eq]
    have hf4F_eq (z : Fin 7 → Bool) : gF 4 z = f4F (z 5) (z 6) := by simp [gF, f4F, hf4_eq]
    have hm4F : mask2Of f4F = 8 := by
      have hbit (x y : Bool) : f4 x y = (x || y) := by
        have := mask2Of_testBit f4 x y; rw [hm4_or] at this; cases x <;> cases y <;> exact this.symm.trans (by decide)
      unfold mask2Of f4F; simp [hbit]
    have hflip_eval (bl : Bool) :
        eval7 pF (fun z => if bl then gF 0 z && gF 1 z && gF 2 z && gF 3 z && gF 4 z
                           else (!gF 0 z) && (!gF 1 z) && (!gF 2 z) && (!gF 3 z) && (!gF 4 z)) =
        eval7 p (fun z => if bl then (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)
                          else g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) := by
      let flE : (Fin 7 → Bool) ≃ (Fin 7 → Bool) :=
        { toFun := fun z j => !(z j), invFun := fun z j => !(z j),
          left_inv := fun z => funext fun j => Bool.not_not _, right_inv := fun z => funext fun j => Bool.not_not _ }
      unfold eval7; rw [← Equiv.sum_comp flE]
      apply Finset.sum_congr rfl; intro z _
      have hmu : mu7 pF (flE z) = mu7 p z := by
        unfold mu7; apply Finset.prod_congr rfl; intro j _
        simp only [pF, flE, Equiv.coe_fn_mk]; cases z j <;> simp
      rw [hmu]; congr 1
      simp only [gF, flE, Equiv.coe_fn_mk, Bool.not_not]
    let aF : I := ⟨1 - (a : ℝ), sub_nonneg.mpr a.property.2, sub_le_self _ a.property.1⟩
    have hsub := hcase_and pF hpF gF hgF_mono hseenF
      (mask3Of f0F) (mask3Of_mem_f3List
        (fun a1 a2 b1 b2 c1 c2 ha hb hc h => by
          have := hgF_mono 0 (zOf a1 b1 c1 false false false false) (zOf a2 b2 c2 false false false false)
            (fun j => by fin_cases j <;> intro hj <;> simp only [zOf] at hj ⊢ <;> first | exact ha hj | exact hb hj | exact hc hj | exact hj) (by simpa [hf0F_eq] using h)
          simpa [hf0F_eq] using this)
        (by obtain ⟨y, z', h⟩ := h00; exact ⟨!y, !z', by simp [f0F, h.symm]⟩)
        (by obtain ⟨x, z', h⟩ := h01; exact ⟨!x, !z', by simp [f0F, h.symm]⟩)
        (by obtain ⟨x, y, h⟩ := h02; exact ⟨!x, !y, by simp [f0F, h.symm]⟩))
      (fun u => by unfold lift3; rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and,
        coord0 u, coord1 u, coord2 u, mask3Of_testBit, hf0F_eq])
      (mask3Of f1F) (mask3Of_mem_f3List
        (fun a1 a2 b1 b2 c1 c2 ha hb hc h => by
          have := hgF_mono 1 (zOf a1 false false b1 c1 false false) (zOf a2 false false b2 c2 false false)
            (fun j => by fin_cases j <;> intro hj <;> simp only [zOf] at hj ⊢ <;> first | exact ha hj | exact hb hj | exact hc hj | exact hj) (by simpa [hf1F_eq] using h)
          simpa [hf1F_eq] using this)
        (by obtain ⟨y, z', h⟩ := h10; exact ⟨!y, !z', by simp [f1F, h.symm]⟩)
        (by obtain ⟨x, z', h⟩ := h13; exact ⟨!x, !z', by simp [f1F, h.symm]⟩)
        (by obtain ⟨x, y, h⟩ := h14; exact ⟨!x, !y, by simp [f1F, h.symm]⟩))
      (fun u => by unfold lift3; rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and,
        coord0 u, coord3 u, coord4 u, mask3Of_testBit, hf1F_eq])
      (mask3Of f2F) (mask3Of_mem_f3List
        (fun a1 a2 b1 b2 c1 c2 ha hb hc h => by
          have := hgF_mono 2 (zOf false a1 false b1 false c1 false) (zOf false a2 false b2 false c2 false)
            (fun j => by fin_cases j <;> intro hj <;> simp only [zOf] at hj ⊢ <;> first | exact ha hj | exact hb hj | exact hc hj | exact hj) (by simpa [hf2F_eq] using h)
          simpa [hf2F_eq] using this)
        (by obtain ⟨y, z', h⟩ := h21; exact ⟨!y, !z', by simp [f2F, h.symm]⟩)
        (by obtain ⟨x, z', h⟩ := h23; exact ⟨!x, !z', by simp [f2F, h.symm]⟩)
        (by obtain ⟨x, y, h⟩ := h25; exact ⟨!x, !y, by simp [f2F, h.symm]⟩))
      (fun u => by unfold lift3; rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and,
        coord1 u, coord3 u, coord5 u, mask3Of_testBit, hf2F_eq])
      (mask3Of f3F) (mask3Of_mem_f3List
        (fun a1 a2 b1 b2 c1 c2 ha hb hc h => by
          have := hgF_mono 3 (zOf false false a1 false b1 false c1) (zOf false false a2 false b2 false c2)
            (fun j => by fin_cases j <;> intro hj <;> simp only [zOf] at hj ⊢ <;> first | exact ha hj | exact hb hj | exact hc hj | exact hj) (by simpa [hf3F_eq] using h)
          simpa [hf3F_eq] using this)
        (by obtain ⟨y, z', h⟩ := h32; exact ⟨!y, !z', by simp [f3F, h.symm]⟩)
        (by obtain ⟨x, z', h⟩ := h34; exact ⟨!x, !z', by simp [f3F, h.symm]⟩)
        (by obtain ⟨x, y, h⟩ := h36; exact ⟨!x, !y, by simp [f3F, h.symm]⟩))
      (fun u => by unfold lift3; rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and,
        coord2 u, coord4 u, coord6 u, mask3Of_testBit, hf3F_eq])
      (fun u => by unfold lift2; rw [testBit_foldl_or, decide_eq_true (testBit_bits7_lt u), Bool.true_and,
        coord5 u, coord6 u, ← hm4F, mask2Of_testBit, hf4F_eq]) aF
    have hH_fl : eval7 pF (fun z => gF 0 z && gF 1 z && gF 2 z && gF 3 z && gF 4 z) =
        eval7 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)) := by simpa using hflip_eval true
    have hT_fl : eval7 pF (fun z => (!gF 0 z) && (!gF 1 z) && (!gF 2 z) && (!gF 3 z) && (!gF 4 z)) =
        eval7 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z) := by simpa using hflip_eval false
    rw [hH_fl, hT_fl] at hsub
    have hsw : min ((aF : ℝ) ^ k * eval7 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z)))
        ((1 - (aF : ℝ)) ^ k * eval7 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z)) =
        min ((a : ℝ) ^ k * eval7 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z))
        ((1 - (a : ℝ)) ^ k * eval7 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z))) := by
      dsimp only [aF]; rw [show (1 : ℝ) - (1 - (a : ℝ)) = (a : ℝ) by ring, min_comm]
    rwa [hsw] at hsub

lemma g70_floorPay_le {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n) (h5k : n = 5 + 2 * k)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)} {v : Fin 5 → Fin n}
    (hg70 : IsG70 p S v) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    floorPay p t S k a ≤ w := by
  have hmk : (n - 3) / 2 = k + 1 := by omega
  obtain ⟨hv_inj, hSeq, hadj⟩ := hg70
  let pair (x y : Fin 5) (h : x ≠ y) : Die 5 := ⟨{x, y}, Finset.card_pair h⟩
  let e : Fin 7 → Die 5 := ![pair 0 1 (by decide), pair 0 2 (by decide), pair 0 3 (by decide),
    pair 0 4 (by decide), pair 1 2 (by decide), pair 1 3 (by decide), pair 2 4 (by decide)]
  have he_inj : Function.Injective e := by
    intro i j h
    have h' := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp only [e, pair, Matrix.cons_val_one, Matrix.cons_val] at h'; exact absurd h' (by decide))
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
    have hadj' := (hadj i j).mp ⟨d, hdl, by rw [hdeq]; simp, by rw [hdeq]; simp, hxy⟩
    have hmk_e (k' : Fin 7) (h : (e k').val = {i, j} ∨ (e k').val = {j, i}) :
        ∃ dm ∈ E, dm.val.image v = d.val :=
      ⟨e k', Finset.mem_image_of_mem e (Finset.mem_univ k'), by
        rcases h with h | h <;> rw [h, hdeq, Finset.image_insert, Finset.image_singleton]
        rw [Finset.pair_comm]⟩
    fin_cases i <;> fin_cases j <;> simp [adjG70] at hadj'
    · exact hmk_e 0 (.inl (by simp [e, pair]))
    · exact hmk_e 1 (.inl (by simp [e, pair]))
    · exact hmk_e 2 (.inl (by simp [e, pair]))
    · exact hmk_e 3 (.inl (by simp [e, pair]))
    · exact hmk_e 0 (.inr (by simp [e, pair]))
    · exact hmk_e 4 (.inl (by simp [e, pair]))
    · exact hmk_e 5 (.inl (by simp [e, pair]))
    · exact hmk_e 1 (.inr (by simp [e, pair]))
    · exact hmk_e 4 (.inr (by simp [e, pair]))
    · exact hmk_e 6 (.inl (by simp [e, pair]))
    · exact hmk_e 2 (.inr (by simp [e, pair]))
    · exact hmk_e 5 (.inr (by simp [e, pair]))
    · exact hmk_e 3 (.inr (by simp [e, pair]))
    · exact hmk_e 6 (.inr (by simp [e, pair]))
  obtain ⟨q5, t5, ht5, hlive5, hH_le, hT_le⟩ := reduce_to_binK p t v hv_inj hSeq E hcovE hcov_in
  obtain ⟨g, hg_mono, hg_seen, hH_eq, hT_eq⟩ := bin5_to_eval7 q5 t5 ht5 e he_inj hlive5
  have h1 : floorPay p t S k a ≤
      min ((a : ℝ) ^ k * headPoly q5 t5) ((1 - (a : ℝ)) ^ k * tailPoly q5 t5) :=
    min_le_min (mul_le_mul_of_nonneg_left hH_le (pow_nonneg a.property.1 k))
      (mul_le_mul_of_nonneg_left hT_le (pow_nonneg (sub_nonneg.mpr a.property.2) k))
  rw [hH_eq, hT_eq] at h1
  exact h1.trans (g70_core_le ho hn h5k hmk (fun j => (q5 (e j) : ℝ)) (fun j => (q5 (e j)).property)
    e he_inj (by simp [e, pair]) (by simp [e, pair]) (by simp [e, pair]) (by simp [e, pair]) (by simp [e, pair]) (by simp [e, pair]) (by simp [e, pair]) g hg_mono hg_seen a hw)

lemma g71_floorPay_le {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n) (h5k : n = 5 + 2 * k)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)} {v : Fin 5 → Fin n}
    (hg71 : IsG71 p S v) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    floorPay p t S k a ≤ w := by
  have hmk : (n - 3) / 2 = k + 1 := by omega
  obtain ⟨hv_inj, hSeq, hadj⟩ := hg71
  let pair (x y : Fin 5) (h : x ≠ y) : Die 5 := ⟨{x, y}, Finset.card_pair h⟩
  let e : Fin 7 → Die 5 := ![pair 0 1 (by decide), pair 0 2 (by decide), pair 0 3 (by decide),
    pair 1 2 (by decide), pair 1 3 (by decide), pair 2 4 (by decide), pair 3 4 (by decide)]
  have he_inj : Function.Injective e := by
    intro i j h
    have h' := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp only [e, pair, Matrix.cons_val_one, Matrix.cons_val] at h'; exact absurd h' (by decide))
  let E : Finset (Die 5) := Finset.univ.image e
  have hcovE : BinaryReduction.Sparse.Covers E := fun i => by
    fin_cases i
    · exact ⟨e 0, Finset.mem_image_of_mem e (Finset.mem_univ 0), by simp [e, pair]⟩
    · exact ⟨e 0, Finset.mem_image_of_mem e (Finset.mem_univ 0), by simp [e, pair]⟩
    · exact ⟨e 1, Finset.mem_image_of_mem e (Finset.mem_univ 1), by simp [e, pair]⟩
    · exact ⟨e 2, Finset.mem_image_of_mem e (Finset.mem_univ 2), by simp [e, pair]⟩
    · exact ⟨e 5, Finset.mem_image_of_mem e (Finset.mem_univ 5), by simp [e, pair]⟩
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
    have hadj' := (hadj i j).mp ⟨d, hdl, by rw [hdeq]; simp, by rw [hdeq]; simp, hxy⟩
    have hmk_e (k' : Fin 7) (h : (e k').val = {i, j} ∨ (e k').val = {j, i}) :
        ∃ dm ∈ E, dm.val.image v = d.val :=
      ⟨e k', Finset.mem_image_of_mem e (Finset.mem_univ k'), by
        rcases h with h | h <;> rw [h, hdeq, Finset.image_insert, Finset.image_singleton]
        rw [Finset.pair_comm]⟩
    fin_cases i <;> fin_cases j <;> simp [adjG71] at hadj'
    · exact hmk_e 0 (.inl (by simp [e, pair]))
    · exact hmk_e 1 (.inl (by simp [e, pair]))
    · exact hmk_e 2 (.inl (by simp [e, pair]))
    · exact hmk_e 0 (.inr (by simp [e, pair]))
    · exact hmk_e 3 (.inl (by simp [e, pair]))
    · exact hmk_e 4 (.inl (by simp [e, pair]))
    · exact hmk_e 1 (.inr (by simp [e, pair]))
    · exact hmk_e 3 (.inr (by simp [e, pair]))
    · exact hmk_e 5 (.inl (by simp [e, pair]))
    · exact hmk_e 2 (.inr (by simp [e, pair]))
    · exact hmk_e 4 (.inr (by simp [e, pair]))
    · exact hmk_e 6 (.inl (by simp [e, pair]))
    · exact hmk_e 5 (.inr (by simp [e, pair]))
    · exact hmk_e 6 (.inr (by simp [e, pair]))
  obtain ⟨q5, t5, ht5, hlive5, hH_le, hT_le⟩ := reduce_to_binK p t v hv_inj hSeq E hcovE hcov_in
  obtain ⟨g, hg_mono, hg_seen, hH_eq, hT_eq⟩ := bin5_to_eval7 q5 t5 ht5 e he_inj hlive5
  have h1 : floorPay p t S k a ≤
      min ((a : ℝ) ^ k * headPoly q5 t5) ((1 - (a : ℝ)) ^ k * tailPoly q5 t5) :=
    min_le_min (mul_le_mul_of_nonneg_left hH_le (pow_nonneg a.property.1 k))
      (mul_le_mul_of_nonneg_left hT_le (pow_nonneg (sub_nonneg.mpr a.property.2) k))
  rw [hH_eq, hT_eq] at h1
  exact h1.trans (g71_core_le ho hn h5k hmk (fun j => (q5 (e j) : ℝ)) (fun j => (q5 (e j)).property)
    e he_inj (by simp [e, pair]) (by simp [e, pair]) (by simp [e, pair]) (by simp [e, pair]) (by simp [e, pair]) (by simp [e, pair]) (by simp [e, pair]) g hg_mono hg_seen a hw)

/-! ## 8. Main All-Odd 5-Player & 7-Player Theorems -/

/-- **Main Round-3 5-Player Theorem (ALL odd `n = 5 + 2k ≥ 5`)**:
every 5-player witness strictly beating `max groupPairsValues ((n - 3) / 2)` is Hall-free,
has minimum live degree ≥ 2, and has **at least 8 live internal edges**!
Only 4 graphs on 5 vertices remain in `R3.H1`: the two 8-edge graphs (`K₅ - P₃`, `K₅ - 2K₂`),
the 9-edge graph (`K₅ - e`), and `K₅` (10 edges). -/
theorem five_liveIn_ge_eight {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (hS : S.card = 5) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w)
    (hgt : w < floorPay p t S k a) :
    HallFree p S ∧ (∀ i ∈ S, 2 ≤ (adjSet p S i).card) ∧ 8 ≤ (liveIn p S).card := by
  obtain ⟨hh, hdeg, h7⟩ := five_liveIn_ge_seven ho hn p t hs hS a hw hgt
  refine ⟨hh, hdeg, ?_⟩
  by_contra hlt; push Not at hlt
  have heq7 : (liveIn p S).card = 7 := by omega
  have h5k : n = 5 + 2 * k := by omega
  rcases five_eq_seven_classify p hS hh hdeg heq7 with ⟨v, hg0⟩ | ⟨v, hg1⟩
  · exact (g70_floorPay_le ho hn h5k p t hg0 a hw).not_gt hgt
  · exact (g71_floorPay_le ho hn h5k p t hg1 a hw).not_gt hgt

/-- **Tightened 7-Player `5 + 2` Window**:
any `5 + 2` strategy reaching `value 7` (assuming `value 7 > w_2`) forces
`8 ≤ (shared d u).card ≤ 10`, `8 ≤ (live p).card ≤ 11`, `(live p).card ≤ (shared d u).card + 1`,
`HallFree u d.valᶜ`, and `min deg ≥ 2` inside `d.valᶜ`! -/
theorem seven_five_pair_window_eight {p u : Seven.Bias} {t g : Seven.Tab} {w : ℝ} {d : Seven.Axis}
    (ht : Seven.Least p t (value 7) w)
    (hnot : ¬ IsGreatest (groupPairsValues 2) (value 7))
    (a : I) (hge : value 7 ≤ floorPay u g d.valᶜ 1 a) :
    8 ≤ (live p).card ∧ (live p).card ≤ 11 ∧
    8 ≤ (Seven.StrictPair.shared d u).card ∧ (Seven.StrictPair.shared d u).card ≤ 10 ∧
    (live p).card ≤ (Seven.StrictPair.shared d u).card + 1 ∧
    HallFree u d.valᶜ ∧
    (∀ i ∈ d.valᶜ, 2 ≤ (adjSet u d.valᶜ i).card) := by
  obtain ⟨hp8, hp11, _, hsh10, hsz, hh, hdeg⟩ := seven_five_pair_window_seven ht hnot a hge
  obtain ⟨wc, hwc, _, _⟩ := Seven.threshold_interval
  have hwc_lt : wc < floorPay u g d.valᶜ 1 a :=
    ((Seven.seven_lower hwc.1).lt_of_ne fun heq => hnot (heq ▸ hwc)).trans_le hge
  obtain ⟨_, _, hlive8⟩ := five_liveIn_ge_eight (n := 7) (k := 1) (by decide) (by decide)
    u g (by rw [Seven.StrictPair.five d]) (Seven.StrictPair.five d) a hwc hwc_lt
  have hsh_eq : liveIn u d.valᶜ = Seven.StrictPair.shared d u := by
    ext e; simp [liveIn, Seven.StrictPair.shared, Seven.internal, and_comm]
  rw [hsh_eq] at hlive8
  exact ⟨hp8, hp11, hlive8, hsh10, hsz, hh, hdeg⟩

end

end OMA.S_matching_pennies_pairwise_shared_dice.SevenEdge5
