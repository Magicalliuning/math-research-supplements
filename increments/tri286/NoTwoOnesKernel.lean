import OMAReductions.R_oeis_a286297_R1_H2_R1

/-!
# Unconditional 108-offset lost-slot bound for `v = 1` in OEIS A286297

Uses a strict 72-step BFS frontier (`max_width = 19`, `556` total nodes,
empty at `t = 72`) verified in Lean 4 kernel `decide` with ZERO `set_option`
and ZERO `sorry`, together with the full soundness bridge to `nonpos_M_bound`.
-/

namespace OMA.NoTwoOnes
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

section Sec_Kernel108

/-- Simple decidable membership in `List ℕ` using kernel `Nat.beq`. -/
def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | a :: l => if x == a then true else memNat x l

lemma memNat_eq_true (x : ℕ) : ∀ l : List ℕ, memNat x l = true ↔ x ∈ l
  | [] => by simp [memNat]
  | a :: l => by
    dsimp [memNat]
    by_cases h : x = a
    · subst h; simp
    · have hbeq : (x == a) = false := beq_false_of_ne h
      rw [hbeq]; simp [h, memNat_eq_true x l]

lemma memNat_eq_false (x : ℕ) (l : List ℕ) : memNat x l = false ↔ x ∉ l := by
  rw [← Bool.not_eq_true, memNat_eq_true]

/-- Next `d ≥ d₀` free for `1` given occupied columns `c1`, rows `r1`, right diagonals `e1`
at offset `t`. -/
def nextFreeAux (c1 r1 e1 : List ℕ) (t : ℕ) : ℕ → ℕ → ℕ
  | 0, d => d
  | fuel + 1, d =>
    if memNat d c1 || memNat (t + d) r1 || memNat (t + 2 * d) e1 then
      nextFreeAux c1 r1 e1 t fuel (d + 1)
    else d

/-- Sound lower bound on future lost slots on `[t, 108]`: counts `u ∈ r1` with
`t ≤ u ≤ 108` and `u ∈ e1`. -/
def countColl (e1 : List ℕ) (t : ℕ) : List ℕ → ℕ
  | [] => 0
  | u :: us =>
    (if t ≤ u && u ≤ 108 && memNat u e1 then 1 else 0) + countColl e1 t us

/-- State of the 108-offset lost-slot automaton at offset `t`. -/
structure State108 where
  c1 : List ℕ
  r1 : List ℕ
  e1 : List ℕ
  r0 : List ℕ
  e0 : List ℕ
  zt : ℕ
  zd : ℕ
  t : ℕ
  bud : ℕ

/-- One transition step from `st` at offset `st.t`. -/
def stepOne (st : State108) : List State108 :=
  if countColl st.e1 st.t st.r1 > st.bud then []
  else
    let a := (if memNat st.t st.r1 then 1 else 0) + (if memNat st.t st.e1 then 1 else 0)
    let skipList : List State108 :=
      if a ≤ st.bud then
        [{ st with t := st.t + 1, bud := st.bud - a }]
      else []
    let fireList : List State108 :=
      if 1 ≤ a && a - 1 ≤ st.bud then
        let bud' := st.bud - (a - 1)
        let d1 := nextFreeAux st.c1 st.r1 st.e1 st.t 330 1
        let s1 : State108 :=
          { st with
            c1 := d1 :: st.c1
            r1 := (st.t + d1) :: st.r1
            e1 := (st.t + 2 * d1) :: st.e1
            t := st.t + 1
            bud := bud' }
        if st.zd < d1 && d1 - st.zd ≤ st.t - st.zt &&
            !memNat (st.t + d1) st.r0 && !memNat (st.t + 2 * d1) st.e0 then
          let d2 := nextFreeAux st.c1 st.r1 st.e1 st.t 330 (d1 + 1)
          let s2 : State108 :=
            { c1 := d2 :: st.c1
              r1 := (st.t + d2) :: st.r1
              e1 := (st.t + 2 * d2) :: st.e1
              r0 := (st.t + d1) :: st.r0
              e0 := (st.t + 2 * d1) :: st.e0
              zt := st.t
              zd := d1
              t := st.t + 1
              bud := bud' }
          [s1, s2]
        else [s1]
      else []
    skipList ++ fireList

/-- Strict list-level transition to avoid building deep WHNF thunks. -/
def stepList : List State108 → List State108
  | [] => []
  | s :: ss => stepOne s ++ stepList ss

/-- Advance the frontier `n` steps, forcing empty-list termination at every step. -/
def stepN : ℕ → List State108 → List State108
  | 0, sts => sts
  | _ + 1, [] => []
  | n + 1, s :: ss => stepN n (stepOne s ++ stepList ss)

def initState108 : State108 :=
  { c1 := [1], r1 := [1], e1 := [2], r0 := [0], e0 := [0], zt := 0, zd := 0, t := 1, bud := 1 }

/-- Kernel-verified 108-offset lost-slot certificate: by step `t = 73` (`72` transitions
from `t = 1`), ZERO surviving trajectories remain (556 nodes total, max width 19). -/
theorem stepN_72_empty : stepN 72 [initState108] = [] :=
  List.isEmpty_iff.mp (by decide : (stepN 72 [initState108]).isEmpty = true)

lemma mem_stepList {s : State108} {sts : List State108} (hs : s ∈ sts)
    {s' : State108} (hs' : s' ∈ stepOne s) : s' ∈ stepList sts := by
  induction sts with
  | nil => simp at hs
  | cons a l ih =>
    dsimp [stepList]
    rw [List.mem_append]
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact Or.inl hs'
    · exact Or.inr (ih hmem)

lemma stepN_step (n : ℕ) (sts : List State108) :
    stepN (n + 1) sts = stepN n (stepList sts) := by
  cases sts with
  | nil =>
    cases n <;> rfl
  | cons s ss =>
    rfl

lemma nextFreeAux_spec (c1 r1 e1 : List ℕ) (t : ℕ) :
    ∀ fuel d₀ d, d₀ ≤ d → d < d₀ + fuel →
      d ∉ c1 → t + d ∉ r1 → t + 2 * d ∉ e1 →
      let d1 := nextFreeAux c1 r1 e1 t fuel d₀
      d₀ ≤ d1 ∧ d1 ≤ d ∧
      d1 ∉ c1 ∧ t + d1 ∉ r1 ∧ t + 2 * d1 ∉ e1 ∧
      ∀ k, d₀ ≤ k → k < d1 → k ∈ c1 ∨ t + k ∈ r1 ∨ t + 2 * k ∈ e1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro d₀ d h1 h2; omega
  | succ fuel ih =>
    intro d₀ d h1 h2 hc hr he
    dsimp [nextFreeAux]
    by_cases hblk : (memNat d₀ c1 || memNat (t + d₀) r1 || memNat (t + 2 * d₀) e1) = true
    · rw [if_pos hblk]
      have hor : d₀ ∈ c1 ∨ t + d₀ ∈ r1 ∨ t + 2 * d₀ ∈ e1 := by
        simp only [Bool.or_eq_true, memNat_eq_true] at hblk
        tauto
      have hne : d₀ ≠ d := by
        rintro rfl
        rcases hor with h | h | h
        · exact hc h
        · exact hr h
        · exact he h
      have hrec := ih (d₀ + 1) d (by omega) (by omega) hc hr he
      refine ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, fun k hk1 hk2 => ?_⟩
      rcases eq_or_lt_of_le hk1 with rfl | hlt
      · exact hor
      · exact hrec.2.2.2.2.2 k (by omega) hk2
    · rw [if_neg hblk]
      have hbf : (memNat d₀ c1 || memNat (t + d₀) r1 || memNat (t + 2 * d₀) e1) = false :=
        Bool.eq_false_iff.mpr hblk
      simp only [Bool.or_eq_false_iff, memNat_eq_false] at hbf
      refine ⟨le_rfl, h1, hbf.1.1, hbf.1.2, hbf.2, fun k hk1 hk2 => by omega⟩

lemma exists_free_in_330 (c1 r1 e1 : List ℕ) (t d₀ : ℕ)
    (hc : c1.length ≤ 109) (hr : r1.length ≤ 109) (he : e1.length ≤ 109) :
    ∃ d, d₀ ≤ d ∧ d < d₀ + 330 ∧ d ∉ c1 ∧ t + d ∉ r1 ∧ t + 2 * d ∉ e1 := by
  by_contra! hall
  let S := Ico d₀ (d₀ + 330)
  let B1 := S.filter (fun d => d ∈ c1)
  let B2 := S.filter (fun d => t + d ∈ r1)
  let B3 := S.filter (fun d => t + 2 * d ∈ e1)
  have hsub : S ⊆ B1 ∪ B2 ∪ B3 := by
    intro d hd
    have h1 := (mem_Ico.mp hd).1
    have h2 := (mem_Ico.mp hd).2
    by_cases h1' : d ∈ c1
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hd, h1'⟩))
    · by_cases h2' : t + d ∈ r1
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hd, h2'⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hd, hall d h1 h2 h1' h2'⟩)
  have hB1 : B1.card ≤ c1.length := by
    calc B1.card ≤ c1.toFinset.card := card_le_card (fun d hd => List.mem_toFinset.mpr (mem_filter.mp hd).2)
      _ ≤ c1.length := List.toFinset_card_le c1
  have hB2 : B2.card ≤ r1.length := by
    have hinj : Set.InjOn (fun d => t + d) (B2 : Set ℕ) := by
      intro x _ y _ hxy; dsimp at hxy; omega
    calc B2.card = (B2.image (fun d => t + d)).card := (card_image_of_injOn hinj).symm
      _ ≤ r1.toFinset.card := card_le_card (fun y hy => by
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hy
          exact List.mem_toFinset.mpr (mem_filter.mp hd).2)
      _ ≤ r1.length := List.toFinset_card_le r1
  have hB3 : B3.card ≤ e1.length := by
    have hinj : Set.InjOn (fun d => t + 2 * d) (B3 : Set ℕ) := by
      intro x _ y _ hxy; dsimp at hxy; omega
    calc B3.card = (B3.image (fun d => t + 2 * d)).card := (card_image_of_injOn hinj).symm
      _ ≤ e1.toFinset.card := card_le_card (fun y hy => by
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hy
          exact List.mem_toFinset.mpr (mem_filter.mp hd).2)
      _ ≤ e1.length := List.toFinset_card_le e1
  have hcard : 330 ≤ B1.card + B2.card + B3.card := by
    calc 330 = S.card := by dsimp [S]; rw [Nat.card_Ico]; omega
      _ ≤ (B1 ∪ B2 ∪ B3).card := card_le_card hsub
      _ ≤ (B1 ∪ B2).card + B3.card := card_union_le _ _
      _ ≤ B1.card + B2.card + B3.card := Nat.add_le_add_right (card_union_le _ _) _
  omega

lemma countColl_le_sum (e1 : List ℕ) (t : ℕ) (f : ℕ → ℕ) :
    ∀ r1 : List ℕ, r1.Nodup →
      (∀ u ∈ r1, t ≤ u → u ≤ 108 → u ∈ e1 → 1 ≤ f u) →
      countColl e1 t r1 ≤ ∑ u ∈ (Icc t 108).filter (fun u => u ∈ r1), f u := by
  intro r1
  induction r1 with
  | nil =>
    intro _ _; simp [countColl]
  | cons a l ih =>
    intro hnd hf
    rw [List.nodup_cons] at hnd
    obtain ⟨ha, hnd'⟩ := hnd
    have hrec := ih hnd' (fun u hu => hf u (List.mem_cons_of_mem a hu))
    dsimp [countColl]
    by_cases hcond : (decide (t ≤ a) && decide (a ≤ 108) && memNat a e1) = true
    · rw [if_pos hcond]
      simp only [Bool.and_eq_true, decide_eq_true_eq, memNat_eq_true] at hcond
      obtain ⟨⟨hta, ha108⟩, hae⟩ := hcond
      have hset : (Icc t 108).filter (fun u => u ∈ a :: l) =
          insert a ((Icc t 108).filter (fun u => u ∈ l)) := by
        ext u
        simp only [mem_filter, mem_Icc, List.mem_cons, mem_insert]
        constructor
        · rintro ⟨hu, rfl | hul⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hu, hul⟩
        · rintro (rfl | ⟨hu, hul⟩)
          · exact ⟨⟨hta, ha108⟩, Or.inl rfl⟩
          · exact ⟨hu, Or.inr hul⟩
      have hnotmem : a ∉ (Icc t 108).filter (fun u => u ∈ l) := by
        simp [ha]
      rw [hset, sum_insert hnotmem]
      have hfa := hf a List.mem_cons_self hta ha108 hae
      omega
    · rw [if_neg hcond, zero_add]
      calc countColl e1 t l ≤ ∑ u ∈ (Icc t 108).filter (fun u => u ∈ l), f u := hrec
        _ ≤ ∑ u ∈ (Icc t 108).filter (fun u => u ∈ a :: l), f u := by
            apply sum_le_sum_of_subset
            intro u hu
            simp only [mem_filter, List.mem_cons] at hu ⊢
            exact ⟨hu.1, Or.inr hu.2⟩

/-- Soundness of `stepN_72_empty`: any actual greedy `1`-trajectory past column `-m`
with first overtake `x₀` and column-`-m` hit at `i_b > x₀ + 108` must lose at least
2 slots on `[x₀ + 1, x₀ + 108]`. -/
theorem lost_slot_ge_two_108 (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2 * r s ∧ a (r s * r s + s) = 1)
    (m i_b x₀ : ℕ)
    (hib : r i_b = i_b + m)
    (hbefore : ∀ x, x < x₀ → r x ≤ x + m)
    (hover : x₀ + m < r x₀)
    (hfar : x₀ + 108 < i_b) :
    let L (x : ℕ) := if x + m < r x then (1 : ℕ) else 0
    let A (x : ℕ) := if ∃ i, i + m < r i ∧ r i = x + m then (1 : ℕ) else 0
    let B (x : ℕ) := if ∃ i, i + m < r i ∧ 2 * r i = x + 2 * m + i then (1 : ℕ) else 0
    2 ≤ ∑ t ∈ Icc 1 108, (A (x₀ + t) + B (x₀ + t) - L (x₀ + t)) := by
  intro L A B
  choose r0_seq hr0_seq using fun s => actual_left_rays s 0
  obtain ⟨u₀, hu₀_mono, hu₀_col⟩ := nonpositive_Q r0_seq hr0_seq
  have hzero_iff (s d : ℕ) : a ((s + d) * (s + d) + s) = 0 ↔ s = u₀ d := by
    constructor
    · intro hz
      have hreq := actual_left_injective (hr0_seq s).1 (by omega : s ≤ 2 * (s + d))
        ((hr0_seq s).2.trans hz.symm)
      exact projection_inj_Y r0_seq hr0_seq s (u₀ d) (Or.inl (by have := hu₀_col d; omega))
    · rintro rfl
      have h1 := hu₀_col d
      have h2 := (hr0_seq (u₀ d)).2
      rwa [← h1]
  have hzero_ge1 (s d : ℕ) (hne : s ≠ u₀ d) : 1 ≤ a ((s + d) * (s + d) + s) := by
    by_contra! h
    have hz : a ((s + d) * (s + d) + s) = 0 := by omega
    exact hne ((hzero_iff s d).mp hz)
  have hblock (x d : ℕ) (hx_lt : x < i_b) (hge1 : 1 ≤ a ((x + m + d) * (x + m + d) + x))
      (hlt : x + m + d < r x) :
      (∃ i, i < x ∧ i + m < r i ∧ r i = i + m + d) ∨
      (∃ i, i < x ∧ i + m < r i ∧ r i = x + m + d) ∨
      (∃ i, i < x ∧ i + m < r i ∧ 2 * r i = x + 2 * m + 2 * d + i) := by
    obtain ⟨i, hi, hrel⟩ := earlier_Y r hr (x + m + d) x (by omega) hlt hge1
    rcases hrel with hrow | hcol | hdiag
    · have hix : i < x := by rcases hi with h | ⟨_, h⟩ <;> omega
      exact Or.inr (Or.inl ⟨i, hix, by omega, hrow⟩)
    · by_cases hd0 : d = 0
      · have heq_ib : i = i_b :=
          projection_inj_Y r hr i i_b (Or.inl (by omega))
        subst heq_ib
        rcases hi with h | ⟨h, _⟩ <;> omega
      · have hix : i < x := by rcases hi with h | ⟨_, h⟩ <;> omega
        exact Or.inl ⟨i, hix, by omega, by omega⟩
    · have hri_lt : r i < x + m + d := by
        rcases hi with h | ⟨h, _⟩
        · exact h
        · omega
      have hix : i < x := by omega
      have hleft : i + m < r i := by omega
      exact Or.inr (Or.inr ⟨i, hix, hleft, by omega⟩)
  have hx0_lt_ib : x₀ < i_b := by omega
  have hx0_eq_u0 : x₀ = u₀ m := by
    by_contra hne
    have hge1 := hzero_ge1 x₀ m hne
    rcases hblock x₀ 0 hx0_lt_ib (by simpa using hge1) (by omega) with
      ⟨i, hix, hleft, _⟩ | ⟨i, hix, hleft, _⟩ | ⟨i, hix, hleft, _⟩ <;>
      have := hbefore i hix <;> omega
  have hrx0 : r x₀ = x₀ + m + 1 := by
    have hne1 : x₀ ≠ u₀ (m + 1) := by
      have := hu₀_mono (show m < m + 1 by omega)
      omega
    have hge1 : 1 ≤ a ((x₀ + (m + 1)) * (x₀ + (m + 1)) + x₀) := hzero_ge1 x₀ (m + 1) hne1
    have hle : r x₀ ≤ x₀ + m + 1 :=
      candidate_Y r hr x₀ m 1 hge1 (fun i hi => by have := hbefore i hi; omega)
    omega
  have hL_le_AB (x : ℕ) (hx1 : x₀ < x) (hx2 : x < i_b) : L x ≤ A x + B x := by
    by_cases hL : x + m < r x
    · have hge1 : 1 ≤ a ((x + m) * (x + m) + x) := hzero_ge1 x m (by omega)
      rcases hblock x 0 hx2 (by simpa using hge1) (by omega) with
        ⟨i, _, hleft, hcol⟩ | ⟨i, _, hleft, hrow⟩ | ⟨i, _, hleft, hdiag⟩
      · omega
      · have hA1 : A x = 1 := by dsimp [A]; rw [if_pos ⟨i, hleft, hrow⟩]
        have hL1 : L x = 1 := by dsimp [L]; rw [if_pos hL]
        omega
      · have hB1 : B x = 1 := by dsimp [B]; rw [if_pos ⟨i, hleft, by omega⟩]
        have hL1 : L x = 1 := by dsimp [L]; rw [if_pos hL]
        omega
    · have hL0 : L x = 0 := by dsimp [L]; rw [if_neg hL]
      omega
  -- Define validity predicate for `State108` at offset `t`
  let Valid (t : ℕ) (st : State108) : Prop :=
    st.t = t ∧ 1 ≤ t ∧ t ≤ 109 ∧
    st.c1.length ≤ t ∧ st.r1.length ≤ t ∧ st.e1.length ≤ t ∧ st.r1.Nodup ∧
    (∀ d, d ∈ st.c1 ↔ ∃ s < t, x₀ + s + m < r (x₀ + s) ∧ r (x₀ + s) = x₀ + s + m + d) ∧
    (∀ u, u ∈ st.r1 ↔ ∃ s < t, x₀ + s + m < r (x₀ + s) ∧ r (x₀ + s) = x₀ + m + u) ∧
    (∀ u, u ∈ st.e1 ↔ ∃ s < t, x₀ + s + m < r (x₀ + s) ∧ 2 * r (x₀ + s) = (x₀ + u) + 2 * m + (x₀ + s)) ∧
    (st.zt < t ∧ x₀ + st.zt = u₀ (m + st.zd)) ∧
    (∀ u ∈ st.r0, ∃ s < t, ∃ d, x₀ + s = u₀ (m + d) ∧ u = s + d) ∧
    (∀ u ∈ st.e0, ∃ s < t, ∃ d, x₀ + s = u₀ (m + d) ∧ u = s + 2 * d) ∧
    (∑ u ∈ Icc t 108, (A (x₀ + u) + B (x₀ + u) - L (x₀ + u))) ≤ st.bud
  -- One-step soundness: if `Valid t st` and `t ≤ 108`, then `∃ st' ∈ stepOne st, Valid (t + 1) st'`
  have hstep_sound (t : ℕ) (st : State108) (hV : Valid t st) (ht108 : t ≤ 108) :
      ∃ st' ∈ stepOne st, Valid (t + 1) st' := by
    obtain ⟨hst_t, ht1, _, hcl, hrl, hel, hrnd, hc1, hr1, he1, hzd, hr0, he0, hbud⟩ := hV
    have hxt_lt : x₀ + t < i_b := by omega
    -- Check `countColl st.e1 t st.r1 ≤ st.bud`
    have hcoll_le : countColl st.e1 t st.r1 ≤ st.bud := by
      have h1 : countColl st.e1 t st.r1 ≤
          ∑ u ∈ (Icc t 108).filter (fun u => u ∈ st.r1), (A (x₀ + u) + B (x₀ + u) - L (x₀ + u)) := by
        apply countColl_le_sum st.e1 t (fun u => A (x₀ + u) + B (x₀ + u) - L (x₀ + u)) st.r1 hrnd
        intro u hur htu hu108 hue
        obtain ⟨s1, _, hL1, hr1_eq⟩ := (hr1 u).mp hur
        obtain ⟨s2, _, hL2, he1_eq⟩ := (he1 u).mp hue
        have hAu : A (x₀ + u) = 1 := by dsimp [A]; rw [if_pos ⟨x₀ + s1, hL1, by omega⟩]
        have hBu : B (x₀ + u) = 1 := by dsimp [B]; rw [if_pos ⟨x₀ + s2, hL2, by omega⟩]
        have hLu : L (x₀ + u) ≤ 1 := by dsimp [L]; split_ifs <;> omega
        omega
      have h2 : ∑ u ∈ (Icc t 108).filter (fun u => u ∈ st.r1), (A (x₀ + u) + B (x₀ + u) - L (x₀ + u)) ≤
          ∑ u ∈ Icc t 108, (A (x₀ + u) + B (x₀ + u) - L (x₀ + u)) :=
        sum_le_sum_of_subset (filter_subset _ _)
      omega
    -- Relate `a_val` to `A (x₀ + t) + B (x₀ + t)`
    have hAt_iff : (∃ i, i + m < r i ∧ r i = x₀ + t + m) ↔ t ∈ st.r1 := by
      constructor
      · rintro ⟨i, hleft, hrow⟩
        have hix : x₀ ≤ i := by by_contra! h; have := hbefore i h; omega
        exact (hr1 t).mpr ⟨i - x₀, by omega, by rwa [Nat.add_sub_of_le hix], by rw [Nat.add_sub_of_le hix]; omega⟩
      · intro htr1
        obtain ⟨s, _, hL, hrow⟩ := (hr1 t).mp htr1
        exact ⟨x₀ + s, hL, by omega⟩
    have hBt_iff : (∃ i, i + m < r i ∧ 2 * r i = (x₀ + t) + 2 * m + i) ↔ t ∈ st.e1 := by
      constructor
      · rintro ⟨i, hleft, hdiag⟩
        have hix : x₀ ≤ i := by by_contra! h; have := hbefore i h; omega
        exact (he1 t).mpr ⟨i - x₀, by omega, by rwa [Nat.add_sub_of_le hix], by rw [Nat.add_sub_of_le hix]; omega⟩
      · intro hte1
        obtain ⟨s, _, hL, hdiag⟩ := (he1 t).mp hte1
        exact ⟨x₀ + s, hL, hdiag⟩
    have ha_eq : (if memNat t st.r1 then 1 else 0) + (if memNat t st.e1 then 1 else 0) =
        A (x₀ + t) + B (x₀ + t) := by
      dsimp [A, B]
      have h1 : (if memNat t st.r1 = true then (1 : ℕ) else 0) =
          (if ∃ i, i + m < r i ∧ r i = x₀ + t + m then 1 else 0) := by
        by_cases h : t ∈ st.r1
        · rw [if_pos ((memNat_eq_true t st.r1).mpr h), if_pos (hAt_iff.mpr h)]
        · rw [if_neg (by rw [memNat_eq_true]; exact h), if_neg (mt hAt_iff.mp h)]
      have h2 : (if memNat t st.e1 = true then (1 : ℕ) else 0) =
          (if ∃ i, i + m < r i ∧ 2 * r i = (x₀ + t) + 2 * m + i then 1 else 0) := by
        by_cases h : t ∈ st.e1
        · rw [if_pos ((memNat_eq_true t st.e1).mpr h), if_pos (hBt_iff.mpr h)]
        · rw [if_neg (by rw [memNat_eq_true]; exact h), if_neg (mt hBt_iff.mp h)]
      omega
    have hsplit : ∑ u ∈ Icc t 108, (A (x₀ + u) + B (x₀ + u) - L (x₀ + u)) =
        (A (x₀ + t) + B (x₀ + t) - L (x₀ + t)) +
        ∑ u ∈ Icc (t + 1) 108, (A (x₀ + u) + B (x₀ + u) - L (x₀ + u)) := by
      have hset : Icc t 108 = insert t (Icc (t + 1) 108) := by
        ext u; simp only [mem_Icc, mem_insert]; omega
      rw [hset, sum_insert (by simp)]
    -- Unfold `stepOne st`
    have hstep_eq : stepOne st =
        (let a := (if memNat t st.r1 then 1 else 0) + (if memNat t st.e1 then 1 else 0)
         (if a ≤ st.bud then [{ st with t := t + 1, bud := st.bud - a }] else []) ++
         (if 1 ≤ a && a - 1 ≤ st.bud then
            let bud' := st.bud - (a - 1)
            let d1 := nextFreeAux st.c1 st.r1 st.e1 t 330 1
            let s1 : State108 :=
              { c1 := d1 :: st.c1, r1 := (t + d1) :: st.r1, e1 := (t + 2 * d1) :: st.e1,
                r0 := st.r0, e0 := st.e0, zt := st.zt, zd := st.zd, t := t + 1, bud := bud' }
            if st.zd < d1 && d1 - st.zd ≤ t - st.zt &&
                !memNat (t + d1) st.r0 && !memNat (t + 2 * d1) st.e0 then
              let d2 := nextFreeAux st.c1 st.r1 st.e1 t 330 (d1 + 1)
              let s2 : State108 :=
                { c1 := d2 :: st.c1, r1 := (t + d2) :: st.r1, e1 := (t + 2 * d2) :: st.e1,
                  r0 := (t + d1) :: st.r0, e0 := (t + 2 * d1) :: st.e0,
                  zt := t, zd := d1, t := t + 1, bud := bud' }
              [s1, s2]
            else [s1]
          else [])) := by
      unfold stepOne
      rw [hst_t, if_neg (by omega)]
    rw [hstep_eq]
    -- Case split on `L (x₀ + t)`
    by_cases hLt : x₀ + t + m < r (x₀ + t)
    · -- `L (x₀ + t) = 1`: witness lands in `fireList`
      have hL1 : L (x₀ + t) = 1 := by dsimp [L]; rw [if_pos hLt]
      have hAB_ge1 : 1 ≤ A (x₀ + t) + B (x₀ + t) := by
        have := hL_le_AB (x₀ + t) (by omega) hxt_lt; omega
      let a_val := (if memNat t st.r1 then 1 else 0) + (if memNat t st.e1 then 1 else 0)
      have ha_cond : (decide (1 ≤ a_val) && decide (a_val - 1 ≤ st.bud)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, a_val]; omega
      let dt := r (x₀ + t) - (x₀ + t + m)
      have hdt_pos : 1 ≤ dt := by omega
      have hdt_eq : r (x₀ + t) = x₀ + t + m + dt := by omega
      have hdt_c1 : dt ∉ st.c1 := by
        intro hmem; obtain ⟨s, hs, _, hreq⟩ := (hc1 dt).mp hmem
        have := projection_inj_Y r hr (x₀ + s) (x₀ + t) (Or.inl (by omega)); omega
      have hdt_r1 : t + dt ∉ st.r1 := by
        intro hmem; obtain ⟨s, hs, _, hreq⟩ := (hr1 (t + dt)).mp hmem
        have := row_inj_Y r hr (show r (x₀ + s) = r (x₀ + t) by omega); omega
      have hdt_e1 : t + 2 * dt ∉ st.e1 := by
        intro hmem; obtain ⟨s, hs, _, hdiag⟩ := (he1 (t + 2 * dt)).mp hmem
        have := projection_inj_Y r hr (x₀ + s) (x₀ + t) (Or.inr (by omega)); omega
      have hfree_lt_is_zero (d : ℕ) (hd1 : 1 ≤ d) (hdlt : d < dt)
          (hdc : d ∉ st.c1) (hdr : t + d ∉ st.r1) (hde : t + 2 * d ∉ st.e1) :
          x₀ + t = u₀ (m + d) := by
        by_contra hne
        have hge1 : 1 ≤ a ((x₀ + t + m + d) * (x₀ + t + m + d) + (x₀ + t)) := by
          have := hzero_ge1 (x₀ + t) (m + d) hne
          rwa [show x₀ + t + (m + d) = x₀ + t + m + d by omega] at this
        rcases hblock (x₀ + t) d hxt_lt hge1 (by omega) with
          ⟨i, hi_lt, hleft, hcol⟩ | ⟨i, hi_lt, hleft, hrow⟩ | ⟨i, hi_lt, hleft, hdiag⟩
        · have hix : x₀ ≤ i := by by_contra! h; have := hbefore i h; omega
          exact hdc ((hc1 d).mpr ⟨i - x₀, by omega, by rwa [Nat.add_sub_of_le hix], by rw [Nat.add_sub_of_le hix]; omega⟩)
        · have hix : x₀ ≤ i := by by_contra! h; have := hbefore i h; omega
          exact hdr ((hr1 (t + d)).mpr ⟨i - x₀, by omega, by rwa [Nat.add_sub_of_le hix], by rw [Nat.add_sub_of_le hix]; omega⟩)
        · have hix : x₀ ≤ i := by by_contra! h; have := hbefore i h; omega
          exact hde ((he1 (t + 2 * d)).mpr ⟨i - x₀, by omega, by rwa [Nat.add_sub_of_le hix], by rw [Nat.add_sub_of_le hix]; omega⟩)
      obtain ⟨df1, hdf1_ge, hdf1_lt, hdf1_c, hdf1_r, hdf1_e⟩ :=
        exists_free_in_330 st.c1 st.r1 st.e1 t 1 (by omega) (by omega) (by omega)
      have hd1_spec := nextFreeAux_spec st.c1 st.r1 st.e1 t 330 1 df1 hdf1_ge hdf1_lt hdf1_c hdf1_r hdf1_e
      let d1 := nextFreeAux st.c1 st.r1 st.e1 t 330 1
      have hd1_ge1 : 1 ≤ d1 := hd1_spec.1
      have hd1_c : d1 ∉ st.c1 := hd1_spec.2.2.1
      have hd1_r : t + d1 ∉ st.r1 := hd1_spec.2.2.2.1
      have hd1_e : t + 2 * d1 ∉ st.e1 := hd1_spec.2.2.2.2.1
      have hd1_min : ∀ k, 1 ≤ k → k < d1 → k ∈ st.c1 ∨ t + k ∈ st.r1 ∨ t + 2 * k ∈ st.e1 :=
        hd1_spec.2.2.2.2.2
      have hd1_le_dt : d1 ≤ dt := by
        by_contra! hlt
        rcases hd1_min dt hdt_pos hlt with h | h | h
        · exact hdt_c1 h
        · exact hdt_r1 h
        · exact hdt_e1 h
      have hupd_c1 (d : ℕ) : d ∈ dt :: st.c1 ↔
          ∃ s < t + 1, x₀ + s + m < r (x₀ + s) ∧ r (x₀ + s) = x₀ + s + m + d := by
        rw [List.mem_cons, hc1]; constructor
        · rintro (rfl | ⟨s, hs, hL, heq⟩)
          · exact ⟨t, by omega, hLt, hdt_eq⟩
          · exact ⟨s, by omega, hL, heq⟩
        · rintro ⟨s, hs, hL, heq⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hlt
          · exact Or.inl (by omega)
          · exact Or.inr ⟨s, hlt, hL, heq⟩
      have hupd_r1 (u : ℕ) : u ∈ (t + dt) :: st.r1 ↔
          ∃ s < t + 1, x₀ + s + m < r (x₀ + s) ∧ r (x₀ + s) = x₀ + m + u := by
        rw [List.mem_cons, hr1]; constructor
        · rintro (rfl | ⟨s, hs, hL, heq⟩)
          · exact ⟨t, by omega, hLt, by omega⟩
          · exact ⟨s, by omega, hL, heq⟩
        · rintro ⟨s, hs, hL, heq⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hlt
          · exact Or.inl (by omega)
          · exact Or.inr ⟨s, hlt, hL, heq⟩
      have hupd_e1 (u : ℕ) : u ∈ (t + 2 * dt) :: st.e1 ↔
          ∃ s < t + 1, x₀ + s + m < r (x₀ + s) ∧ 2 * r (x₀ + s) = (x₀ + u) + 2 * m + (x₀ + s) := by
        rw [List.mem_cons, he1]; constructor
        · rintro (rfl | ⟨s, hs, hL, heq⟩)
          · exact ⟨t, by omega, hLt, by omega⟩
          · exact ⟨s, by omega, hL, heq⟩
        · rintro ⟨s, hs, hL, heq⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hlt
          · exact Or.inl (by omega)
          · exact Or.inr ⟨s, hlt, hL, heq⟩
      have hbud' : ∑ u ∈ Icc (t + 1) 108, (A (x₀ + u) + B (x₀ + u) - L (x₀ + u)) ≤
          st.bud - (a_val - 1) := by dsimp [a_val]; omega
      rcases eq_or_lt_of_le hd1_le_dt with hd1_eq | hd1_lt
      · -- Branch B1: `d1 = dt` → witness is `s1`
        let s1 : State108 :=
          { c1 := d1 :: st.c1, r1 := (t + d1) :: st.r1, e1 := (t + 2 * d1) :: st.e1,
            r0 := st.r0, e0 := st.e0, zt := st.zt, zd := st.zd,
            t := t + 1, bud := st.bud - (a_val - 1) }
        refine ⟨s1, ?_, ?_⟩
        · dsimp only; rw [List.mem_append]; right
          change s1 ∈ (if (decide (1 ≤ a_val) && decide (a_val - 1 ≤ st.bud)) = true then _ else [])
          rw [if_pos ha_cond]
          by_cases hcond2 : (decide (st.zd < d1) && decide (d1 - st.zd ≤ t - st.zt) &&
              !memNat (t + d1) st.r0 && !memNat (t + 2 * d1) st.e0) = true
          · rw [if_pos hcond2]; exact List.mem_cons_self
          · rw [if_neg hcond2]; exact List.mem_cons_self
        · refine ⟨rfl, by omega, by omega, by simp [s1]; omega, by simp [s1]; omega, by simp [s1]; omega,
            by dsimp [s1]; rw [hd1_eq]; exact List.nodup_cons.mpr ⟨hdt_r1, hrnd⟩,
            by dsimp [s1]; rw [hd1_eq]; exact hupd_c1,
            by dsimp [s1]; rw [hd1_eq]; exact hupd_r1,
            by dsimp [s1]; rw [hd1_eq]; exact hupd_e1,
            ⟨by dsimp [s1]; omega, hzd.2⟩,
            fun u hu => by obtain ⟨s, hs, d, h1, h2⟩ := hr0 u hu; exact ⟨s, by omega, d, h1, h2⟩,
            fun u hu => by obtain ⟨s, hs, d, h1, h2⟩ := he0 u hu; exact ⟨s, by omega, d, h1, h2⟩,
            hbud'⟩
      · -- Branch B2: `d1 < dt` → witness is `s2` with `d2 = dt`
        have hz_d1 : x₀ + t = u₀ (m + d1) := hfree_lt_is_zero d1 hd1_ge1 hd1_lt hd1_c hd1_r hd1_e
        have hzd_lt : st.zd < d1 := by
          by_contra! hle
          have hmono : u₀ (m + d1) ≤ u₀ (m + st.zd) := hu₀_mono.monotone (by omega)
          omega
        have hgap : d1 - st.zd ≤ t - st.zt := by
          have hg := stream_gap_Q hu₀_mono (show m + st.zd ≤ m + d1 by omega)
          omega
        have hr0_not : t + d1 ∉ st.r0 := by
          intro hmem; obtain ⟨s, hs, d, hsu, hrow⟩ := hr0 (t + d1) hmem
          have hrow0 : r0_seq (x₀ + s) = r0_seq (x₀ + t) := by
            rw [hsu, hz_d1, hu₀_col, hu₀_col]; omega
          have := row_inj_Y r0_seq hr0_seq hrow0; omega
        have he0_not : t + 2 * d1 ∉ st.e0 := by
          intro hmem; obtain ⟨s, hs, d, hsu, hdiag⟩ := he0 (t + 2 * d1) hmem
          have hd0 : (x₀ + s) + 2 * r0_seq (x₀ + t) = (x₀ + t) + 2 * r0_seq (x₀ + s) := by
            rw [hsu, hz_d1, hu₀_col, hu₀_col]; omega
          have := projection_inj_Y r0_seq hr0_seq (x₀ + s) (x₀ + t) (Or.inr hd0); omega
        have hB2_cond : (decide (st.zd < d1) && decide (d1 - st.zd ≤ t - st.zt) &&
            !memNat (t + d1) st.r0 && !memNat (t + 2 * d1) st.e0) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', memNat_eq_false]
          exact ⟨⟨⟨hzd_lt, hgap⟩, hr0_not⟩, he0_not⟩
        obtain ⟨df2, hdf2_ge, hdf2_lt, hdf2_c, hdf2_r, hdf2_e⟩ :=
          exists_free_in_330 st.c1 st.r1 st.e1 t (d1 + 1) (by omega) (by omega) (by omega)
        have hd2_spec := nextFreeAux_spec st.c1 st.r1 st.e1 t 330 (d1 + 1) df2 hdf2_ge hdf2_lt hdf2_c hdf2_r hdf2_e
        let d2 := nextFreeAux st.c1 st.r1 st.e1 t 330 (d1 + 1)
        have hd2_le_dt : d2 ≤ dt := by
          by_contra! hlt
          rcases hd2_spec.2.2.2.2.2 dt (by omega) hlt with h | h | h
          · exact hdt_c1 h
          · exact hdt_r1 h
          · exact hdt_e1 h
        have hd2_eq : d2 = dt := by
          rcases eq_or_lt_of_le hd2_le_dt with heq | hlt
          · exact heq
          · have hz_d2 : x₀ + t = u₀ (m + d2) :=
              hfree_lt_is_zero d2 (by have := hd2_spec.1; omega) hlt
                hd2_spec.2.2.1 hd2_spec.2.2.2.1 hd2_spec.2.2.2.2.1
            have hlt_u : u₀ (m + d1) < u₀ (m + d2) := hu₀_mono (by have := hd2_spec.1; omega)
            omega
        let s2 : State108 :=
          { c1 := d2 :: st.c1, r1 := (t + d2) :: st.r1, e1 := (t + 2 * d2) :: st.e1,
            r0 := (t + d1) :: st.r0, e0 := (t + 2 * d1) :: st.e0,
            zt := t, zd := d1, t := t + 1, bud := st.bud - (a_val - 1) }
        refine ⟨s2, ?_, ?_⟩
        · dsimp only; rw [List.mem_append]; right
          change s2 ∈ (if (decide (1 ≤ a_val) && decide (a_val - 1 ≤ st.bud)) = true then _ else [])
          rw [if_pos ha_cond]
          change s2 ∈ (if (decide (st.zd < d1) && decide (d1 - st.zd ≤ t - st.zt) &&
              !memNat (t + d1) st.r0 && !memNat (t + 2 * d1) st.e0) = true then _ else _)
          rw [if_pos hB2_cond]
          simp [s2, d2, d1, a_val]
        · refine ⟨rfl, by omega, by omega, by simp [s2]; omega, by simp [s2]; omega, by simp [s2]; omega,
            by dsimp [s2]; rw [hd2_eq]; exact List.nodup_cons.mpr ⟨hdt_r1, hrnd⟩,
            by dsimp [s2]; rw [hd2_eq]; exact hupd_c1,
            by dsimp [s2]; rw [hd2_eq]; exact hupd_r1,
            by dsimp [s2]; rw [hd2_eq]; exact hupd_e1,
            ⟨by dsimp [s2]; omega, hz_d1⟩,
            fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact ⟨t, by omega, d1, hz_d1, rfl⟩
              · obtain ⟨s, hs, d, h1, h2⟩ := hr0 u hu'; exact ⟨s, by omega, d, h1, h2⟩,
            fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact ⟨t, by omega, d1, hz_d1, rfl⟩
              · obtain ⟨s, hs, d, h1, h2⟩ := he0 u hu'; exact ⟨s, by omega, d, h1, h2⟩,
            hbud'⟩
    · -- `L (x₀ + t) = 0`: witness lands in `skipList`
      have hL0 : L (x₀ + t) = 0 := by dsimp [L]; rw [if_neg hLt]
      let a_val := (if memNat t st.r1 then 1 else 0) + (if memNat t st.e1 then 1 else 0)
      have ha_le : a_val ≤ st.bud := by dsimp [a_val]; omega
      let s0 : State108 := { st with t := t + 1, bud := st.bud - a_val }
      refine ⟨s0, ?_, ?_⟩
      · dsimp only; rw [List.mem_append]; left
        change s0 ∈ (if a_val ≤ st.bud then [s0] else [])
        rw [if_pos ha_le]; simp
      · refine ⟨rfl, by omega, by omega, by dsimp [s0]; omega, by dsimp [s0]; omega, by dsimp [s0]; omega, hrnd,
          fun d => by
            dsimp [s0]; rw [hc1]; constructor
            · rintro ⟨s, hs, h1, h2⟩; exact ⟨s, by omega, h1, h2⟩
            · rintro ⟨s, hs, h1, h2⟩
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hlt
              · exact False.elim (hLt h1)
              · exact ⟨s, hlt, h1, h2⟩,
          fun u => by
            dsimp [s0]; rw [hr1]; constructor
            · rintro ⟨s, hs, h1, h2⟩; exact ⟨s, by omega, h1, h2⟩
            · rintro ⟨s, hs, h1, h2⟩
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hlt
              · exact False.elim (hLt h1)
              · exact ⟨s, hlt, h1, h2⟩,
          fun u => by
            dsimp [s0]; rw [he1]; constructor
            · rintro ⟨s, hs, h1, h2⟩; exact ⟨s, by omega, h1, h2⟩
            · rintro ⟨s, hs, h1, h2⟩
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hlt
              · exact False.elim (hLt h1)
              · exact ⟨s, hlt, h1, h2⟩,
          ⟨by dsimp [s0]; omega, hzd.2⟩,
          fun u hu => by obtain ⟨s, hs, d, h1, h2⟩ := hr0 u hu; exact ⟨s, by omega, d, h1, h2⟩,
          fun u hu => by obtain ⟨s, hs, d, h1, h2⟩ := he0 u hu; exact ⟨s, by omega, d, h1, h2⟩,
          by dsimp [s0, a_val]; omega⟩
  -- Multi-step induction for `stepN`
  have hstepN_sound : ∀ n t sts, t + n ≤ 109 →
      (∃ st ∈ sts, Valid t st) → ∃ st' ∈ stepN n sts, Valid (t + n) st' := by
    intro n
    induction n with
    | zero =>
      intro t sts _ h; simpa [stepN] using h
    | succ n ih =>
      intro t sts htn ⟨st, hst, hV⟩
      obtain ⟨st1, hst1, hV1⟩ := hstep_sound t st hV (by omega)
      have hmem1 : st1 ∈ stepList sts := mem_stepList hst hst1
      rw [stepN_step]
      have hrec := ih (t + 1) (stepList sts) (by omega) ⟨st1, hmem1, hV1⟩
      rwa [show t + 1 + n = t + (n + 1) by omega] at hrec
  -- Conclude by contradiction with `stepN_72_empty`!
  by_contra! hlt2
  have hinit : Valid 1 initState108 := by
    refine ⟨rfl, le_rfl, by omega, by simp [initState108], by simp [initState108],
      by simp [initState108], by simp [initState108], ?_, ?_, ?_, ?_, ?_, ?_, by dsimp [initState108]; omega⟩
    · intro d; simp only [initState108, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨0, by omega, by simp [hrx0], by simp [hrx0]⟩
      · rintro ⟨s, hs, _, hreq⟩
        have hs0 : s = 0 := by omega
        subst hs0; simp only [add_zero] at hreq; omega
    · intro u; simp only [initState108, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨0, by omega, by simp [hrx0], by simp [hrx0]⟩
      · rintro ⟨s, hs, _, hreq⟩
        have hs0 : s = 0 := by omega
        subst hs0; simp only [add_zero] at hreq; omega
    · intro u; simp only [initState108, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨0, by omega, by simp [hrx0], by simp [hrx0]; omega⟩
      · rintro ⟨s, hs, _, hdiag⟩
        have hs0 : s = 0 := by omega
        subst hs0; simp only [add_zero] at hdiag; omega
    · exact ⟨by simp [initState108], by simp [initState108, hx0_eq_u0]⟩
    · intro u hu; simp only [initState108, List.mem_singleton] at hu; subst hu
      exact ⟨0, by omega, 0, by simp [hx0_eq_u0], by omega⟩
    · intro u hu; simp only [initState108, List.mem_singleton] at hu; subst hu
      exact ⟨0, by omega, 0, by simp [hx0_eq_u0], by omega⟩
  obtain ⟨st', hmem', _⟩ := hstepN_sound 72 1 [initState108] (by omega) ⟨initState108, List.mem_cons_self, hinit⟩
  rw [stepN_72_empty] at hmem'
  simp at hmem'

/-- Kernel `M(t, d) = t - (t - d)_+ - (t - 2d)_+` (non-decreasing in `d`). -/
def M_val (t d : ℝ) : ℝ := t - max 0 (t - d) - max 0 (t - 2 * d)

lemma M_val_mono_d (t d₁ d₂ : ℝ) (h : d₁ ≤ d₂) : M_val t d₁ ≤ M_val t d₂ := by
  unfold M_val
  have h1 : max 0 (t - d₂) ≤ max 0 (t - d₁) := max_le_max_left 0 (by linarith)
  have h2 : max 0 (t - 2 * d₂) ≤ max 0 (t - 2 * d₁) := max_le_max_left 0 (by linarith)
  linarith

/-- Exact `M_val` + inversion bound for EVERY nonpositive column `-m`:
for the unique `i_b` with `r i_b = i_b + m`,
`∑_{i < i_b, i + m < r i} M_val (i_b - i) (r i - (i + m)) + #{i < i_b | i + m < r i} ≤ 216`. -/
theorem nonpos_M_bound (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2 * r s ∧ a (r s * r s + s) = 1)
    (m i_b : ℕ) (hib : r i_b = i_b + m) :
    let S := (range i_b).filter (fun i => i + m < r i)
    (∑ i ∈ S, M_val ((i_b - i : ℕ) : ℝ) ((r i - (i + m) : ℕ) : ℝ)) + (S.card : ℝ) ≤ 216 := by
  intro S
  by_cases hSne : S.Nonempty
  · let x₀ := S.min' hSne
    have hx0_mem : x₀ ∈ S := S.min'_mem hSne
    have hx0_lt : x₀ < i_b := (mem_range.mp (mem_filter.mp hx0_mem).1)
    have hover : x₀ + m < r x₀ := (mem_filter.mp hx0_mem).2
    have hbefore : ∀ x, x < x₀ → r x ≤ x + m := by
      intro x hx
      by_contra! hgt
      have hmem : x ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), hgt⟩
      have hle : x₀ ≤ x := S.min'_le x hmem
      omega
    let L (x : ℕ) : ℕ := if x + m < r x then 1 else 0
    let A (x : ℕ) : ℕ := if ∃ i, i + m < r i ∧ r i = x + m then 1 else 0
    let B (x : ℕ) : ℕ := if ∃ i, i + m < r i ∧ 2 * r i = x + 2 * m + i then 1 else 0
    choose r0_seq hr0_seq using fun s => actual_left_rays s 0
    obtain ⟨u₀, _, hu₀_col⟩ := nonpositive_Q r0_seq hr0_seq
    have hzero_iff (s d : ℕ) : a ((s + d) * (s + d) + s) = 0 ↔ s = u₀ d := by
      constructor
      · intro hz
        have hreq := actual_left_injective (hr0_seq s).1 (by omega : s ≤ 2 * (s + d))
          ((hr0_seq s).2.trans hz.symm)
        exact projection_inj_Y r0_seq hr0_seq s (u₀ d) (Or.inl (by have := hu₀_col d; omega))
      · rintro rfl
        have h1 := hu₀_col d
        have h2 := (hr0_seq (u₀ d)).2
        rwa [← h1]
    have hL_le_AB_base (x : ℕ) (hx_lt : x < i_b) (hne : x ≠ u₀ m) : L x ≤ A x + B x := by
      by_cases hL : x + m < r x
      · have hge1 : 1 ≤ a ((x + m) * (x + m) + x) := by
          by_contra! h
          exact hne ((hzero_iff x m).mp (by omega))
        obtain ⟨i, hi, hrel⟩ := earlier_Y r hr (x + m) x (by omega) hL hge1
        rcases hrel with hrow | hcol | hdiag
        · have hix : i < x := by rcases hi with h | ⟨_, h⟩ <;> omega
          have hA1 : A x = 1 := by dsimp [A]; rw [if_pos ⟨i, by omega, hrow⟩]
          have hL1 : L x = 1 := by dsimp [L]; rw [if_pos hL]
          omega
        · have heq_ib : i = i_b := projection_inj_Y r hr i i_b (Or.inl (by omega))
          subst heq_ib; rcases hi with h | ⟨h, _⟩ <;> omega
        · have hri_lt : r i < x + m := by rcases hi with h | ⟨h, _⟩ <;> omega
          have hB1 : B x = 1 := by dsimp [B]; rw [if_pos ⟨i, by omega, by omega⟩]
          have hL1 : L x = 1 := by dsimp [L]; rw [if_pos hL]
          omega
      · have hL0 : L x = 0 := by dsimp [L]; rw [if_neg hL]
        omega
    have hA0 : A x₀ = 0 := by
      dsimp [A]; rw [if_neg]; rintro ⟨i, hL, hrow⟩
      have := hbefore i (by omega); omega
    have hB0 : B x₀ = 0 := by
      dsimp [B]; rw [if_neg]; rintro ⟨i, hL, hdiag⟩
      have := hbefore i (by omega); omega
    have hx0_eq_u0 : x₀ = u₀ m := by
      by_contra hne
      have h := hL_le_AB_base x₀ hx0_lt hne
      have hL0 : L x₀ = 1 := by dsimp [L]; rw [if_pos hover]
      omega
    have hL_le_AB (x : ℕ) (hx1 : x₀ < x) (hx2 : x < i_b) : L x ≤ A x + B x :=
      hL_le_AB_base x hx2 (by omega)
    let Q (z : ℕ) : ℤ := ∑ x ∈ Icc x₀ z, ((L x : ℤ) - (A x : ℤ) - (B x : ℤ))
    have hQ0 : Q x₀ = 1 := by
      dsimp [Q]; rw [Icc_self, sum_singleton]
      have hL0 : L x₀ = 1 := by dsimp [L]; rw [if_pos hover]
      rw [hL0, hA0, hB0]; norm_num
    have hQ_anti (z : ℕ) (hz1 : x₀ ≤ z) (hz2 : z + 1 < i_b) : Q (z + 1) ≤ Q z := by
      dsimp [Q]
      have hset : Icc x₀ (z + 1) = insert (z + 1) (Icc x₀ z) := by
        ext u; simp only [mem_Icc, mem_insert]; omega
      rw [hset, sum_insert (by simp)]
      have hstep := hL_le_AB (z + 1) (by omega) hz2
      omega
    have hQ_le_one (z : ℕ) (hz1 : x₀ ≤ z) (hz2 : z < i_b) : Q z ≤ 1 := by
      induction z, hz1 using Nat.le_induction with
      | base => linarith [hQ0]
      | succ z hz ih =>
        exact (hQ_anti z hz hz2).trans (ih (by omega))
    have hQ_le_neg_one (z : ℕ) (hz1 : x₀ + 108 ≤ z) (hz2 : z < i_b) : Q z ≤ -1 := by
      have hbase : Q (x₀ + 108) ≤ -1 := by
        have hloss := lost_slot_ge_two_108 r hr m i_b x₀ hib hbefore hover (by omega)
        have hset : Icc x₀ (x₀ + 108) = insert x₀ ((Icc 1 108).image (fun t => x₀ + t)) := by
          ext u; simp only [mem_Icc, mem_insert, mem_image]
          constructor
          · intro ⟨h1, h2⟩
            rcases eq_or_lt_of_le h1 with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨u - x₀, ⟨by omega, by omega⟩, by omega⟩
          · rintro (rfl | ⟨t, ⟨h1, h2⟩, rfl⟩) <;> omega
        dsimp [Q]
        rw [hset, sum_insert (by simp), sum_image (by intro a _ b _ h; dsimp at h; omega)]
        have hL0 : L x₀ = 1 := by dsimp [L]; rw [if_pos hover]
        have hsum_neg : ∑ t ∈ Icc 1 108, ((L (x₀ + t) : ℤ) - (A (x₀ + t) : ℤ) - (B (x₀ + t) : ℤ)) =
            - ((∑ t ∈ Icc 1 108, (A (x₀ + t) + B (x₀ + t) - L (x₀ + t)) : ℕ) : ℤ) := by
          rw [Nat.cast_sum, ← sum_neg_distrib]
          apply sum_congr rfl
          intro t ht
          have h1 := (mem_Icc.mp ht).1
          have h2 := (mem_Icc.mp ht).2
          have hle := hL_le_AB (x₀ + t) (by omega) (by omega)
          omega
        rw [hsum_neg, hL0, hA0, hB0]
        have hloss' : 2 ≤ ∑ t ∈ Icc 1 108, (A (x₀ + t) + B (x₀ + t) - L (x₀ + t)) := hloss
        omega
      induction z, hz1 using Nat.le_induction with
      | base => exact hbase
      | succ z hz ih =>
        exact (hQ_anti z (by omega) hz2).trans (ih (by omega))
    have hsumQ_ub : ∑ z ∈ Ico x₀ i_b, Q z ≤ 216 - ((i_b - x₀ : ℕ) : ℤ) := by
      by_cases hshort : i_b ≤ x₀ + 108
      · have h1 : ∑ z ∈ Ico x₀ i_b, Q z ≤ ∑ _z ∈ Ico x₀ i_b, (1 : ℤ) :=
          sum_le_sum (fun z hz => hQ_le_one z (mem_Ico.mp hz).1 (mem_Ico.mp hz).2)
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at h1
        omega
      · have hpart : Ico x₀ i_b = Ico x₀ (x₀ + 108) ∪ Ico (x₀ + 108) i_b := by
          ext z; simp only [mem_Ico, mem_union]; omega
        have hdisj : Disjoint (Ico x₀ (x₀ + 108)) (Ico (x₀ + 108) i_b) := by
          rw [disjoint_left]; intro z h1 h2; simp only [mem_Ico] at h1 h2; omega
        rw [hpart, sum_union hdisj]
        have h1 : ∑ z ∈ Ico x₀ (x₀ + 108), Q z ≤ ∑ _z ∈ Ico x₀ (x₀ + 108), (1 : ℤ) :=
          sum_le_sum (fun z hz => hQ_le_one z (mem_Ico.mp hz).1 (by have := (mem_Ico.mp hz).2; omega))
        have h2 : ∑ z ∈ Ico (x₀ + 108) i_b, Q z ≤ ∑ _z ∈ Ico (x₀ + 108) i_b, (-1 : ℤ) :=
          sum_le_sum (fun z hz => hQ_le_neg_one z (mem_Ico.mp hz).1 (mem_Ico.mp hz).2)
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at h1
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at h2
        omega
    have hsumQ_swap : ∑ z ∈ Ico x₀ i_b, Q z =
        ∑ x ∈ Ico x₀ i_b, ((L x : ℤ) - (A x : ℤ) - (B x : ℤ)) * ((i_b - x : ℕ) : ℤ) := by
      dsimp [Q]
      have h1 : ∑ z ∈ Ico x₀ i_b, ∑ x ∈ Icc x₀ z, ((L x : ℤ) - (A x : ℤ) - (B x : ℤ)) =
          ∑ z ∈ Ico x₀ i_b, ∑ x ∈ Ico x₀ i_b, if x ≤ z then ((L x : ℤ) - (A x : ℤ) - (B x : ℤ)) else 0 := by
        apply sum_congr rfl; intro z hz
        rw [← sum_filter]
        apply sum_congr _ (fun _ _ => rfl)
        ext x; simp only [mem_Icc, mem_filter, mem_Ico]
        have := (mem_Ico.mp hz).2; omega
      rw [h1, sum_comm]
      apply sum_congr rfl; intro x hx
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hcard : ((Ico x₀ i_b).filter (fun z => x ≤ z)).card = i_b - x := by
        have hset : (Ico x₀ i_b).filter (fun z => x ≤ z) = Ico x i_b := by
          ext z; simp only [mem_filter, mem_Ico]
          have := (mem_Ico.mp hx).1; omega
        rw [hset, Nat.card_Ico]
      rw [hcard]; ring
    have hS_sub : S ⊆ Ico x₀ i_b := by
      intro i hi
      exact mem_Ico.mpr ⟨S.min'_le i hi, mem_range.mp (mem_filter.mp hi).1⟩
    have hL_sum : ∑ x ∈ Ico x₀ i_b, (L x : ℤ) * ((i_b - x : ℕ) : ℤ) =
        ∑ i ∈ S, ((i_b - i : ℕ) : ℤ) := by
      have hset : (Ico x₀ i_b).filter (fun x => x + m < r x) = S := by
        ext x; simp only [mem_filter, mem_Ico, S, mem_range]
        constructor
        · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h2, h3⟩
        · rintro ⟨h2, h3⟩
          have hmem : x ∈ S := mem_filter.mpr ⟨mem_range.mpr h2, h3⟩
          exact ⟨⟨S.min'_le x hmem, h2⟩, h3⟩
      rw [← hset, sum_filter]
      apply sum_congr rfl; intro x _; dsimp [L]; split_ifs <;> ring
    have hA_sum : ∑ x ∈ Ico x₀ i_b, (A x : ℤ) * ((i_b - x : ℕ) : ℤ) =
        ∑ i ∈ S, ((i_b - (r i - m) : ℕ) : ℤ) := by
      let f (i : ℕ) := r i - m
      have hinj : Set.InjOn f (S : Set ℕ) := by
        intro i₁ hi₁ i₂ hi₂ heq
        have h1 := (mem_filter.mp hi₁).2
        have h2 := (mem_filter.mp hi₂).2
        exact row_inj_Y r hr (by dsimp [f] at heq; omega)
      have hA_set : (Ico x₀ i_b).filter (fun x => ∃ i, i + m < r i ∧ r i = x + m) =
          (S.filter (fun i => f i < i_b)).image f := by
        ext x; simp only [mem_filter, mem_Ico, mem_image, S, mem_range]
        constructor
        · rintro ⟨⟨_, hx2⟩, i, hL, hrow⟩
          exact ⟨i, ⟨⟨by omega, hL⟩, by dsimp [f]; omega⟩, by dsimp [f]; omega⟩
        · rintro ⟨i, ⟨⟨_, hL⟩, hf⟩, rfl⟩
          have hix : x₀ ≤ i := S.min'_le i (mem_filter.mpr ⟨mem_range.mpr (by dsimp [f] at hf; omega), hL⟩)
          exact ⟨⟨by dsimp [f]; omega, hf⟩, i, hL, by dsimp [f]; omega⟩
      have h1 : ∑ x ∈ Ico x₀ i_b, (A x : ℤ) * ((i_b - x : ℕ) : ℤ) =
          ∑ x ∈ (Ico x₀ i_b).filter (fun x => ∃ i, i + m < r i ∧ r i = x + m), ((i_b - x : ℕ) : ℤ) := by
        rw [sum_filter]; apply sum_congr rfl; intro x _; dsimp [A]; split_ifs <;> ring
      rw [h1, hA_set, sum_image (fun i₁ hi₁ i₂ hi₂ h => hinj (mem_filter.mp hi₁).1 (mem_filter.mp hi₂).1 h)]
      rw [sum_filter]
      apply sum_congr rfl; intro i _
      split_ifs with hlt
      · rfl
      · have : i_b - f i = 0 := by omega
        rw [this]; rfl
    have hB_sum : ∑ x ∈ Ico x₀ i_b, (B x : ℤ) * ((i_b - x : ℕ) : ℤ) =
        ∑ i ∈ S, ((i_b - (2 * r i - 2 * m - i) : ℕ) : ℤ) := by
      let g (i : ℕ) := 2 * r i - 2 * m - i
      have hinj : Set.InjOn g (S : Set ℕ) := by
        intro i₁ hi₁ i₂ hi₂ heq
        have h1 := (mem_filter.mp hi₁).2
        have h2 := (mem_filter.mp hi₂).2
        exact projection_inj_Y r hr i₁ i₂ (Or.inr (by dsimp [g] at heq; omega))
      have hB_set : (Ico x₀ i_b).filter (fun x => ∃ i, i + m < r i ∧ 2 * r i = x + 2 * m + i) =
          (S.filter (fun i => g i < i_b)).image g := by
        ext x; simp only [mem_filter, mem_Ico, mem_image, S, mem_range]
        constructor
        · rintro ⟨⟨_, hx2⟩, i, hL, hdiag⟩
          exact ⟨i, ⟨⟨by omega, hL⟩, by dsimp [g]; omega⟩, by dsimp [g]; omega⟩
        · rintro ⟨i, ⟨⟨_, hL⟩, hg⟩, rfl⟩
          have hix : x₀ ≤ i := S.min'_le i (mem_filter.mpr ⟨mem_range.mpr (by dsimp [g] at hg; omega), hL⟩)
          exact ⟨⟨by dsimp [g]; omega, hg⟩, i, hL, by dsimp [g]; omega⟩
      have h1 : ∑ x ∈ Ico x₀ i_b, (B x : ℤ) * ((i_b - x : ℕ) : ℤ) =
          ∑ x ∈ (Ico x₀ i_b).filter (fun x => ∃ i, i + m < r i ∧ 2 * r i = x + 2 * m + i), ((i_b - x : ℕ) : ℤ) := by
        rw [sum_filter]; apply sum_congr rfl; intro x _; dsimp [B]; split_ifs <;> ring
      rw [h1, hB_set, sum_image (fun i₁ hi₁ i₂ hi₂ h => hinj (mem_filter.mp hi₁).1 (mem_filter.mp hi₂).1 h)]
      rw [sum_filter]
      apply sum_congr rfl; intro i _
      split_ifs with hlt
      · rfl
      · have : i_b - g i = 0 := by omega
        rw [this]; rfl
    have hsumQ_eq_M : ((∑ z ∈ Ico x₀ i_b, Q z : ℤ) : ℝ) =
        ∑ i ∈ S, M_val ((i_b - i : ℕ) : ℝ) ((r i - (i + m) : ℕ) : ℝ) := by
      have hZ : ∑ z ∈ Ico x₀ i_b, Q z =
          ∑ i ∈ S, (((i_b - i : ℕ) : ℤ) - ((i_b - (r i - m) : ℕ) : ℤ) - ((i_b - (2 * r i - 2 * m - i) : ℕ) : ℤ)) := by
        rw [hsumQ_swap]
        have hdist : ∑ x ∈ Ico x₀ i_b, ((L x : ℤ) - (A x : ℤ) - (B x : ℤ)) * ((i_b - x : ℕ) : ℤ) =
            (∑ x ∈ Ico x₀ i_b, (L x : ℤ) * ((i_b - x : ℕ) : ℤ)) -
            (∑ x ∈ Ico x₀ i_b, (A x : ℤ) * ((i_b - x : ℕ) : ℤ)) -
            (∑ x ∈ Ico x₀ i_b, (B x : ℤ) * ((i_b - x : ℕ) : ℤ)) := by
          simp only [sub_mul, sum_sub_distrib]
        rw [hdist, hL_sum, hA_sum, hB_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      rw [hZ]
      push_cast
      apply sum_congr rfl
      intro i hi
      have hi_lt : i < i_b := mem_range.mp (mem_filter.mp hi).1
      have hi_L : i + m < r i := (mem_filter.mp hi).2
      unfold M_val
      have hA_max : ((i_b - (r i - m) : ℕ) : ℝ) =
          max 0 (((i_b - i : ℕ) : ℝ) - ((r i - (i + m) : ℕ) : ℝ)) := by
        by_cases h : r i - m ≤ i_b
        · rw [max_eq_right]
          · have h1 : (i_b - (r i - m) : ℕ) + (r i - (i + m) : ℕ) = i_b - i := by omega
            have h1R : ((i_b - (r i - m) : ℕ) : ℝ) + ((r i - (i + m) : ℕ) : ℝ) = ((i_b - i : ℕ) : ℝ) := by
              exact_mod_cast h1
            linarith
          · have h1 : r i - (i + m) ≤ i_b - i := by omega
            have h1R : ((r i - (i + m) : ℕ) : ℝ) ≤ ((i_b - i : ℕ) : ℝ) := by exact_mod_cast h1
            linarith
        · have h0 : i_b - (r i - m) = 0 := by omega
          rw [h0, Nat.cast_zero, max_eq_left]
          have h1 : i_b - i ≤ r i - (i + m) := by omega
          have h1R : ((i_b - i : ℕ) : ℝ) ≤ ((r i - (i + m) : ℕ) : ℝ) := by exact_mod_cast h1
          linarith
      have hB_max : ((i_b - (2 * r i - 2 * m - i) : ℕ) : ℝ) =
          max 0 (((i_b - i : ℕ) : ℝ) - 2 * ((r i - (i + m) : ℕ) : ℝ)) := by
        by_cases h : 2 * r i - 2 * m - i ≤ i_b
        · rw [max_eq_right]
          · have h1 : (i_b - (2 * r i - 2 * m - i) : ℕ) + 2 * (r i - (i + m) : ℕ) = i_b - i := by omega
            have h1R : ((i_b - (2 * r i - 2 * m - i) : ℕ) : ℝ) + 2 * ((r i - (i + m) : ℕ) : ℝ) =
                ((i_b - i : ℕ) : ℝ) := by exact_mod_cast h1
            linarith
          · have h1 : 2 * (r i - (i + m)) ≤ i_b - i := by omega
            have h1R : 2 * ((r i - (i + m) : ℕ) : ℝ) ≤ ((i_b - i : ℕ) : ℝ) := by exact_mod_cast h1
            linarith
        · have h0 : i_b - (2 * r i - 2 * m - i) = 0 := by omega
          rw [h0, Nat.cast_zero, max_eq_left]
          have h1 : i_b - i ≤ 2 * (r i - (i + m)) := by omega
          have h1R : ((i_b - i : ℕ) : ℝ) ≤ 2 * ((r i - (i + m) : ℕ) : ℝ) := by exact_mod_cast h1
          linarith
      rw [hA_max, hB_max]
    have hScard : S.card ≤ i_b - x₀ := by
      calc S.card ≤ (Ico x₀ i_b).card := card_le_card hS_sub
        _ = i_b - x₀ := Nat.card_Ico _ _
    have hsumQ_ubR : ((∑ z ∈ Ico x₀ i_b, Q z : ℤ) : ℝ) ≤ 216 - ((i_b - x₀ : ℕ) : ℝ) := by
      exact_mod_cast hsumQ_ub
    have hScardR : (S.card : ℝ) ≤ ((i_b - x₀ : ℕ) : ℝ) := by exact_mod_cast hScard
    linarith [hsumQ_eq_M, hsumQ_ubR, hScardR]
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    rw [hSne]; norm_num

end Sec_Kernel108

end OMA.NoTwoOnes
