import HubDumbbellCertsB

/-!
Symmetry closure (`D₄ × ℤ₂`) from the 549 certified canonical orbits to all
`3^8 = 6,561` degree vectors and the bilinear dumbbell crossing theorem
`dumbbell_crossing_nonneg` for arbitrary nonnegative arm weights `x, y : Fin 4 → ℝ`.
-/

noncomputable section
open Finset
namespace RC.Hub

/-! ### Part 1: Equivalence between `fiberCoeff` and `Finset.sum` over `Fin 256 × Fin 256` -/

def maskDeg (m1 m2 : ℕ) : List ℕ :=
  (List.range 8).map fun e => ((m1 >>> e) &&& 1) + ((m2 >>> e) &&& 1)

def prodMask (v : Fin 8 → ℝ) (m : ℕ) : ℝ :=
  ∏ e : Fin 8, if (m >>> e.val) &&& 1 = 1 then v e else 1

def prodDeg (v : Fin 8 → ℝ) (d : List ℕ) : ℝ :=
  ∏ e : Fin 8, v e ^ (d[e.val]?.getD 0)

lemma bit_zero_or_one (m e : ℕ) : (m >>> e) &&& 1 = 0 ∨ (m >>> e) &&& 1 = 1 := by
  have := Nat.and_one_is_mod (m >>> e); omega

lemma prodMask_mul (v : Fin 8 → ℝ) (m1 m2 : ℕ) :
    prodMask v m1 * prodMask v m2 = prodDeg v (maskDeg m1 m2) := by
  unfold prodMask prodDeg maskDeg
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  have he : e.val < 8 := e.isLt
  simp only [List.getElem?_map, List.getElem?_range he, Option.map_some, Option.getD_some]
  rcases bit_zero_or_one m1 e.val with h1 | h1 <;>
    rcases bit_zero_or_one m2 e.val with h2 | h2 <;>
    simp [h1, h2, pow_two]

lemma nat_eq_of_bits {a b : ℕ} (ha : a < 256) (hb : b < 256)
    (h : ∀ e < 8, (a >>> e) &&& 1 = (b >>> e) &&& 1) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro e
  by_cases he : e < 8
  · have := h e he
    simp only [Nat.testBit, Nat.and_one_is_mod] at this ⊢
    omega
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))]

private def goPairs (idx : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs =>
    let rest := goPairs (idx + 1) xs
    let bit := 1 <<< idx
    if x == 0 then rest
    else if x == 2 then rest.map fun (m1, m2) => (m1 ||| bit, m2 ||| bit)
    else (rest.map fun (m1, m2) => (m1 ||| bit, m2)) ++
         (rest.map fun (m1, m2) => (m1, m2 ||| bit))

private lemma degPairsAux_eq_goPairs (d : List ℕ) : degPairsAux d = goPairs 0 d := by
  unfold degPairsAux
  suffices ∀ idx xs, degPairsAux.go idx xs = goPairs idx xs from this 0 d
  intro idx xs
  induction xs generalizing idx with
  | nil => rfl
  | cons x xs ih =>
    simp only [degPairsAux.go, goPairs, ih]

private lemma goPairs_mem_bounds {idx : ℕ} {xs : List ℕ} {m1 m2 : ℕ}
    (hm : (m1, m2) ∈ goPairs idx xs) :
    (∀ e, e < idx ∨ idx + xs.length ≤ e → m1.testBit e = false ∧ m2.testBit e = false) ∧
    (∀ k (hk : k < xs.length),
      (if m1.testBit (idx + k) then 1 else 0) + (if m2.testBit (idx + k) then 1 else 0) =
        if xs[k] = 0 then 0 else if xs[k] = 2 then 2 else 1) := by
  induction xs generalizing idx m1 m2 with
  | nil =>
    simp only [goPairs, List.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨fun _ _ => by simp, fun k hk => by simp at hk⟩
  | cons x xs ih =>
    simp only [goPairs] at hm
    have hbit : ∀ e, (1 <<< idx).testBit e = decide (e = idx) := by
      intro e; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [eq_comm]
    split at hm
    · rename_i hx0
      have hx0' : x = 0 := beq_iff_eq.mp hx0
      obtain ⟨h1, h2⟩ := ih hm
      refine ⟨fun e he => h1 e (by simp only [List.length_cons] at he; omega), fun k hk => ?_⟩
      cases k with
      | zero =>
        obtain ⟨hb1, hb2⟩ := h1 idx (Or.inl (by omega))
        simp [hx0', hb1, hb2]
      | succ k' =>
        have hk' : k' < xs.length := by simp only [List.length_cons] at hk; omega
        have := h2 k' hk'
        simpa only [show idx + (k' + 1) = (idx + 1) + k' by omega, List.getElem_cons_succ] using this
    · split at hm
      · rename_i hx0 hx2
        have hx2' : x = 2 := beq_iff_eq.mp hx2
        rw [List.mem_map] at hm
        obtain ⟨⟨a1, a2⟩, ha, heq⟩ := hm
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        obtain ⟨h1, h2⟩ := ih ha
        refine ⟨fun e he => ?_, fun k hk => ?_⟩
        · have he' : e < idx + 1 ∨ (idx + 1) + xs.length ≤ e := by simp only [List.length_cons] at he; omega
          have hne : e ≠ idx := by simp only [List.length_cons] at he; omega
          obtain ⟨hb1, hb2⟩ := h1 e he'
          simp [Nat.testBit_or, hbit, hb1, hb2, hne]
        · cases k with
          | zero => simp [hx2', Nat.testBit_or, hbit]
          | succ k' =>
            have hk' : k' < xs.length := by simp only [List.length_cons] at hk; omega
            have hne : idx + (k' + 1) ≠ idx := by omega
            have := h2 k' hk'
            simpa only [Nat.testBit_or, hbit, hne, decide_false, Bool.or_false,
              show idx + (k' + 1) = (idx + 1) + k' by omega, List.getElem_cons_succ] using this
      · rename_i hx0 hx2
        have hx0' : x ≠ 0 := fun h => hx0 (beq_iff_eq.mpr h)
        have hx2' : x ≠ 2 := fun h => hx2 (beq_iff_eq.mpr h)
        rw [List.mem_append, List.mem_map, List.mem_map] at hm
        rcases hm with ⟨⟨a1, a2⟩, ha, heq⟩ | ⟨⟨a1, a2⟩, ha, heq⟩ <;>
        · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
          obtain ⟨h1, h2⟩ := ih ha
          refine ⟨fun e he => ?_, fun k hk => ?_⟩
          · have he' : e < idx + 1 ∨ (idx + 1) + xs.length ≤ e := by simp only [List.length_cons] at he; omega
            have hne : e ≠ idx := by simp only [List.length_cons] at he; omega
            obtain ⟨hb1, hb2⟩ := h1 e he'
            simp [Nat.testBit_or, hbit, hb1, hb2, hne]
          · cases k with
            | zero =>
              obtain ⟨hb1, hb2⟩ := h1 idx (Or.inl (by omega))
              simp [hx0', hx2', Nat.testBit_or, hbit, hb1, hb2]
            | succ k' =>
              have hk' : k' < xs.length := by simp only [List.length_cons] at hk; omega
              have hne : idx + (k' + 1) ≠ idx := by omega
              have := h2 k' hk'
              simpa only [Nat.testBit_or, hbit, hne, decide_false, Bool.or_false,
                show idx + (k' + 1) = (idx + 1) + k' by omega, List.getElem_cons_succ] using this

private lemma goPairs_nodup (idx : ℕ) (xs : List ℕ) : (goPairs idx xs).Nodup := by
  induction xs generalizing idx with
  | nil => simp [goPairs]
  | cons x xs ih =>
    simp only [goPairs]
    have hbit : ∀ e, (1 <<< idx).testBit e = decide (e = idx) := by
      intro e; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [eq_comm]
    have hinj1 : ∀ a b : ℕ, a.testBit idx = false → b.testBit idx = false →
        (a ||| (1 <<< idx)) = (b ||| (1 <<< idx)) → a = b := by
      intro a b ha hb heq
      apply Nat.eq_of_testBit_eq; intro e
      by_cases he : e = idx
      · rw [he, ha, hb]
      · have h := congrArg (fun n => n.testBit e) heq
        simpa [Nat.testBit_or, hbit, he] using h
    split
    · exact ih (idx + 1)
    · split
      · refine List.Nodup.map_on (fun p hp q hq heq => ?_) (ih (idx + 1))
        simp only [Prod.mk.injEq] at heq
        have hp0 := (goPairs_mem_bounds hp).1 idx (Or.inl (by omega))
        have hq0 := (goPairs_mem_bounds hq).1 idx (Or.inl (by omega))
        exact Prod.ext (hinj1 _ _ hp0.1 hq0.1 heq.1) (hinj1 _ _ hp0.2 hq0.2 heq.2)
      · rw [List.nodup_append]
        refine ⟨?_, ?_, ?_⟩
        · refine List.Nodup.map_on (fun p hp q hq heq => ?_) (ih (idx + 1))
          simp only [Prod.mk.injEq] at heq
          have hp0 := (goPairs_mem_bounds hp).1 idx (Or.inl (by omega))
          have hq0 := (goPairs_mem_bounds hq).1 idx (Or.inl (by omega))
          exact Prod.ext (hinj1 _ _ hp0.1 hq0.1 heq.1) heq.2
        · refine List.Nodup.map_on (fun p hp q hq heq => ?_) (ih (idx + 1))
          simp only [Prod.mk.injEq] at heq
          have hp0 := (goPairs_mem_bounds hp).1 idx (Or.inl (by omega))
          have hq0 := (goPairs_mem_bounds hq).1 idx (Or.inl (by omega))
          exact Prod.ext heq.1 (hinj1 _ _ hp0.2 hq0.2 heq.2)
        · intro p hp q hq heq
          rw [List.mem_map] at hp hq
          obtain ⟨a, ha, rfl⟩ := hp; obtain ⟨b, hb, rfl⟩ := hq
          simp only [Prod.mk.injEq] at heq
          have h1 := congrArg (fun n => n.testBit idx) heq.1
          have hb0 := (goPairs_mem_bounds hb).1 idx (Or.inl (by omega))
          simp [Nat.testBit_or, hbit, hb0.1] at h1

private lemma goPairs_complete (idx : ℕ) (xs : List ℕ) (hxs : ∀ x ∈ xs, x ≤ 2)
    (m1 m2 : ℕ)
    (hout : ∀ e, e < idx ∨ idx + xs.length ≤ e → m1.testBit e = false ∧ m2.testBit e = false)
    (hin : ∀ k (hk : k < xs.length),
      (if m1.testBit (idx + k) then 1 else 0) + (if m2.testBit (idx + k) then 1 else 0) = xs[k]) :
    (m1, m2) ∈ goPairs idx xs := by
  induction xs generalizing idx m1 m2 with
  | nil =>
    simp only [goPairs, List.mem_singleton, Prod.mk.injEq]
    have h0 : ∀ n : ℕ, (∀ e, n.testBit e = false) → n = 0 := fun n hn =>
      Nat.eq_of_testBit_eq fun e => by simp [hn e]
    exact ⟨h0 m1 fun e => (hout e (by omega)).1, h0 m2 fun e => (hout e (by omega)).2⟩
  | cons x xs ih =>
    have hx : x ≤ 2 := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ y ∈ xs, y ≤ 2 := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    have hbit : ∀ e, (1 <<< idx).testBit e = decide (e = idx) := by
      intro e; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [eq_comm]
    have h0 := hin 0 (by simp)
    simp only [add_zero, List.getElem_cons_zero] at h0
    let a1 := m1 &&& ~~~(1 <<< idx)  -- wait: avoid bitwise complement on Nat; clear bit via subtraction!
    let c1 := if m1.testBit idx then m1 - (1 <<< idx) else m1
    let c2 := if m2.testBit idx then m2 - (1 <<< idx) else m2
    have hsub : ∀ n : ℕ, n.testBit idx = true →
        (n - (1 <<< idx)) ||| (1 <<< idx) = n ∧
        (n - (1 <<< idx)).testBit idx = false ∧
        ∀ e, e ≠ idx → (n - (1 <<< idx)).testBit e = n.testBit e := by
      intro n hn
      have hge : 1 <<< idx ≤ n := by
        rw [Nat.shiftLeft_eq, one_mul]
        by_contra hlt; push Not at hlt
        rw [Nat.testBit_lt_two_pow hlt] at hn; simp at hn
      have hdisj : ∀ e, ((n - (1 <<< idx)).testBit e && (1 <<< idx).testBit e) = false := by
        -- Prove via Nat.testBit_eq_false / binary decomposition: n = (n - 2^idx) + 2^idx
        -- Actually simpler: n = (n / 2^(idx+1)) * 2^(idx+1) + 2^idx + (n % 2^idx)!
        intro e
        by_cases he : e = idx
        · subst he
          simp only [hbit, decide_true, Bool.and_true]
          have hdiv : n / 2 ^ e % 2 = 1 := by simpa [Nat.testBit, Nat.and_one_is_mod] using hn
          have h2 : (n - 2 ^ e) / 2 ^ e = n / 2 ^ e - 1 := by
            have h2p : 0 < 2 ^ e := Nat.two_pow_pos e
            rw [Nat.sub_div_of_dvd (dvd_refl _), Nat.div_self h2p]
          have h1 : 1 <<< e = 2 ^ e := by rw [Nat.shiftLeft_eq, one_mul]
          rw [h1, Nat.testBit, Nat.shiftRight_eq_div_pow, h2, Nat.and_one_is_mod]
          omega
        · simp [hbit, he]
      have hadd : (n - (1 <<< idx)) + (1 <<< idx) = n := Nat.sub_add_cancel hge
      have hor_eq : (n - (1 <<< idx)) ||| (1 <<< idx) = n := by
        rw [← hadd]
        exact Nat.or_eq_add_of_and_eq_zero (Nat.eq_of_testBit_eq fun e => by
          rw [Nat.testBit_and, Nat.zero_testBit]; exact hdisj e)
      refine ⟨hor_eq, ?_, fun e he => ?_⟩
      · have := hdisj idx; simpa [hbit] using this
      · have := congrArg (fun k => k.testBit e) hor_eq
        simpa [Nat.testBit_or, hbit, he] using this
    have hc1_out : ∀ e, e < idx + 1 ∨ (idx + 1) + xs.length ≤ e → c1.testBit e = false := by
      intro e he
      by_cases h1 : m1.testBit idx = true
      · simp only [c1, h1, ↓reduceIte]
        by_cases heq : e = idx
        · rw [heq]; exact (hsub m1 h1).2.1
        · rw [(hsub m1 h1).2.2 e heq]
          exact (hout e (by simp only [List.length_cons] at he; omega)).1
      · simp only [c1, h1, ↓reduceIte]
        by_cases heq : e = idx
        · rw [heq]; cases h : m1.testBit idx <;> simp_all
        · exact (hout e (by simp only [List.length_cons] at he; omega)).1
    have hc2_out : ∀ e, e < idx + 1 ∨ (idx + 1) + xs.length ≤ e → c2.testBit e = false := by
      intro e he
      by_cases h2 : m2.testBit idx = true
      · simp only [c2, h2, ↓reduceIte]
        by_cases heq : e = idx
        · rw [heq]; exact (hsub m2 h2).2.1
        · rw [(hsub m2 h2).2.2 e heq]
          exact (hout e (by simp only [List.length_cons] at he; omega)).2
      · simp only [c2, h2, ↓reduceIte]
        by_cases heq : e = idx
        · rw [heq]; cases h : m2.testBit idx <;> simp_all
        · exact (hout e (by simp only [List.length_cons] at he; omega)).2
    have hrec : (c1, c2) ∈ goPairs (idx + 1) xs := by
      apply ih hxs' c1 c2 (fun e he => ⟨hc1_out e he, hc2_out e he⟩)
      intro k hk
      have hne : (idx + 1) + k ≠ idx := by omega
      have hc1k : c1.testBit ((idx + 1) + k) = m1.testBit (idx + (k + 1)) := by
        rw [show (idx + 1) + k = idx + (k + 1) by omega]
        by_cases h1 : m1.testBit idx = true
        · simp only [c1, h1, ↓reduceIte]; exact (hsub m1 h1).2.2 _ (by omega)
        · simp only [c1, h1, ↓reduceIte]
      have hc2k : c2.testBit ((idx + 1) + k) = m2.testBit (idx + (k + 1)) := by
        rw [show (idx + 1) + k = idx + (k + 1) by omega]
        by_cases h2 : m2.testBit idx = true
        · simp only [c2, h2, ↓reduceIte]; exact (hsub m2 h2).2.2 _ (by omega)
        · simp only [c2, h2, ↓reduceIte]
      rw [hc1k, hc2k]
      simpa only [List.getElem_cons_succ] using hin (k + 1) (by simp; omega)
    simp only [goPairs]
    cases hb1 : m1.testBit idx <;> cases hb2 : m2.testBit idx
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h0
      have hx0 : x = 0 := by omega
      simp only [hx0, beq_self_eq_true, ↓reduceIte]
      simpa only [c1, c2, hb1, hb2, Bool.false_eq_true, ↓reduceIte] using hrec
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h0
      have hx1 : x = 1 := by omega
      simp only [hx1, show (1 == 0) = false by decide, show (1 == 2) = false by decide,
        Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map]
      right; refine ⟨(c1, c2), hrec, Prod.ext ?_ ?_⟩
      · simp [c1, hb1]
      · simp only [c2, hb2, ↓reduceIte]; exact (hsub m2 hb2).1
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h0
      have hx1 : x = 1 := by omega
      simp only [hx1, show (1 == 0) = false by decide, show (1 == 2) = false by decide,
        Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map]
      left; refine ⟨(c1, c2), hrec, Prod.ext ?_ ?_⟩
      · simp only [c1, hb1, ↓reduceIte]; exact (hsub m1 hb1).1
      · simp [c2, hb2]
    · simp only [hb1, hb2, ↓reduceIte] at h0
      have hx2 : x = 2 := by omega
      simp only [hx2, show (2 == 0) = false by decide, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte, List.mem_map]
      refine ⟨(c1, c2), hrec, Prod.ext ?_ ?_⟩
      · simp only [c1, hb1, ↓reduceIte]; exact (hsub m1 hb1).1
      · simp only [c2, hb2, ↓reduceIte]; exact (hsub m2 hb2).1

lemma fiberCoeff_eq_sum (d : List ℕ) (hlen : d.length = 8) (hb : ∀ x ∈ d, x ≤ 2)
    (q : ℝ) (z : ℕ → ℝ) :
    fiberCoeff d q z =
      ∑ p ∈ (univ : Finset (Fin 256 × Fin 256)).filter (fun p => maskDeg p.1.val p.2.val = d),
        phi (opLaw0 p.1.val q z) (opLaw1 p.2.val q z) := by
  have hfold : ∀ (L : List (ℕ × ℕ)) (f : ℕ × ℕ → ℝ),
      L.foldr (fun p acc => acc + f p) 0 = (L.map f).sum := by
    intro L f; induction L with
    | nil => simp
    | cons a L ih => simp [ih, add_comm]
  unfold fiberCoeff
  rw [hfold, degPairsAux_eq_goPairs]
  have hnd := goPairs_nodup 0 d
  have hlt256 : ∀ n : ℕ, (∀ e, 8 ≤ e → n.testBit e = false) → n < 256 := by
    intro n hn
    by_contra hge; push Not at hge
    have hlog : 8 ≤ Nat.log 2 n := by
      have := Nat.log_mono_right (b := 2) hge
      simpa using this
    have hbit := Nat.testBit_log_two (show n ≠ 0 by omega)
    rw [hn _ hlog] at hbit; simp at hbit
  have hmem_bit : ∀ (n e : ℕ), ((n >>> e) &&& 1) = if n.testBit e then 1 else 0 := by
    intro n e; unfold Nat.testBit; cases h : ((n >>> e) &&& 1 == 1) <;>
    · have := bit_zero_or_one n e; simp_all
  have htoFin : ∀ p ∈ goPairs 0 d, p.1 < 256 ∧ p.2 < 256 ∧ maskDeg p.1 p.2 = d := by
    intro ⟨m1, m2⟩ hm
    obtain ⟨h1, h2⟩ := goPairs_mem_bounds hm
    refine ⟨hlt256 m1 fun e he => (h1 e (Or.inr (by omega))).1,
            hlt256 m2 fun e he => (h1 e (Or.inr (by omega))).2, ?_⟩
    apply List.ext_getElem (by simp [maskDeg, hlen])
    intro k hk1 hk2
    simp only [maskDeg, List.getElem_map, List.getElem_range]
    rw [hmem_bit, hmem_bit]
    have hxk : d[k] ≤ 2 := hb _ (List.getElem_mem hk2)
    have := h2 k hk2
    simp only [zero_add] at this
    rw [this]; omega
  let L' : List (Fin 256 × Fin 256) :=
    (goPairs 0 d).pmap (fun p hp => (⟨p.1, hp.1⟩, ⟨p.2, hp.2.1⟩)) htoFin
  have hL'_nd : L'.Nodup := by
    refine List.Nodup.pmap (fun a ha b hb h => ?_) hnd
    cases a; cases b; simp only [Prod.mk.injEq, Fin.mk.injEq] at h; exact Prod.ext h.1 h.2
  have hmap : ((goPairs 0 d).map fun p => phi (opLaw0 p.1 q z) (opLaw1 p.2 q z)) =
      L'.map (fun p => phi (opLaw0 p.1.val q z) (opLaw1 p.2.val q z)) := by
    unfold L'; rw [List.map_pmap]; exact (List.pmap_eq_map _ _ _ _).symm
  rw [hmap, ← List.sum_toFinset _ hL'_nd]
  refine sum_congr ?_ fun _ _ => rfl
  ext ⟨a, b⟩
  simp only [L', List.mem_toFinset, List.mem_pmap, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, heq⟩
    have := (htoFin p hp).2.2
    cases heq; exact this
  · intro hmd
    refine ⟨(a.val, b.val), ?_, rfl⟩
    apply goPairs_complete 0 d hb a.val b.val
    · intro e he
      have he8 : 8 ≤ e := by omega
      exact ⟨Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) he8)),
             Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) he8))⟩
    · intro k hk
      have hk8 : k < 8 := by omega
      have hget := congrArg (fun l => l[k]?) hmd
      simp only [maskDeg, List.getElem?_map, List.getElem?_range hk8, Option.map_some,
        List.getElem?_eq_getElem hk, Option.some.injEq] at hget
      simpa only [zero_add, ← hmem_bit] using hget

/-! ### Part 2: Four symmetry involutions (`swapUV`, `sw23`, `sw01`, `swPairs`) -/

def swapUVMask (m : ℕ) : ℕ :=
  ((m &&& 15) <<< 4) ||| ((m >>> 4) &&& 15)

def rot4_1 (m : ℕ) : ℕ :=
  (m &&& 3) ||| (((m >>> 2) &&& 1) <<< 3) ||| (((m >>> 3) &&& 1) <<< 2)

def rot4_2 (m : ℕ) : ℕ :=
  ((m &&& 1) <<< 1) ||| ((m >>> 1) &&& 1) ||| (m &&& 12)

def rot4_4 (m : ℕ) : ℕ :=
  ((m &&& 3) <<< 2) ||| ((m >>> 2) &&& 3)

def lift8 (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  f (m &&& 15) ||| (f ((m >>> 4) &&& 15) <<< 4)

def swapUVDeg (d : List ℕ) : List ℕ :=
  [d[4]?.getD 0, d[5]?.getD 0, d[6]?.getD 0, d[7]?.getD 0,
   d[0]?.getD 0, d[1]?.getD 0, d[2]?.getD 0, d[3]?.getD 0]

def rotDeg1 (d : List ℕ) : List ℕ :=
  [d[0]?.getD 0, d[1]?.getD 0, d[3]?.getD 0, d[2]?.getD 0,
   d[4]?.getD 0, d[5]?.getD 0, d[7]?.getD 0, d[6]?.getD 0]

def rotDeg2 (d : List ℕ) : List ℕ :=
  [d[1]?.getD 0, d[0]?.getD 0, d[2]?.getD 0, d[3]?.getD 0,
   d[5]?.getD 0, d[4]?.getD 0, d[6]?.getD 0, d[7]?.getD 0]

def rotDeg4 (d : List ℕ) : List ℕ :=
  [d[2]?.getD 0, d[3]?.getD 0, d[0]?.getD 0, d[1]?.getD 0,
   d[6]?.getD 0, d[7]?.getD 0, d[4]?.getD 0, d[5]?.getD 0]

lemma phi_turn (x y : Law) : phi x.turn y.turn = phi x y := by
  unfold phi Law.turn; ring

lemma scale_turn (r : ℝ) (x : Law) : (x.scale r).turn = x.turn.scale r := rfl

lemma book_rot1 (m : ℕ) (hm : m < 16) (q : ℝ) (z : ℕ → ℝ) :
    book q (permute (getPerm 1) z) m = book q z (rot4_1 m) := by
  interval_cases m <;>
    (apply law_ext; all_goals (simp [book, rot4_1, w00, w03, w05, w06, w07, w09, w10, w11, w12, w13, w14, w15,
      permute, getPerm, perms, turn]; try ring))

lemma book_rot2 (m : ℕ) (hm : m < 16) (q : ℝ) (z : ℕ → ℝ) :
    book q (permute (getPerm 2) z) m = book q z (rot4_2 m) := by
  interval_cases m <;>
    (apply law_ext; all_goals (simp [book, rot4_2, w00, w03, w05, w06, w07, w09, w10, w11, w12, w13, w14, w15,
      permute, getPerm, perms, turn]; try ring))

lemma book_rot4 (m : ℕ) (hm : m < 16) (q : ℝ) (z : ℕ → ℝ) :
    book q (permute (getPerm 4) z) m = (book q z (rot4_4 m)).turn := by
  interval_cases m <;>
    (apply law_ext; all_goals (simp [book, rot4_4, Law.turn, w00, w03, w05, w06, w07, w09, w10, w11, w12, w13, w14, w15,
      permute, getPerm, perms, turn]; try ring))

lemma disj_rot1 (q : ℝ) (z : ℕ → ℝ) :
    w03_12 q (permute (getPerm 1) z) = w03_12 q z ∧
    w05_10 q (permute (getPerm 1) z) = w06_09 q z ∧
    w06_09 q (permute (getPerm 1) z) = w05_10 q z := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply law_ext; all_goals (simp [w03_12, w05_10, w06_09, permute, getPerm, perms, turn]; try ring))

lemma disj_rot2 (q : ℝ) (z : ℕ → ℝ) :
    w03_12 q (permute (getPerm 2) z) = w03_12 q z ∧
    w05_10 q (permute (getPerm 2) z) = w06_09 q z ∧
    w06_09 q (permute (getPerm 2) z) = w05_10 q z := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply law_ext; all_goals (simp [w03_12, w05_10, w06_09, permute, getPerm, perms, turn]; try ring))

lemma disj_rot4 (q : ℝ) (z : ℕ → ℝ) :
    w03_12 q (permute (getPerm 4) z) = (w03_12 q z).turn ∧
    w05_10 q (permute (getPerm 4) z) = (w05_10 q z).turn ∧
    w06_09 q (permute (getPerm 4) z) = (w06_09 q z).turn := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply law_ext; all_goals (simp [Law.turn, w03_12, w05_10, w06_09, permute, getPerm, perms, turn]; try ring))

lemma opLaw1_swapUV (m : ℕ) (hm : m < 256) (q : ℝ) (z : ℕ → ℝ) :
    opLaw1 (swapUVMask m) q z = opLaw1 m q z := by
  have h : ∀ k ∈ List.range 256,
      let mu := k &&& 15; let mv := (k >>> 4) &&& 15
      let k' := swapUVMask k
      let mu' := k' &&& 15; let mv' := (k' >>> 4) &&& 15
      (mu' ||| mv' = mu ||| mv) ∧ (popcount4 (mu' &&& mv') = popcount4 (mu &&& mv)) := by
    decide +kernel
  obtain ⟨h1, h2⟩ := h m (List.mem_range.mpr hm)
  unfold opLaw1; dsimp only at h1 h2 ⊢; rw [h1, h2]

lemma opLaw0_swapUV (m : ℕ) (hm : m < 256) (q : ℝ) (z : ℕ → ℝ) :
    opLaw0 (swapUVMask m) q z = opLaw0 m q z := by
  have h : ∀ k ∈ List.range 256,
      let mu := k &&& 15; let mv := (k >>> 4) &&& 15
      let k' := swapUVMask k
      k' &&& 15 = mv ∧ (k' >>> 4) &&& 15 = mu := by decide +kernel
  obtain ⟨h1, h2⟩ := h m (List.mem_range.mpr hm)
  unfold opLaw0; dsimp only at h1 h2 ⊢; rw [h1, h2]
  have hor : ((m >>> 4) &&& 15) ||| (m &&& 15) = (m &&& 15) ||| ((m >>> 4) &&& 15) := Nat.or_comm _ _
  have hand : ((m >>> 4) &&& 15) &&& (m &&& 15) = (m &&& 15) &&& ((m >>> 4) &&& 15) := Nat.and_comm _ _
  rw [hor, hand]
  by_cases hi : popcount4 ((m &&& 15) &&& ((m >>> 4) &&& 15)) > 0
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    by_cases hmu : popcount4 (m &&& 15) ≤ 1 <;> by_cases hmv : popcount4 ((m >>> 4) &&& 15) ≤ 1
    · simp only [hmu, hmv, ↓reduceIte]
      have h0 : ∀ a < 16, popcount4 a ≤ 1 → book q z a = w00 q z := by
        intro a ha hp; interval_cases a <;> simp [popcount4, book] at hp ⊢
      have hm1 : m &&& 15 < 16 := Nat.and_lt_two_pow m (by decide : 15 < 2 ^ 4)
      have hm2 : (m >>> 4) &&& 15 < 16 := Nat.and_lt_two_pow _ (by decide : 15 < 2 ^ 4)
      rw [h0 _ hm1 hmu, h0 _ hm2 hmv]
    · simp [hmu, hmv]
    · simp [hmu, hmv]
    · simp only [hmu, hmv, ↓reduceIte]
      by_cases h312 : (m &&& 15 = 3 ∧ (m >>> 4) &&& 15 = 12) ∨ (m &&& 15 = 12 ∧ (m >>> 4) &&& 15 = 3)
      · have h312' : ((m >>> 4) &&& 15 = 3 ∧ m &&& 15 = 12) ∨ ((m >>> 4) &&& 15 = 12 ∧ m &&& 15 = 3) := by tauto
        simp [h312, h312']
      · have h312' : ¬(((m >>> 4) &&& 15 = 3 ∧ m &&& 15 = 12) ∨ ((m >>> 4) &&& 15 = 12 ∧ m &&& 15 = 3)) := by tauto
        simp only [h312, h312', ↓reduceIte]
        by_cases h510 : (m &&& 15 = 5 ∧ (m >>> 4) &&& 15 = 10) ∨ (m &&& 15 = 10 ∧ (m >>> 4) &&& 15 = 5)
        · have h510' : ((m >>> 4) &&& 15 = 5 ∧ m &&& 15 = 10) ∨ ((m >>> 4) &&& 15 = 10 ∧ m &&& 15 = 5) := by tauto
          simp [h510, h510']
        · have h510' : ¬(((m >>> 4) &&& 15 = 5 ∧ m &&& 15 = 10) ∨ ((m >>> 4) &&& 15 = 10 ∧ m &&& 15 = 5)) := by tauto
          simp [h510, h510']

lemma opLaw1_rot (r : ℕ → ℕ) (pi : ℕ) (hbook : ∀ m < 16, ∀ q z, book q (permute (getPerm pi) z) m = book q z (r m))
    (hr : ∀ k ∈ List.range 256,
      let mu := k &&& 15; let mv := (k >>> 4) &&& 15
      let k' := lift8 r k; let mu' := k' &&& 15; let mv' := (k' >>> 4) &&& 15
      (mu ||| mv < 16) ∧ (mu' ||| mv' = r (mu ||| mv)) ∧ (popcount4 (mu' &&& mv') = popcount4 (mu &&& mv)))
    (m : ℕ) (hm : m < 256) (q : ℝ) (z : ℕ → ℝ) :
    opLaw1 m q (permute (getPerm pi) z) = opLaw1 (lift8 r m) q z := by
  obtain ⟨hlt, h1, h2⟩ := hr m (List.mem_range.mpr hm)
  unfold opLaw1; dsimp only at h1 h2 ⊢
  rw [hbook _ hlt, h1, h2]

lemma opLaw1_rot4 (m : ℕ) (hm : m < 256) (q : ℝ) (z : ℕ → ℝ) :
    opLaw1 m q (permute (getPerm 4) z) = (opLaw1 (lift8 rot4_4 m) q z).turn := by
  have hr : ∀ k ∈ List.range 256,
      let mu := k &&& 15; let mv := (k >>> 4) &&& 15
      let k' := lift8 rot4_4 k; let mu' := k' &&& 15; let mv' := (k' >>> 4) &&& 15
      (mu ||| mv < 16) ∧ (mu' ||| mv' = rot4_4 (mu ||| mv)) ∧ (popcount4 (mu' &&& mv') = popcount4 (mu &&& mv)) := by
    decide +kernel
  obtain ⟨hlt, h1, h2⟩ := hr m (List.mem_range.mpr hm)
  unfold opLaw1; dsimp only at h1 h2 ⊢
  rw [book_rot4 _ hlt, ← scale_turn, h1, h2]

lemma opLaw0_rot1 (m : ℕ) (hm : m < 256) (q : ℝ) (z : ℕ → ℝ) :
    opLaw0 m q (permute (getPerm 1) z) = opLaw0 (lift8 rot4_1 m) q z := by
  have hr : ∀ k ∈ List.range 256,
      let mu := k &&& 15; let mv := (k >>> 4) &&& 15
      let k' := lift8 rot4_1 k; let mu' := k' &&& 15; let mv' := (k' >>> 4) &&& 15
      mu < 16 ∧ mv < 16 ∧ (mu ||| mv) < 16 ∧
      mu' = rot4_1 mu ∧ mv' = rot4_1 mv ∧
      (mu' ||| mv' = rot4_1 (mu ||| mv)) ∧
      popcount4 mu' = popcount4 mu ∧ popcount4 mv' = popcount4 mv ∧
      popcount4 (mu' &&& mv') = popcount4 (mu &&& mv) ∧
      (((mu = 3 ∧ mv = 12) ∨ (mu = 12 ∧ mv = 3)) ↔ ((mu' = 3 ∧ mv' = 12) ∨ (mu' = 12 ∧ mv' = 3))) ∧
      (((mu = 5 ∧ mv = 10) ∨ (mu = 10 ∧ mv = 5)) ↔ ((mu' = 6 ∧ mv' = 9) ∨ (mu' = 9 ∧ mv' = 6))) ∧
      (((mu = 6 ∧ mv = 9) ∨ (mu = 9 ∧ mv = 6)) ↔ ((mu' = 5 ∧ mv' = 10) ∨ (mu' = 10 ∧ mv' = 5))) := by
    decide +kernel
  obtain ⟨hmu, hmv, hu, h1, h2, h3, h4, h5, h6, h312, h510, h609⟩ := hr m (List.mem_range.mpr hm)
  unfold opLaw0; dsimp only at h1 h2 h3 h4 h5 h6 h312 h510 h609 ⊢
  rw [h6, h4, h5]
  split_ifs with hi hp1 hp2 hc3 hc5
  · rw [book_rot1 _ hu, h3]
  · rw [book_rot1 _ hmv, h2]
  · rw [book_rot1 _ hmu, h1]
  · rw [if_pos (h312.mp hc3)]; exact (disj_rot1 q z).1
  · rw [if_neg (mt h312.mpr hc3)]
    have hc6' := h510.mp hc5
    have hnot5 : ¬((lift8 rot4_1 m &&& 15 = 5 ∧ (lift8 rot4_1 m >>> 4) &&& 15 = 10) ∨
        (lift8 rot4_1 m &&& 15 = 10 ∧ (lift8 rot4_1 m >>> 4) &&& 15 = 5)) := by omega
    rw [if_neg hnot5]; exact (disj_rot1 q z).2.1
  · rw [if_neg (mt h312.mpr hc3)]
    have hmust6 : (m &&& 15 = 6 ∧ (m >>> 4) &&& 15 = 9) ∨ (m &&& 15 = 9 ∧ (m >>> 4) &&& 15 = 6) := by
      have hdis : ∀ a ∈ List.range 16, ∀ b ∈ List.range 16,
          popcount4 (a &&& b) = 0 → ¬(popcount4 a ≤ 1) → ¬(popcount4 b ≤ 1) →
          ((a = 3 ∧ b = 12) ∨ (a = 12 ∧ b = 3)) ∨
          ((a = 5 ∧ b = 10) ∨ (a = 10 ∧ b = 5)) ∨
          ((a = 6 ∧ b = 9) ∨ (a = 9 ∧ b = 6)) := by decide +kernel
      have := hdis _ (List.mem_range.mpr hmu) _ (List.mem_range.mpr hmv) (by omega) hp1 hp2
      tauto
    rw [if_pos (h609.mp hmust6)]; exact (disj_rot1 q z).2.2

lemma opLaw0_rot2 (m : ℕ) (hm : m < 256) (q : ℝ) (z : ℕ → ℝ) :
    opLaw0 m q (permute (getPerm 2) z) = opLaw0 (lift8 rot4_2 m) q z := by
  have hr : ∀ k ∈ List.range 256,
      let mu := k &&& 15; let mv := (k >>> 4) &&& 15
      let k' := lift8 rot4_2 k; let mu' := k' &&& 15; let mv' := (k' >>> 4) &&& 15
      mu < 16 ∧ mv < 16 ∧ (mu ||| mv) < 16 ∧
      mu' = rot4_2 mu ∧ mv' = rot4_2 mv ∧
      (mu' ||| mv' = rot4_2 (mu ||| mv)) ∧
      popcount4 mu' = popcount4 mu ∧ popcount4 mv' = popcount4 mv ∧
      popcount4 (mu' &&& mv') = popcount4 (mu &&& mv) ∧
      (((mu = 3 ∧ mv = 12) ∨ (mu = 12 ∧ mv = 3)) ↔ ((mu' = 3 ∧ mv' = 12) ∨ (mu' = 12 ∧ mv' = 3))) ∧
      (((mu = 5 ∧ mv = 10) ∨ (mu = 10 ∧ mv = 5)) ↔ ((mu' = 6 ∧ mv' = 9) ∨ (mu' = 9 ∧ mv' = 6))) ∧
      (((mu = 6 ∧ mv = 9) ∨ (mu = 9 ∧ mv = 6)) ↔ ((mu' = 5 ∧ mv' = 10) ∨ (mu' = 10 ∧ mv' = 5))) := by
    decide +kernel
  obtain ⟨hmu, hmv, hu, h1, h2, h3, h4, h5, h6, h312, h510, h609⟩ := hr m (List.mem_range.mpr hm)
  unfold opLaw0; dsimp only at h1 h2 h3 h4 h5 h6 h312 h510 h609 ⊢
  rw [h6, h4, h5]
  split_ifs with hi hp1 hp2 hc3 hc5
  · rw [book_rot2 _ hu, h3]
  · rw [book_rot2 _ hmv, h2]
  · rw [book_rot2 _ hmu, h1]
  · rw [if_pos (h312.mp hc3)]; exact (disj_rot2 q z).1
  · rw [if_neg (mt h312.mpr hc3)]
    have hc6' := h510.mp hc5
    have hnot5 : ¬((lift8 rot4_2 m &&& 15 = 5 ∧ (lift8 rot4_2 m >>> 4) &&& 15 = 10) ∨
        (lift8 rot4_2 m &&& 15 = 10 ∧ (lift8 rot4_2 m >>> 4) &&& 15 = 5)) := by omega
    rw [if_neg hnot5]; exact (disj_rot2 q z).2.1
  · rw [if_neg (mt h312.mpr hc3)]
    have hmust6 : (m &&& 15 = 6 ∧ (m >>> 4) &&& 15 = 9) ∨ (m &&& 15 = 9 ∧ (m >>> 4) &&& 15 = 6) := by
      have hdis : ∀ a ∈ List.range 16, ∀ b ∈ List.range 16,
          popcount4 (a &&& b) = 0 → ¬(popcount4 a ≤ 1) → ¬(popcount4 b ≤ 1) →
          ((a = 3 ∧ b = 12) ∨ (a = 12 ∧ b = 3)) ∨
          ((a = 5 ∧ b = 10) ∨ (a = 10 ∧ b = 5)) ∨
          ((a = 6 ∧ b = 9) ∨ (a = 9 ∧ b = 6)) := by decide +kernel
      have := hdis _ (List.mem_range.mpr hmu) _ (List.mem_range.mpr hmv) (by omega) hp1 hp2
      tauto
    rw [if_pos (h609.mp hmust6)]; exact (disj_rot2 q z).2.2

lemma opLaw0_rot4 (m : ℕ) (hm : m < 256) (q : ℝ) (z : ℕ → ℝ) :
    opLaw0 m q (permute (getPerm 4) z) = (opLaw0 (lift8 rot4_4 m) q z).turn := by
  have hr : ∀ k ∈ List.range 256,
      let mu := k &&& 15; let mv := (k >>> 4) &&& 15
      let k' := lift8 rot4_4 k; let mu' := k' &&& 15; let mv' := (k' >>> 4) &&& 15
      mu < 16 ∧ mv < 16 ∧ (mu ||| mv) < 16 ∧
      mu' = rot4_4 mu ∧ mv' = rot4_4 mv ∧
      (mu' ||| mv' = rot4_4 (mu ||| mv)) ∧
      popcount4 mu' = popcount4 mu ∧ popcount4 mv' = popcount4 mv ∧
      popcount4 (mu' &&& mv') = popcount4 (mu &&& mv) ∧
      (((mu = 3 ∧ mv = 12) ∨ (mu = 12 ∧ mv = 3)) ↔ ((mu' = 3 ∧ mv' = 12) ∨ (mu' = 12 ∧ mv' = 3))) ∧
      (((mu = 5 ∧ mv = 10) ∨ (mu = 10 ∧ mv = 5)) ↔ ((mu' = 5 ∧ mv' = 10) ∨ (mu' = 10 ∧ mv' = 5))) := by
    decide +kernel
  obtain ⟨hmu, hmv, hu, h1, h2, h3, h4, h5, h6, h312, h510⟩ := hr m (List.mem_range.mpr hm)
  unfold opLaw0; dsimp only at h1 h2 h3 h4 h5 h6 h312 h510 ⊢
  rw [h6, h4, h5]
  split_ifs with hi hp1 hp2 hc3 hc5
  · rw [book_rot4 _ hu, ← scale_turn, h3]
  · rw [book_rot4 _ hmv, h2]
  · rw [book_rot4 _ hmu, h1]
  · rw [if_pos (h312.mp hc3)]; exact (disj_rot4 q z).1
  · rw [if_neg (mt h312.mpr hc3), if_pos (h510.mp hc5)]; exact (disj_rot4 q z).2.1
  · rw [if_neg (mt h312.mpr hc3), if_neg (mt h510.mpr hc5)]; exact (disj_rot4 q z).2.2

private lemma fiberCoeff_bij (fM : ℕ → ℕ) (fD : List ℕ → List ℕ) (q : ℝ) (z₁ z₂ : ℕ → ℝ)
    (hfM_lt : ∀ m < 256, fM m < 256)
    (hfM_inv : ∀ m < 256, fM (fM m) = m)
    (hfD_deg : ∀ m1 < 256, ∀ m2 < 256, maskDeg (fM m1) (fM m2) = fD (maskDeg m1 m2))
    (hfD_inv : ∀ d : List ℕ, d.length = 8 → fD (fD d) = d)
    (hphi : ∀ m1 < 256, ∀ m2 < 256,
      phi (opLaw0 m1 q z₁) (opLaw1 m2 q z₁) = phi (opLaw0 (fM m1) q z₂) (opLaw1 (fM m2) q z₂))
    (d : List ℕ) (hlen : d.length = 8) (hb : ∀ x ∈ d, x ≤ 2)
    (hflen : (fD d).length = 8) (hfb : ∀ x ∈ fD d, x ≤ 2) :
    fiberCoeff d q z₁ = fiberCoeff (fD d) q z₂ := by
  rw [fiberCoeff_eq_sum d hlen hb, fiberCoeff_eq_sum (fD d) hflen hfb]
  refine sum_bij (fun p _ => (⟨fM p.1.val, hfM_lt _ p.1.isLt⟩, ⟨fM p.2.val, hfM_lt _ p.2.isLt⟩))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rw [hfD_deg _ p.1.isLt _ p.2.isLt, hp]
  · intro p₁ _ p₂ _ heq
    simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
    have h1 := congrArg fM heq.1; rw [hfM_inv _ p₁.1.isLt, hfM_inv _ p₂.1.isLt] at h1
    have h2 := congrArg fM heq.2; rw [hfM_inv _ p₁.2.isLt, hfM_inv _ p₂.2.isLt] at h2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    refine ⟨(⟨fM r.1.val, hfM_lt _ r.1.isLt⟩, ⟨fM r.2.val, hfM_lt _ r.2.isLt⟩), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      rw [hfD_deg _ r.1.isLt _ r.2.isLt, hr, hfD_inv d hlen]
    · exact Prod.ext (Fin.ext (hfM_inv _ r.1.isLt)) (Fin.ext (hfM_inv _ r.2.isLt))
  · intro p _
    exact hphi _ p.1.isLt _ p.2.isLt

lemma fiberCoeff_nonneg_swapUV {q : ℝ} {z : ℕ → ℝ} {d : List ℕ}
    (hlen : d.length = 8) (hb : ∀ x ∈ d, x ≤ 2)
    (h : 0 ≤ fiberCoeff (swapUVDeg d) q z) : 0 ≤ fiberCoeff d q z := by
  have h1 : ∀ m ∈ List.range 256, swapUVMask m < 256 ∧ swapUVMask (swapUVMask m) = m := by decide +kernel
  have hdeg : ∀ m1 < 256, ∀ m2 < 256, maskDeg (swapUVMask m1) (swapUVMask m2) = swapUVDeg (maskDeg m1 m2) := by
    intro m1 hm1 m2 hm2
    have hb8 : ∀ k ∈ List.range 256, ∀ e ∈ List.range 8,
        ((swapUVMask k >>> e) &&& 1) = ((k >>> (if e < 4 then e + 4 else e - 4)) &&& 1) := by decide +kernel
    simp only [maskDeg, swapUVDeg, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    have hm1' := fun e he => hb8 m1 (List.mem_range.mpr hm1) e (List.mem_range.mpr he)
    have hm2' := fun e he => hb8 m2 (List.mem_range.mpr hm2) e (List.mem_range.mpr he)
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    simp [hm1', hm2']
  have hinv : ∀ l : List ℕ, l.length = 8 → swapUVDeg (swapUVDeg l) = l := by
    intro l hl; match l, hl with | [a,b,c,e,f,g,i,j], _ => rfl
  have hfb : ∀ x ∈ swapUVDeg d, x ≤ 2 := by
    match d, hlen with
    | [a,b,c,e,f,g,i,j], _ =>
      intro x hx; simp only [swapUVDeg, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact hb _ (by simp)
  rw [fiberCoeff_bij swapUVMask swapUVDeg q z z
    (fun m hm => (h1 m (List.mem_range.mpr hm)).1)
    (fun m hm => (h1 m (List.mem_range.mpr hm)).2)
    hdeg hinv
    (fun m1 hm1 m2 hm2 => by rw [opLaw0_swapUV m1 hm1, opLaw1_swapUV m2 hm2])
    d hlen hb (by simp [swapUVDeg]) hfb]
  exact h

lemma fiberCoeff_nonneg_rot1 {q : ℝ} {z : ℕ → ℝ} {d : List ℕ}
    (hlen : d.length = 8) (hb : ∀ x ∈ d, x ≤ 2)
    (h : ∀ z', Eligible q z' → 0 ≤ fiberCoeff (rotDeg1 d) q z')
    (H : Eligible q z) : 0 ≤ fiberCoeff d q z := by
  have h1 : ∀ m ∈ List.range 256, lift8 rot4_1 m < 256 ∧ lift8 rot4_1 (lift8 rot4_1 m) = m := by decide +kernel
  have hdeg : ∀ m1 < 256, ∀ m2 < 256, maskDeg (lift8 rot4_1 m1) (lift8 rot4_1 m2) = rotDeg1 (maskDeg m1 m2) := by
    intro m1 hm1 m2 hm2
    have hb8 : ∀ k ∈ List.range 256,
        ((lift8 rot4_1 k >>> 0) &&& 1 = (k >>> 0) &&& 1) ∧
        ((lift8 rot4_1 k >>> 1) &&& 1 = (k >>> 1) &&& 1) ∧
        ((lift8 rot4_1 k >>> 2) &&& 1 = (k >>> 3) &&& 1) ∧
        ((lift8 rot4_1 k >>> 3) &&& 1 = (k >>> 2) &&& 1) ∧
        ((lift8 rot4_1 k >>> 4) &&& 1 = (k >>> 4) &&& 1) ∧
        ((lift8 rot4_1 k >>> 5) &&& 1 = (k >>> 5) &&& 1) ∧
        ((lift8 rot4_1 k >>> 6) &&& 1 = (k >>> 7) &&& 1) ∧
        ((lift8 rot4_1 k >>> 7) &&& 1 = (k >>> 6) &&& 1) := by decide +kernel
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ := hb8 m1 (List.mem_range.mpr hm1)
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩ := hb8 m2 (List.mem_range.mpr hm2)
    simp [maskDeg, rotDeg1, List.range, List.range.loop, a0,a1,a2,a3,a4,a5,a6,a7, b0,b1,b2,b3,b4,b5,b6,b7]
  have hinv : ∀ l : List ℕ, l.length = 8 → rotDeg1 (rotDeg1 l) = l := by
    intro l hl; match l, hl with | [a,b,c,e,f,g,i,j], _ => rfl
  have hfb : ∀ x ∈ rotDeg1 d, x ≤ 2 := by
    match d, hlen with
    | [a,b,c,e,f,g,i,j], _ =>
      intro x hx; simp only [rotDeg1, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact hb _ (by simp)
  have hr1 : ∀ k ∈ List.range 256,
      let mu := k &&& 15; let mv := (k >>> 4) &&& 15
      let k' := lift8 rot4_1 k; let mu' := k' &&& 15; let mv' := (k' >>> 4) &&& 15
      (mu ||| mv < 16) ∧ (mu' ||| mv' = rot4_1 (mu ||| mv)) ∧ (popcount4 (mu' &&& mv') = popcount4 (mu &&& mv)) := by
    decide +kernel
  -- Use z' = permute (getPerm 1) z (since getPerm 1 is an involution!)
  have hself : ∀ m1 < 256, ∀ m2 < 256,
      phi (opLaw0 m1 q z) (opLaw1 m2 q z) =
      phi (opLaw0 (lift8 rot4_1 m1) q (permute (getPerm 1) z))
          (opLaw1 (lift8 rot4_1 m2) q (permute (getPerm 1) z)) := by
    intro m1 hm1 m2 hm2
    rw [opLaw0_rot1 _ (h1 m1 (List.mem_range.mpr hm1)).1,
        opLaw1_rot rot4_1 1 book_rot1 hr1 _ (h1 m2 (List.mem_range.mpr hm2)).1,
        (h1 m1 (List.mem_range.mpr hm1)).2, (h1 m2 (List.mem_range.mpr hm2)).2]
  rw [fiberCoeff_bij (lift8 rot4_1) rotDeg1 q z (permute (getPerm 1) z)
    (fun m hm => (h1 m (List.mem_range.mpr hm)).1)
    (fun m hm => (h1 m (List.mem_range.mpr hm)).2)
    hdeg hinv hself d hlen hb (by simp [rotDeg1]) hfb]
  exact h _ (H.rename (getPerm 1) (getPerm_mem 1))

lemma fiberCoeff_nonneg_rot2 {q : ℝ} {z : ℕ → ℝ} {d : List ℕ}
    (hlen : d.length = 8) (hb : ∀ x ∈ d, x ≤ 2)
    (h : ∀ z', Eligible q z' → 0 ≤ fiberCoeff (rotDeg2 d) q z')
    (H : Eligible q z) : 0 ≤ fiberCoeff d q z := by
  have h1 : ∀ m ∈ List.range 256, lift8 rot4_2 m < 256 ∧ lift8 rot4_2 (lift8 rot4_2 m) = m := by decide +kernel
  have hdeg : ∀ m1 < 256, ∀ m2 < 256, maskDeg (lift8 rot4_2 m1) (lift8 rot4_2 m2) = rotDeg2 (maskDeg m1 m2) := by
    intro m1 hm1 m2 hm2
    have hb8 : ∀ k ∈ List.range 256,
        ((lift8 rot4_2 k >>> 0) &&& 1 = (k >>> 1) &&& 1) ∧
        ((lift8 rot4_2 k >>> 1) &&& 1 = (k >>> 0) &&& 1) ∧
        ((lift8 rot4_2 k >>> 2) &&& 1 = (k >>> 2) &&& 1) ∧
        ((lift8 rot4_2 k >>> 3) &&& 1 = (k >>> 3) &&& 1) ∧
        ((lift8 rot4_2 k >>> 4) &&& 1 = (k >>> 5) &&& 1) ∧
        ((lift8 rot4_2 k >>> 5) &&& 1 = (k >>> 4) &&& 1) ∧
        ((lift8 rot4_2 k >>> 6) &&& 1 = (k >>> 6) &&& 1) ∧
        ((lift8 rot4_2 k >>> 7) &&& 1 = (k >>> 7) &&& 1) := by decide +kernel
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ := hb8 m1 (List.mem_range.mpr hm1)
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩ := hb8 m2 (List.mem_range.mpr hm2)
    simp [maskDeg, rotDeg2, List.range, List.range.loop, a0,a1,a2,a3,a4,a5,a6,a7, b0,b1,b2,b3,b4,b5,b6,b7]
  have hinv : ∀ l : List ℕ, l.length = 8 → rotDeg2 (rotDeg2 l) = l := by
    intro l hl; match l, hl with | [a,b,c,e,f,g,i,j], _ => rfl
  have hfb : ∀ x ∈ rotDeg2 d, x ≤ 2 := by
    match d, hlen with
    | [a,b,c,e,f,g,i,j], _ =>
      intro x hx; simp only [rotDeg2, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact hb _ (by simp)
  have hr2 : ∀ k ∈ List.range 256,
      let mu := k &&& 15; let mv := (k >>> 4) &&& 15
      let k' := lift8 rot4_2 k; let mu' := k' &&& 15; let mv' := (k' >>> 4) &&& 15
      (mu ||| mv < 16) ∧ (mu' ||| mv' = rot4_2 (mu ||| mv)) ∧ (popcount4 (mu' &&& mv') = popcount4 (mu &&& mv)) := by
    decide +kernel
  have hself : ∀ m1 < 256, ∀ m2 < 256,
      phi (opLaw0 m1 q z) (opLaw1 m2 q z) =
      phi (opLaw0 (lift8 rot4_2 m1) q (permute (getPerm 2) z))
          (opLaw1 (lift8 rot4_2 m2) q (permute (getPerm 2) z)) := by
    intro m1 hm1 m2 hm2
    rw [opLaw0_rot2 _ (h1 m1 (List.mem_range.mpr hm1)).1,
        opLaw1_rot rot4_2 2 book_rot2 hr2 _ (h1 m2 (List.mem_range.mpr hm2)).1,
        (h1 m1 (List.mem_range.mpr hm1)).2, (h1 m2 (List.mem_range.mpr hm2)).2]
  rw [fiberCoeff_bij (lift8 rot4_2) rotDeg2 q z (permute (getPerm 2) z)
    (fun m hm => (h1 m (List.mem_range.mpr hm)).1)
    (fun m hm => (h1 m (List.mem_range.mpr hm)).2)
    hdeg hinv hself d hlen hb (by simp [rotDeg2]) hfb]
  exact h _ (H.rename (getPerm 2) (getPerm_mem 2))

lemma fiberCoeff_nonneg_rot4 {q : ℝ} {z : ℕ → ℝ} {d : List ℕ}
    (hlen : d.length = 8) (hb : ∀ x ∈ d, x ≤ 2)
    (h : ∀ z', Eligible q z' → 0 ≤ fiberCoeff (rotDeg4 d) q z')
    (H : Eligible q z) : 0 ≤ fiberCoeff d q z := by
  have h1 : ∀ m ∈ List.range 256, lift8 rot4_4 m < 256 ∧ lift8 rot4_4 (lift8 rot4_4 m) = m := by decide +kernel
  have hdeg : ∀ m1 < 256, ∀ m2 < 256, maskDeg (lift8 rot4_4 m1) (lift8 rot4_4 m2) = rotDeg4 (maskDeg m1 m2) := by
    intro m1 hm1 m2 hm2
    have hb8 : ∀ k ∈ List.range 256,
        ((lift8 rot4_4 k >>> 0) &&& 1 = (k >>> 2) &&& 1) ∧
        ((lift8 rot4_4 k >>> 1) &&& 1 = (k >>> 3) &&& 1) ∧
        ((lift8 rot4_4 k >>> 2) &&& 1 = (k >>> 0) &&& 1) ∧
        ((lift8 rot4_4 k >>> 3) &&& 1 = (k >>> 1) &&& 1) ∧
        ((lift8 rot4_4 k >>> 4) &&& 1 = (k >>> 6) &&& 1) ∧
        ((lift8 rot4_4 k >>> 5) &&& 1 = (k >>> 7) &&& 1) ∧
        ((lift8 rot4_4 k >>> 6) &&& 1 = (k >>> 4) &&& 1) ∧
        ((lift8 rot4_4 k >>> 7) &&& 1 = (k >>> 5) &&& 1) := by decide +kernel
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ := hb8 m1 (List.mem_range.mpr hm1)
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩ := hb8 m2 (List.mem_range.mpr hm2)
    simp [maskDeg, rotDeg4, List.range, List.range.loop, a0,a1,a2,a3,a4,a5,a6,a7, b0,b1,b2,b3,b4,b5,b6,b7]
  have hinv : ∀ l : List ℕ, l.length = 8 → rotDeg4 (rotDeg4 l) = l := by
    intro l hl; match l, hl with | [a,b,c,e,f,g,i,j], _ => rfl
  have hfb : ∀ x ∈ rotDeg4 d, x ≤ 2 := by
    match d, hlen with
    | [a,b,c,e,f,g,i,j], _ =>
      intro x hx; simp only [rotDeg4, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact hb _ (by simp)
  have hself : ∀ m1 < 256, ∀ m2 < 256,
      phi (opLaw0 m1 q z) (opLaw1 m2 q z) =
      phi (opLaw0 (lift8 rot4_4 m1) q (permute (getPerm 4) z))
          (opLaw1 (lift8 rot4_4 m2) q (permute (getPerm 4) z)) := by
    intro m1 hm1 m2 hm2
    rw [opLaw0_rot4 _ (h1 m1 (List.mem_range.mpr hm1)).1,
        opLaw1_rot4 _ (h1 m2 (List.mem_range.mpr hm2)).1,
        phi_turn, (h1 m1 (List.mem_range.mpr hm1)).2, (h1 m2 (List.mem_range.mpr hm2)).2]
  rw [fiberCoeff_bij (lift8 rot4_4) rotDeg4 q z (permute (getPerm 4) z)
    (fun m hm => (h1 m (List.mem_range.mpr hm)).1)
    (fun m hm => (h1 m (List.mem_range.mpr hm)).2)
    hdeg hinv hself d hlen hb (by simp [rotDeg4]) hfb]
  exact h _ (H.rename (getPerm 4) (getPerm_mem 4))

/-! ### Part 3: All 6,561 degree vectors reduce to `allCanonOrbits` via the 4 involutions -/

def applyBits (b : ℕ) (d : List ℕ) : List ℕ :=
  let d1 := if b &&& 1 = 1 then rotDeg1 d else d
  let d2 := if (b >>> 1) &&& 1 = 1 then rotDeg2 d1 else d1
  let d3 := if (b >>> 2) &&& 1 = 1 then rotDeg4 d2 else d2
  if (b >>> 3) &&& 1 = 1 then swapUVDeg d3 else d3

set_option maxHeartbeats 12000000 in
lemma all_6561_covered :
    ∀ d0 ∈ List.range 3, ∀ d1 ∈ List.range 3, ∀ d2 ∈ List.range 3, ∀ d3 ∈ List.range 3,
    ∀ d4 ∈ List.range 3, ∀ d5 ∈ List.range 3, ∀ d6 ∈ List.range 3, ∀ d7 ∈ List.range 3,
      (List.range 16).any (fun b => allCanonOrbits.contains (applyBits b [d0,d1,d2,d3,d4,d5,d6,d7])) = true := by
  decide +kernel

theorem all_fiberCoeff_nonneg {q : ℝ} {z : ℕ → ℝ} (H : Eligible q z)
    (d : List ℕ) (hlen : d.length = 8) (hb : ∀ x ∈ d, x ≤ 2) :
    0 ≤ fiberCoeff d q z := by
  -- Helper: applying each bit preserves length=8 and entries≤2
  have hlen_step : ∀ (f : List ℕ → List ℕ),
      (∀ l, l.length = 8 → (f l).length = 8 ∧ ∀ x ∈ f l, x ∈ l) →
      ∀ l, l.length = 8 → (∀ x ∈ l, x ≤ 2) → (f l).length = 8 ∧ ∀ x ∈ f l, x ≤ 2 :=
    fun f hf l hl hbl => ⟨(hf l hl).1, fun x hx => hbl x ((hf l hl).2 x hx)⟩
  have hr1_p : ∀ l : List ℕ, l.length = 8 → (rotDeg1 l).length = 8 ∧ ∀ x ∈ rotDeg1 l, x ∈ l := by
    intro l hl; match l, hl with
    | [a,b,c,e,f,g,i,j], _ => refine ⟨rfl, fun x hx => ?_⟩; simp [rotDeg1] at hx ⊢; tauto
  have hr2_p : ∀ l : List ℕ, l.length = 8 → (rotDeg2 l).length = 8 ∧ ∀ x ∈ rotDeg2 l, x ∈ l := by
    intro l hl; match l, hl with
    | [a,b,c,e,f,g,i,j], _ => refine ⟨rfl, fun x hx => ?_⟩; simp [rotDeg2] at hx ⊢; tauto
  have hr4_p : ∀ l : List ℕ, l.length = 8 → (rotDeg4 l).length = 8 ∧ ∀ x ∈ rotDeg4 l, x ∈ l := by
    intro l hl; match l, hl with
    | [a,b,c,e,f,g,i,j], _ => refine ⟨rfl, fun x hx => ?_⟩; simp [rotDeg4] at hx ⊢; tauto
  have hsw_p : ∀ l : List ℕ, l.length = 8 → (swapUVDeg l).length = 8 ∧ ∀ x ∈ swapUVDeg l, x ∈ l := by
    intro l hl; match l, hl with
    | [a,b,c,e,f,g,i,j], _ => refine ⟨rfl, fun x hx => ?_⟩; simp [swapUVDeg] at hx ⊢; tauto
  have hmem_canon : ∃ b < 16, applyBits b d ∈ allCanonOrbits := by
    match d, hlen with
    | [d0,d1,d2,d3,d4,d5,d6,d7], _ =>
      have hlt : ∀ x ∈ [d0,d1,d2,d3,d4,d5,d6,d7], x ∈ List.range 3 := fun x hx =>
        List.mem_range.mpr (Nat.lt_succ_of_le (hb x hx))
      have ha := all_6561_covered
        d0 (hlt _ (by simp)) d1 (hlt _ (by simp)) d2 (hlt _ (by simp)) d3 (hlt _ (by simp))
        d4 (hlt _ (by simp)) d5 (hlt _ (by simp)) d6 (hlt _ (by simp)) d7 (hlt _ (by simp))
      rw [List.any_eq_true] at ha
      obtain ⟨b, hb_mem, hcont⟩ := ha
      exact ⟨b, List.mem_range.mp hb_mem, List.contains_iff_mem.mp hcont⟩
  obtain ⟨b, _, hcb⟩ := hmem_canon
  have hgoal : ∀ z', Eligible q z' → 0 ≤ fiberCoeff (applyBits b d) q z' :=
    fun z' H' => canonOrbit_nonneg H' _ hcb
  unfold applyBits at hgoal
  -- Peel off swapUV, then rot4, then rot2, then rot1!
  let d1 := if b &&& 1 = 1 then rotDeg1 d else d
  have hd1 : d1.length = 8 ∧ ∀ x ∈ d1, x ≤ 2 := by
    dsimp only [d1]; split_ifs
    · exact hlen_step _ hr1_p d hlen hb
    · exact ⟨hlen, hb⟩
  let d2 := if (b >>> 1) &&& 1 = 1 then rotDeg2 d1 else d1
  have hd2 : d2.length = 8 ∧ ∀ x ∈ d2, x ≤ 2 := by
    dsimp only [d2]; split_ifs
    · exact hlen_step _ hr2_p d1 hd1.1 hd1.2
    · exact hd1
  let d3 := if (b >>> 2) &&& 1 = 1 then rotDeg4 d2 else d2
  have hd3 : d3.length = 8 ∧ ∀ x ∈ d3, x ≤ 2 := by
    dsimp only [d3]; split_ifs
    · exact hlen_step _ hr4_p d2 hd2.1 hd2.2
    · exact hd2
  have h3 : ∀ z', Eligible q z' → 0 ≤ fiberCoeff d3 q z' := by
    intro z' H'
    by_cases hsw : (b >>> 3) &&& 1 = 1
    · have := hgoal z' H'; simp only [hsw, ↓reduceIte] at this
      exact fiberCoeff_nonneg_swapUV hd3.1 hd3.2 this
    · have := hgoal z' H'; simp only [hsw, ↓reduceIte] at this; exact this
  have h2 : ∀ z', Eligible q z' → 0 ≤ fiberCoeff d2 q z' := by
    intro z' H'
    by_cases h4 : (b >>> 2) &&& 1 = 1
    · exact fiberCoeff_nonneg_rot4 hd2.1 hd2.2 (fun z'' H'' => by
        simpa only [d3, h4, ↓reduceIte] using h3 z'' H'') H'
    · simpa only [d3, h4, ↓reduceIte] using h3 z' H'
  have h1 : ∀ z', Eligible q z' → 0 ≤ fiberCoeff d1 q z' := by
    intro z' H'
    by_cases h2' : (b >>> 1) &&& 1 = 1
    · exact fiberCoeff_nonneg_rot2 hd1.1 hd1.2 (fun z'' H'' => by
        simpa only [d2, h2', ↓reduceIte] using h2 z'' H'') H'
    · simpa only [d2, h2', ↓reduceIte] using h2 z' H'
  by_cases h1' : b &&& 1 = 1
  · exact fiberCoeff_nonneg_rot1 hlen hb (fun z'' H'' => by
      simpa only [d1, h1', ↓reduceIte] using h1 z'' H'') H
  · simpa only [d1, h1', ↓reduceIte] using h1 z H

/-! ### Part 4: Bilinear dumbbell crossing theorem `dumbbell_crossing_nonneg` -/

def sumLaw (f : Fin 256 → ℝ) (L : Fin 256 → Law) : Law where
  D := ∑ m : Fin 256, f m * (L m).D
  U := ∑ m : Fin 256, f m * (L m).U
  V := ∑ m : Fin 256, f m * (L m).V
  W := ∑ m : Fin 256, f m * (L m).W
  J := ∑ m : Fin 256, f m * (L m).J

lemma phi_sumLaw (f₁ f₂ : Fin 256 → ℝ) (L₁ L₂ : Fin 256 → Law) :
    phi (sumLaw f₁ L₁) (sumLaw f₂ L₂) =
      ∑ p : Fin 256 × Fin 256, f₁ p.1 * f₂ p.2 * phi (L₁ p.1) (L₂ p.2) := by
  unfold phi sumLaw
  simp only [sum_mul_sum, Fintype.sum_prod_type]
  simp_rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun m1 _ => sum_congr rfl fun m2 _ => ?_
  ring

theorem dumbbell_crossing_nonneg {q : ℝ} {z : ℕ → ℝ} (H : Eligible q z)
    (v : Fin 8 → ℝ) (hv : ∀ e, 0 ≤ v e) :
    0 ≤ phi (sumLaw (fun m => prodMask v m.val) (fun m => opLaw0 m.val q z))
            (sumLaw (fun m => prodMask v m.val) (fun m => opLaw1 m.val q z)) := by
  rw [phi_sumLaw]
  let img : Finset (List ℕ) := (univ : Finset (Fin 256 × Fin 256)).image fun p => maskDeg p.1.val p.2.val
  rw [← sum_fiberwise_of_maps_to (g := fun p : Fin 256 × Fin 256 => maskDeg p.1.val p.2.val)
    (t := img) (fun p _ => mem_image_of_mem _ (mem_univ p))]
  refine sum_nonneg fun d hd => ?_
  rw [mem_image] at hd
  obtain ⟨⟨m1, m2⟩, _, rfl⟩ := hd
  have hlen : (maskDeg m1.val m2.val).length = 8 := by simp [maskDeg]
  have hb : ∀ x ∈ maskDeg m1.val m2.val, x ≤ 2 := by
    intro x hx; simp only [maskDeg, List.mem_map, List.mem_range] at hx
    obtain ⟨e, _, rfl⟩ := hx
    rcases bit_zero_or_one m1.val e with h1 | h1 <;>
      rcases bit_zero_or_one m2.val e with h2 | h2 <;> omega
  have hfac : (∑ p ∈ univ.filter (fun p : Fin 256 × Fin 256 => maskDeg p.1.val p.2.val = maskDeg m1.val m2.val),
      prodMask v p.1.val * prodMask v p.2.val * phi (opLaw0 p.1.val q z) (opLaw1 p.2.val q z)) =
      prodDeg v (maskDeg m1.val m2.val) * fiberCoeff (maskDeg m1.val m2.val) q z := by
    rw [fiberCoeff_eq_sum _ hlen hb, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hp' := (mem_filter.mp hp).2
    rw [prodMask_mul, hp']
  rw [hfac]
  exact mul_nonneg (prod_nonneg fun e _ => pow_nonneg (hv e) _) (all_fiberCoeff_nonneg H _ hlen hb)

end RC.Hub
