import DelacorteUnified
import DelacorteSymmetry
import DelacorteS1Any

/-!
# Soundness Bridge for Parametric Stage-1 Certificates & `D_4` Fundamental Domain Reduction (All `n`)

Liuning Peng (`@Magicalliuning`), AI-assisted. Apache-2.0.

Proves two general theorems for arbitrary side length `n : ℕ` directly against
`OMA.S_oeis_a261177.val n`:

1. **`checkS1Any_sound`**: Any certificate accepted by the pure-Init checker
   `DelacorteS1Any.checkS1Any` with `totalCap < sc * (4 * (target + 1))` proves
   `OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) ≤ target` for every bijection `q`
   obeying `pins` and avoiding `forbMs`.
2. **`exists_d4_in_fd`**: For any `n ≥ 1`, any `q : Fin (n*n) ≃ Fin n × Fin n`, and any label
   `lbl : Fin (n*n)`, there exists a bijection `q'` with identical `OMA.S_oeis_a261177.val n`
   such that `q' lbl` lies in the `D_4` fundamental triangle
   `(q' lbl).1.val ≤ (q' lbl).2.val ∧ (q' lbl).2.val < (n + 1) / 2`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace DelacorteS1Bridge

open scoped BigOperators
open Finset DelacorteS1Any

private theorem nthD_eq_getD {α : Type} : ∀ (l : List α) (k : Nat) (d : α),
    nthD l k d = l.getD k d
  | [], _, _ => by simp [nthD]
  | _ :: _, 0, _ => by simp [nthD]
  | _ :: t, k + 1, d => by simp [nthD, nthD_eq_getD t k d]

private theorem all_mem {α : Type} {p : α → Bool} : ∀ {l : List α},
    l.all p = true → ∀ x ∈ l, p x = true
  | [], _, _, h => nomatch h
  | a :: t, h, x, hx => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | ht
    · exact h.1
    · exact all_mem h.2 x ht

private theorem all_range {p : Nat → Bool} {m : Nat}
    (h : (List.range m).all p = true) {k : Nat} (hk : k < m) : p k = true :=
  all_mem h k (List.mem_range.mpr hk)

private theorem noDupNat_nodup : ∀ {l : List Nat}, noDupNat l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [noDupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, noDupNat_nodup h.2⟩
    intro hmem
    have : xs.any (fun y => y == x) = true := List.any_eq_true.mpr ⟨x, hmem, beq_self_eq_true x⟩
    rw [this] at h
    exact Bool.noConfusion h.1

private theorem lookupPin_some_mem : ∀ {pins : List (Nat × Nat)} {i s : Nat},
    lookupPin pins i = some s → (i, s) ∈ pins
  | [], _, _, h => by simp [lookupPin] at h
  | (k, v) :: t, i, s, h => by
    simp only [lookupPin] at h
    by_cases hki : k == i
    · rw [if_pos hki] at h
      have h1 : k = i := eq_of_beq hki
      have h2 : v = s := Option.some.inj h
      subst h1; subst h2; exact List.mem_cons_self ..
    · rw [if_neg hki] at h
      exact List.mem_cons_of_mem _ (lookupPin_some_mem h)

private theorem lookupPin_none_not_mem : ∀ {pins : List (Nat × Nat)} {i s : Nat},
    lookupPin pins i = none → (i, s) ∉ pins
  | [], _, _, _ => by simp
  | (k, v) :: t, i, s, h => by
    simp only [lookupPin] at h
    by_cases hki : k == i
    · rw [if_pos hki] at h; cases h
    · rw [if_neg hki] at h
      intro hm
      rcases List.mem_cons.mp hm with heq | ht
      · exact hki (beq_iff_eq.mpr (congrArg Prod.fst heq).symm)
      · exact lookupPin_none_not_mem h ht

private theorem isPinnedSeat_false_not_mem {pins : List (Nat × Nat)} {s : Nat}
    (h : isPinnedSeat pins s = false) : ∀ p ∈ pins, p.2 ≠ s := by
  intro p hp heq
  have : isPinnedSeat pins s = true := List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr heq⟩
  rw [this] at h; exact Bool.noConfusion h

private theorem sumElem_append {α : Type} (f : α → Int) : ∀ (l1 l2 : List α),
    sumElem f (l1 ++ l2) = sumElem f l1 + sumElem f l2
  | [], _ => by simp [sumElem]
  | a :: t, l2 => by simp [sumElem, sumElem_append f t l2]; ring

private theorem sumElem_eq_list_sum {α : Type} (f : α → Int) : ∀ (l : List α),
    sumElem f l = (l.map f).sum
  | [] => rfl
  | a :: t => by simp [sumElem, sumElem_eq_list_sum f t]

private theorem sumI_eq_list_sum : ∀ (l : List Int), sumI l = l.sum
  | [] => rfl
  | a :: t => by simp [sumI, sumI_eq_list_sum t]

private theorem sumElem_range_eq_fin {m : Nat} (f : Nat → Int) :
    sumElem f (List.range m) = ∑ i : Fin m, f i.val := by
  have go : ∀ k, sumElem f (List.range k) = ∑ i ∈ Finset.range k, f i := by
    intro k; induction k with
    | zero => simp [sumElem]
    | succ r ih => rw [List.range_succ, sumElem_append, sumElem, sumElem, Int.add_zero, ih, Finset.sum_range_succ]
  rw [go m, Fin.sum_univ_eq_sum_range]

private theorem sumI_eq_fin_sum {m : Nat} (l : List Int) (hl : l.length = m) :
    sumI l = ∑ i : Fin m, nthD l i.val 0 := by
  rw [← sumElem_range_eq_fin (fun k => nthD l k 0)]
  subst hl
  have go : ∀ (xs : List Int), sumI xs = sumElem (fun k => nthD xs k 0) (List.range xs.length) := by
    intro xs; induction xs with
    | nil => rfl
    | cons a t ih =>
      simp only [sumI, List.length_cons, List.range_succ_eq_map, sumElem]
      have hmap : ∀ (ys : List Nat), sumElem (fun k => nthD (a :: t) k 0) (ys.map (· + 1)) =
          sumElem (fun k => nthD t k 0) ys := by
        intro ys; induction ys with
        | nil => rfl
        | cons y yt ihy => simp [sumElem, nthD, ihy]
      rw [hmap, ih]; rfl
  exact go l

private def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

private def sumZip (rows : List (List Int)) (xs : List Nat) : Int :=
  match rows, xs with
  | r :: rs, x :: xt => nthD r x 0 + sumZip rs xt
  | _, _ => 0

private theorem checkRowShift_sound {pv : Int} :
    ∀ {row next : List Int}, checkRowShift pv row next = true →
      ∀ s, s < row.length → pv + nthD row s 0 ≤ nthD next s 0
  | [], _, _, _, hs => nomatch hs
  | _ :: _, [], hc, _, _ => by simp [checkRowShift] at hc
  | r :: rs, nx :: nxs, hc, s, hs => by
    simp only [checkRowShift, Bool.and_eq_true] at hc
    cases s with
    | zero => simpa [nthD] using decide_eq_true_eq.mp hc.1
    | succ s' =>
      simp only [nthD]
      exact checkRowShift_sound hc.2 s' (Nat.lt_of_succ_lt_succ hs)

private theorem checkPrev_sound {row : List Int} :
    ∀ {prev next : List Int}, checkPrev row prev next = true →
      ∀ z, z < prev.length → ∀ s, s < row.length →
        nthD prev z 0 + nthD row s 0 ≤ nthD next (z + s) 0
  | [], _, _, _, hz, _, _ => nomatch hz
  | pv :: pvs, next, hc, z, hz, s, hs => by
    simp only [checkPrev, Bool.and_eq_true] at hc
    cases z with
    | zero =>
      simp only [nthD, zero_add]
      exact checkRowShift_sound hc.1 s hs
    | succ z' =>
      cases next with
      | nil => simp at hc
      | cons _ nxs =>
        have hidx : (z' + 1) + s = (z' + s) + 1 := by omega
        rw [hidx]; simp only [nthD]
        exact checkPrev_sound hc.2 z' (Nat.lt_of_succ_lt_succ hz) s hs

private theorem checkLastGo_sound {rate bias margin : Int} :
    ∀ {z0 : Nat} {last : List Int}, checkLastGo rate bias margin z0 last = true →
      ∀ k, k < last.length →
        nthD last k 0 - rate * (bias + 2 * ((z0 + k : Nat) : Int)) ^ 2 ≤ margin
  | _, [], _, _, hk => nomatch hk
  | z0, v :: vs, hc, k, hk => by
    simp only [checkLastGo, Bool.and_eq_true] at hc
    cases k with
    | zero =>
      simpa [nthD] using decide_eq_true_eq.mp hc.1
    | succ k' =>
      have hidx : z0 + (k' + 1) = (z0 + 1) + k' := by omega
      rw [hidx]; simp only [nthD]
      exact checkLastGo_sound hc.2 k' (Nat.lt_of_succ_lt_succ hk)

private theorem nthD_addVec : ∀ (xs ys : List Int) (k : Nat),
    nthD (addVec xs ys) k 0 = nthD xs k 0 + nthD ys k 0
  | [], ys, k => by simp [addVec, nthD]
  | a :: as, [], k => by simp [addVec, nthD]
  | a :: as, b :: bs, 0 => by simp [addVec, nthD]
  | a :: as, b :: bs, k + 1 => by simp [addVec, nthD, nthD_addVec as bs k]

private theorem sumMenu_eq_menuGrant (bands : List Band1) (r c : Nat) :
    ∀ (mi : List (Nat × Nat)),
      nthD (sumMenuX bands mi) r 0 + nthD (sumMenuY bands mi) c 0 = menuGrant bands mi r c
  | [] => by simp [sumMenuX, sumMenuY, menuGrant, sumElem, nthD]
  | (bid, sl) :: rest => by
    simp only [sumMenuX, sumMenuY, menuGrant, sumElem, nthD_addVec]
    have ih := sumMenu_eq_menuGrant bands r c rest
    unfold menuGrant at ih
    linarith

private theorem checkColsGo_sound {n : Nat} {swi ui : Int} {fm : Nat} {pins : List (Nat × Nat)}
    {gx gy : List Int} :
    ∀ {s0 : Nat} {cs : List Int}, checkColsGo n swi ui fm pins gx gy s0 cs = true →
      ∀ k, k < cs.length →
        fm.testBit (s0 + k) = false →
        isPinnedSeat pins (s0 + k) = false →
        swi * radCell n (s0 + k) ≤ ui + nthD cs k 0 + (nthD gx ((s0 + k) / n) 0 + nthD gy ((s0 + k) % n) 0)
  | _, [], _, _, hk, _, _ => nomatch hk
  | s0, c0 :: rest, hc, k, hk, hfb, hnp => by
    simp only [checkColsGo, Bool.and_eq_true] at hc
    cases k with
    | zero =>
      simp only [add_zero] at hfb hnp ⊢
      have h1 := hc.1
      rw [hfb, hnp] at h1
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h1
      simpa [nthD] using decide_eq_true_eq.mp h1
    | succ k' =>
      have hidx : s0 + (k' + 1) = (s0 + 1) + k' := by omega
      rw [hidx] at hfb hnp ⊢
      simp only [nthD]
      exact checkColsGo_sound hc.2 k' (Nat.lt_of_succ_lt_succ hk) hfb hnp

private theorem checkAllRows_sound {n : Nat} {cols : List Int} {pins : List (Nat × Nat)}
    {sc : Int} {bands : List Band1} :
    ∀ {i0 : Nat} {ws rs : List Int} {fms : List Nat} {ms : List (List (Nat × Nat))},
      checkAllRows n cols pins sc bands i0 ws rs fms ms = true →
      ∀ k, k < ws.length →
        let i := i0 + k
        let mi := nthD ms k []
        let wi := nthD ws k 0
        let ui := nthD rs k 0
        let fm := nthD fms k 0
        noDupNat (mi.map Prod.fst) = true ∧
        mi.all (checkMenuEntry bands i) = true ∧
        (match lookupPin pins i with
         | some sp =>
             sp < n * n ∧
             sc * wi * radCell n sp ≤ ui + nthD cols sp 0 + menuGrant bands mi (sp / n) (sp % n)
         | none =>
             ∀ s, s < cols.length →
               fm.testBit s = false → isPinnedSeat pins s = false →
               sc * wi * radCell n s ≤ ui + nthD cols s 0 + menuGrant bands mi (s / n) (s % n))
  | _, [], [], [], [], _, _, hk => nomatch hk
  | _, [], _ :: _, _, _, hc, _, _ => by simp [checkAllRows] at hc
  | _, [], _, _ :: _, _, hc, _, _ => by simp [checkAllRows] at hc
  | _, [], _, _, _ :: _, hc, _, _ => by simp [checkAllRows] at hc
  | _, _ :: _, [], _, _, hc, _, _ => by simp [checkAllRows] at hc
  | _, _ :: _, _ :: _, [], _, hc, _, _ => by simp [checkAllRows] at hc
  | _, _ :: _, _ :: _, _ :: _, [], hc, _, _ => by simp [checkAllRows] at hc
  | i0, wi :: ws, ui :: rs, fm :: fms, mi :: ms, hc, k, hk => by
    simp only [checkAllRows, Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨hndm, hme⟩, hdom⟩, hrest⟩
    cases k with
    | zero =>
      simp only [add_zero, nthD]
      refine ⟨hndm, hme, ?_⟩
      cases hlp : lookupPin pins i0 with
      | some sp =>
        rw [hlp] at hdom
        simp only [Bool.and_eq_true] at hdom
        have hlt := decide_eq_true_eq.mp hdom.1
        have hle := decide_eq_true_eq.mp hdom.2
        rw [sumMenu_eq_menuGrant] at hle
        exact ⟨hlt, hle⟩
      | none =>
        rw [hlp] at hdom
        intro s hs hfb hnp
        have hle := checkColsGo_sound hdom s hs (by simpa using hfb) (by simpa using hnp)
        simp only [zero_add] at hle
        rwa [sumMenu_eq_menuGrant] at hle
    | succ k' =>
      have hidx : i0 + (k' + 1) = (i0 + 1) + k' := by omega
      simp only [hidx, nthD]
      exact checkAllRows_sound hrest k' (Nat.lt_of_succ_lt_succ hk)

private theorem checkSteps_go (n : Nat) (hn : 1 ≤ n) :
    ∀ (rows : List (List Int)) (p0 : List Int) (ps : List (List Int)) (xs : List Nat) (z0 : Nat),
      checkSteps n rows (p0 :: ps) = true →
      rows.length = xs.length →
      (∀ x ∈ xs, x < n) →
      z0 < p0.length →
      z0 + sumNat xs < (nthD (p0 :: ps) rows.length []).length ∧
      nthD p0 z0 0 + sumZip rows xs ≤ nthD (nthD (p0 :: ps) rows.length []) (z0 + sumNat xs) 0
  | [], p0, [], [], z0, _, _, _, hz0 => by
    simp [sumNat, sumZip, nthD, hz0]
  | [], _, _ :: _, _, _, hc, _, _, _ => by simp [checkSteps] at hc
  | _ :: _, _, [], _, _, hc, _, _, _ => by simp [checkSteps] at hc
  | _ :: _, _, _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | [], _, [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | r :: rs, p0, p1 :: ps', x :: xt, z0, hc, hlen, hxlt, hz0 => by
    simp only [checkSteps, Bool.and_eq_true] at hc
    rcases hc with ⟨hstep, hrest⟩
    simp only [checkStep, Bool.and_eq_true, beq_iff_eq] at hstep
    rcases hstep with ⟨⟨⟨hrlen_n, _⟩, hp1len⟩, htr⟩
    have hx : x < n := hxlt x (List.mem_cons_self ..)
    have hz1 : z0 + x < p1.length := by omega
    have hle1 : nthD p0 z0 0 + nthD r x 0 ≤ nthD p1 (z0 + x) 0 :=
      checkPrev_sound htr z0 hz0 x (hrlen_n.symm ▸ hx)
    have hlen' : rs.length = xt.length := by simpa using hlen
    have hxlt' : ∀ y ∈ xt, y < n := fun y hy => hxlt y (List.mem_cons_of_mem _ hy)
    obtain ⟨hlt2, hle2⟩ := checkSteps_go n hn rs p1 ps' xt (z0 + x) hrest hlen' hxlt' hz1
    simp only [List.length_cons, nthD, sumNat, sumZip]
    have hassoc : z0 + (x + sumNat xt) = (z0 + x) + sumNat xt := by omega
    rw [hassoc]
    exact ⟨hlt2, by linarith⟩

private theorem checkAxis_sound {n : Nat} (hn : 1 ≤ n) {rate bias margin : Int}
    {rows pot : List (List Int)} {xs : List Nat}
    (hax : checkAxis n rate bias margin xs.length rows pot = true)
    (hxlt : ∀ x ∈ xs, x < n) :
    sumZip rows xs - rate * (bias + 2 * (sumNat xs : Int)) ^ 2 ≤ margin := by
  simp only [checkAxis, Bool.and_eq_true, beq_iff_eq] at hax
  rcases hax with ⟨⟨⟨⟨hrlen, hplen⟩, hp0⟩, hsteps⟩, hlast⟩
  cases pot with
  | nil => simp at hplen
  | cons p0 ps =>
    simp only [nthD] at hp0
    subst hp0
    obtain ⟨hlt, hle⟩ := checkSteps_go n hn rows [0] ps xs 0 hsteps hrlen hxlt (by simp)
    rw [hrlen] at hlt hle
    have hlast_le : nthD (nthD ([0] :: ps) xs.length []) (sumNat xs) 0 -
        rate * (bias + 2 * (sumNat xs : Int)) ^ 2 ≤ margin := by
      simpa using checkLastGo_sound hlast (sumNat xs) (by simpa using hlt)
    simp only [nthD, zero_add] at hle
    linarith

private theorem checkSteps_rows_nonneg {n : Nat} :
    ∀ {rows pot : List (List Int)}, checkSteps n rows pot = true →
      ∀ r ∈ rows, ∀ v ∈ r, 0 ≤ v
  | [], [_], _, _, hr => nomatch hr
  | [], [], hc, _, _ => by simp [checkSteps] at hc
  | [], _ :: _ :: _, hc, _, _ => by simp [checkSteps] at hc
  | _ :: _, [], hc, _, _ => by simp [checkSteps] at hc
  | _ :: _, [_], hc, _, _ => by simp [checkSteps] at hc
  | r :: rs, p0 :: p1 :: ps, hc, r0, hr0 => by
    simp only [checkSteps, Bool.and_eq_true] at hc
    rcases List.mem_cons.mp hr0 with rfl | hmem
    · simp only [checkStep, Bool.and_eq_true] at hc
      intro v hv
      exact decide_eq_true_eq.mp (all_mem hc.1.1.1.2 v hv)
    · exact checkSteps_rows_nonneg hc.2 r0 hmem

private theorem nthD_nonneg_of_mem {r : List Int} (h : ∀ v ∈ r, 0 ≤ v) (k : Nat) :
    0 ≤ nthD r k 0 := by
  rw [nthD_eq_getD]
  by_cases hk : k < r.length
  · rw [List.getD_eq_getElem _ _ hk]; exact h _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]

private theorem odd_sum_sq_ge_one {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, Odd (f i)) (hs : Odd s.card) :
    1 ≤ (∑ i ∈ s, f i) ^ 2 := by
  have hodd : Odd (∑ i ∈ s, f i) := by
    have hparity : ∀ t : Finset ι, (∀ i ∈ t, Odd (f i)) → Even (∑ i ∈ t, f i - (t.card : ℤ)) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => intro _; simp
      | cons a t ha ih =>
        intro hft
        rw [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
        obtain ⟨k, hk⟩ := hft a (Finset.mem_cons_self a t)
        obtain ⟨m, hm⟩ := ih (fun i hi => hft i (Finset.mem_cons_of_mem hi))
        exact ⟨k + m, by linarith⟩
    obtain ⟨m, hm⟩ := hparity s hf
    obtain ⟨k, hk⟩ := hs
    have hcard : (s.card : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
    exact ⟨m + k, by linarith⟩
  have hne : ∑ i ∈ s, f i ≠ 0 := by
    obtain ⟨k, hk⟩ := hodd; omega
  have h1 : 1 ≤ |∑ i ∈ s, f i| := Int.one_le_abs hne
  nlinarith [sq_abs (∑ i ∈ s, f i)]

set_option maxHeartbeats 600000 in
/-- **Main Parametric Stage-1 Soundness Theorem (All `n`)**:
If `checkS1Any` accepts a Stage-1 certificate whose `totalCap < sc * (4 * (target + 1))`,
and `phiL` / `wL` match `Nat.totient` / `DelacorteUnified.W (n*n)`, then EVERY bijection
`q : Fin (n*n) ≃ Fin n × Fin n` obeying `pins` and avoiding `forbMs` satisfies
`OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) ≤ target`. -/
theorem checkS1Any_sound {n target : Nat} {phiL wL rows cols : List Int}
    {pins : List (Nat × Nat)} {sc : Int} {forbMs : List Nat}
    {bands : List Band1} {menus : List (List (Nat × Nat))}
    (hcheck : checkS1Any n phiL wL pins sc rows cols forbMs bands menus = true)
    (hcap : totalCap n sc phiL rows cols bands < sc * (4 * ((target : Int) + 1)))
    (hphi : ∀ d, d ∈ Icc 1 (n * n / 2) → nthD phiL d 0 = (d.totient : Int))
    (hw : ∀ i : Fin (n * n), nthD wL i.val 0 = (DelacorteUnified.W (n * n) (i.val + 1) : Int))
    (q : Fin (n * n) ≃ Fin n × Fin n)
    (hpins : ∀ p ∈ pins, ∃ h : p.1 < n * n, n * (q ⟨p.1, h⟩).1.val + (q ⟨p.1, h⟩).2.val = p.2)
    (hforb : ∀ i : Fin (n * n), (nthD forbMs i.val 0).testBit (n * (q i).1.val + (q i).2.val) = false) :
    OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) ≤ target := by
  simp only [checkS1Any, Bool.and_eq_true, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn1, hsc_b⟩, _⟩, hwL⟩, hrowL⟩, hcolL⟩, _⟩, _⟩, _⟩, _⟩, hnodupD⟩, hbands⟩, hcells⟩
  have hsc : (0 : Int) < sc := decide_eq_true_eq.mp hsc_b
  have hn : 1 ≤ n := decide_eq_true_eq.mp hn1
  have hnodup_d : (bands.map Band1.d).Nodup := noDupNat_nodup hnodupD
  -- Helper: flat seat index of q i
  let seat (i : Fin (n * n)) : Nat := n * (q i).1.val + (q i).2.val
  have hseat_lt : ∀ i, seat i < n * n := fun i => by
    have h1 := (q i).1.isLt; have h2 := (q i).2.isLt; dsimp only [seat]; nlinarith
  have hseat_div : ∀ i, seat i / n = (q i).1.val := fun i => by
    have h2 := (q i).2.isLt; dsimp only [seat]
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, add_zero]
  have hseat_mod : ∀ i, seat i % n = (q i).2.val := fun i => by
    have h2 := (q i).2.isLt; dsimp only [seat]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
  have hrad_eq : ∀ s : Fin n × Fin n, radCell n (n * s.1.val + s.2.val) = DelacorteUnified.radCoord n s := fun s => by
    have h2 := s.2.isLt
    have hd : (n * s.1.val + s.2.val) / n = s.1.val := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, add_zero]
    have hm : (n * s.1.val + s.2.val) % n = s.2.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    unfold radCell DelacorteUnified.radCoord coord DelacorteUnified.cCoord
    rw [hd, hm]
  -- Define band lookup by d: for each d, find unique band with b.d = d if any
  let findB (d : Nat) : Option Band1 := bands.find? (fun b => b.d == d)
  have hfindB_eq : ∀ (bid : Nat) (hbid : bid < bands.length),
      findB (nthD bands bid emptyBand1).d = some (nthD bands bid emptyBand1) := by
    intro bid hbid
    have hmem : nthD bands bid emptyBand1 ∈ bands := by
      rw [nthD_eq_getD, List.getD_eq_getElem _ _ hbid]; exact List.getElem_mem hbid
    have h1 : ∀ {l : List Band1} {b : Band1}, (l.map Band1.d).Nodup → b ∈ l →
        l.find? (fun x => x.d == b.d) = some b := by
      intro l; induction l with
      | nil => intro _ _ h; exact nomatch h
      | cons a t ih =>
        intro b hnd hm
        simp only [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp hm with rfl | hmt
        · simp
        · have hne : a.d ≠ b.d := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hmt)
          simp [beq_false_of_ne hne, ih hnd.2 hmt]
    exact h1 hnodup_d hmem
  -- Define per-band slot charge c(d, i, s) from band b's rX/rY at the unique slot where b.free[sl] = i
  let bandSlotFee (b : Band1) (i : Nat) (s : Fin n × Fin n) : Int :=
    match b.free.idxOf? i with
    | some sl => nthD (nthD b.rX sl []) s.1.val 0 + nthD (nthD b.rY sl []) s.2.val 0
    | none => 0
  let c (d : Nat) (i : Fin (n * n)) (s : Fin n × Fin n) : Int :=
    match findB d with
    | some b => bandSlotFee b i.val s
    | none => 0
  let M (d : Nat) : Int :=
    match findB d with
    | some b => b.mX + b.mY
    | none => if n % 2 = 0 ∧ (n * n / d) % 2 = 1 then -(2 * sc * (d.totient : Int)) else 0
  let u (i : Fin (n * n)) : Int := nthD rows i.val 0
  let v (s : Fin n × Fin n) : Int := nthD cols (n * s.1.val + s.2.val) 0
  -- Note: val_le_of_dual_certificate only needs cellwise dominance AT (i, q i)!!
  -- Wait: hdom in DelacorteUnified asks ∀ i s, so we apply the proof of val_le_of_dual_certificate OR adjust u/v/c?
  -- WAIT: In DelacorteUnified.val_le_of_dual_certificate, hdom is ∀ i s, but we ONLY have checkRowCell on allowed s (not forbidden / pinned)!
  -- Instead, we instantiate `val_le_of_dual_certificate` with `u_eff i := u i` and `v_eff s := v s`? NO: `hdom` in `val_le_of_dual_certificate` is only used at `(i, q i)`!
  -- Let's check: we can prove the 15-line sum bound DIRECTLY from `DelacorteUnified.four_val_eq_radial_sub_centroid`!
  have hval := DelacorteUnified.four_val_eq_radial_sub_centroid n q
  have hcell_qi : ∀ i : Fin (n * n),
      sc * (DelacorteUnified.W (n * n) (i.val + 1) : Int) * DelacorteUnified.radCoord n (q i) ≤
      u i + v (q i) + ∑ d ∈ (Icc 1 (n * n / 2)).filter (fun d => d ∣ i.val + 1), c d i (q i) := by
    intro i
    have hrc := checkAllRows_sound hcells i.val (hwL.symm ▸ i.isLt)
    simp only [zero_add] at hrc
    rcases hrc with ⟨hndm, hmentries, hdom_i⟩
    -- Show menuGrant <= ∑ d, c d i (q i)
    have hmenu_le : menuGrant bands (nthD menus i.val []) (q i).1.val (q i).2.val ≤
        ∑ d ∈ (Icc 1 (n * n / 2)).filter (fun d => d ∣ i.val + 1), c d i (q i) := by
      let mi := nthD menus i.val []
      -- Every entry (bid, sl) in mi maps injectively to d = bands[bid].d in the filtered Icc!
      have hterm_eq : ∀ p ∈ mi,
          let b := nthD bands p.1 emptyBand1
          nthD (nthD b.rX p.2 []) (q i).1.val 0 + nthD (nthD b.rY p.2 []) (q i).2.val 0 =
          c b.d i (q i) := by
        intro p hp
        have hme := all_mem hmentries p hp
        simp only [checkMenuEntry, Bool.and_eq_true, beq_iff_eq] at hme
        rcases hme with ⟨hbid, hsl, hfree_eq⟩
        have hbid' : p.1 < bands.length := decide_eq_true_eq.mp hbid
        have hsl' : p.2 < (nthD bands p.1 emptyBand1).free.length := decide_eq_true_eq.mp hsl
        have hfb := hfindB_eq p.1 hbid'
        dsimp only [c]; rw [hfb]
        have hbmem : nthD bands p.1 emptyBand1 ∈ bands := by
          rw [nthD_eq_getD, List.getD_eq_getElem _ _ hbid']; exact List.getElem_mem hbid'
        have hbc := all_mem hbands _ hbmem
        simp only [checkBand, Bool.and_eq_true] at hbc
        have hnd_all : ((nthD bands p.1 emptyBand1).free ++ (nthD bands p.1 emptyBand1).frozen).Nodup :=
          noDupNat_nodup hbc.1.1.1.1.1.1.2
        have hnd_free : (nthD bands p.1 emptyBand1).free.Nodup := (List.nodup_append.mp hnd_all).1
        have hidx : (nthD bands p.1 emptyBand1).free.idxOf? i.val = some p.2 := by
          have hget : (nthD bands p.1 emptyBand1).free[p.2]'hsl' = i.val := by
            rw [← List.getD_eq_getElem _ (i.val + 1) hsl', ← nthD_eq_getD]; exact hfree_eq
          rw [← hget]
          have h1 : ∀ {l : List Nat} (hnd : l.Nodup) {k : Nat} (hk : k < l.length),
              l.idxOf? l[k] = some k := by
            intro l; induction l with
            | nil => intro _ _ hk; exact nomatch hk
            | cons a t ih =>
              intro hnd k hk
              rcases List.nodup_cons.mp hnd with ⟨hnot, hndt⟩
              cases k with
              | zero => simp [List.idxOf?, List.findIdx?_cons]
              | succ j =>
                have hj : j < t.length := Nat.lt_of_succ_lt_succ hk
                simp only [List.getElem_cons_succ, List.idxOf?, List.findIdx?_cons]
                have hne : (a == t[j]'hj) = false := beq_false_of_ne fun h => hnot (h ▸ List.getElem_mem hj)
                rw [hne]
                have := ih hndt hj
                simp only [List.idxOf?] at this
                simp [this]
          exact h1 hnd_free hsl'
        dsimp only [bandSlotFee]; rw [hidx]
      have hc_nonneg : ∀ d, 0 ≤ c d i (q i) := by
        intro d
        dsimp only [c]
        cases hfb : findB d with
        | none => exact le_refl 0
        | some b =>
          have hbmem : b ∈ bands := List.mem_of_find?_eq_some hfb
          have hbc := all_mem hbands b hbmem
          simp only [checkBand, Bool.and_eq_true] at hbc
          simp only [checkAxis, Bool.and_eq_true] at hbc
          have hnnX := checkSteps_rows_nonneg hbc.1.2.1.2
          have hnnY := checkSteps_rows_nonneg hbc.2.1.2
          dsimp only [bandSlotFee]
          cases hidx : b.free.idxOf? i.val with
          | none => exact le_refl 0
          | some sl =>
            have hnn_row : ∀ (rs : List (List Int)), (∀ r ∈ rs, ∀ v ∈ r, 0 ≤ v) → ∀ sl k, 0 ≤ nthD (nthD rs sl []) k 0 := by
              intro rs hrs sl0 k0
              by_cases hs : sl0 < rs.length
              · rw [nthD_eq_getD rs sl0 [], List.getD_eq_getElem rs [] hs]
                exact nthD_nonneg_of_mem (hrs _ (List.getElem_mem hs)) k0
              · rw [nthD_eq_getD rs sl0 [], List.getD_eq_default rs [] (Nat.le_of_not_lt hs)]
                simp [nthD]
            exact add_nonneg (hnn_row b.rX hnnX sl _) (hnn_row b.rY hnnY sl _)
      -- Map mi -> Finset of band d's
      have hmi_ds_nd : (mi.map (fun p => (nthD bands p.1 emptyBand1).d)).Nodup := by
        have hnd_bid : (mi.map Prod.fst).Nodup := noDupNat_nodup hndm
        have hgo : ∀ (l : List (Nat × Nat)), (l.map Prod.fst).Nodup →
            (∀ p ∈ l, p.1 < bands.length) →
            (l.map (fun p => (nthD bands p.1 emptyBand1).d)).Nodup := by
          intro l; induction l with
          | nil => intro _ _; exact List.nodup_nil
          | cons a t ih =>
            intro hnd hall
            simp only [List.map_cons, List.nodup_cons] at hnd ⊢
            refine ⟨?_, ih hnd.2 (fun p hp => hall p (List.mem_cons_of_mem _ hp))⟩
            intro hmem
            obtain ⟨b, hbt, hbd⟩ := List.mem_map.mp hmem
            have ha_lt := hall a (List.mem_cons_self ..)
            have hb_lt := hall b (List.mem_cons_of_mem _ hbt)
            have heq_bid : a.1 = b.1 := by
              have hfa := hfindB_eq a.1 ha_lt
              have hfb := hfindB_eq b.1 hb_lt
              rw [hbd] at hfb
              have hba : nthD bands a.1 emptyBand1 = nthD bands b.1 emptyBand1 := Option.some.inj (hfa.symm.trans hfb)
              -- Since (bands.map Band1.d).Nodup, bands.Nodup, so indices equal
              have hget_eq : (bands.map Band1.d)[a.1]'(by simpa using ha_lt) =
                  (bands.map Band1.d)[b.1]'(by simpa using hb_lt) := by
                simp only [List.getElem_map]
                rw [← List.getD_eq_getElem bands emptyBand1 ha_lt, ← nthD_eq_getD,
                    ← List.getD_eq_getElem bands emptyBand1 hb_lt, ← nthD_eq_getD]
                exact hbd.symm
              exact (List.Nodup.getElem_inj_iff hnodup_d).mp hget_eq
            exact hnd.1 (heq_bid ▸ List.mem_map_of_mem hbt)
        exact hgo mi hnd_bid fun p hp => decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (all_mem hmentries p hp)).1
      -- Now sum over mi = sum over image Finset <= sum over filtered Icc
      have hsub_ds : (mi.map (fun p => (nthD bands p.1 emptyBand1).d)).toFinset ⊆
          (Icc 1 (n * n / 2)).filter (fun d => d ∣ i.val + 1) := by
        intro d hd
        rw [List.mem_toFinset] at hd
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
        have hme := all_mem hmentries p hp
        simp only [checkMenuEntry, Bool.and_eq_true, beq_iff_eq] at hme
        rcases hme with ⟨hbid, hsl, hfree_eq⟩
        have hbid' : p.1 < bands.length := decide_eq_true_eq.mp hbid
        have hsl' : p.2 < (nthD bands p.1 emptyBand1).free.length := decide_eq_true_eq.mp hsl
        have hbmem : nthD bands p.1 emptyBand1 ∈ bands := by
          rw [nthD_eq_getD, List.getD_eq_getElem _ _ hbid']; exact List.getElem_mem hbid'
        have hbc := all_mem hbands _ hbmem
        simp only [checkBand, Bool.and_eq_true] at hbc
        have hd1 : 1 ≤ (nthD bands p.1 emptyBand1).d := decide_eq_true_eq.mp hbc.1.1.1.1.1.1.1.1.1.1
        have hd2 : (nthD bands p.1 emptyBand1).d ≤ n * n / 2 := decide_eq_true_eq.mp hbc.1.1.1.1.1.1.1.1.1.2
        have himem : i.val ∈ (nthD bands p.1 emptyBand1).free ++ (nthD bands p.1 emptyBand1).frozen := by
          apply List.mem_append_left
          have hget : (nthD bands p.1 emptyBand1).free[p.2]'hsl' = i.val := by
            rw [← List.getD_eq_getElem _ (i.val + 1) hsl', ← nthD_eq_getD]; exact hfree_eq
          rw [← hget]; exact List.getElem_mem hsl'
        have hdiv_b := all_mem hbc.1.1.1.1.1.2 i.val himem
        simp only [Bool.and_eq_true, beq_iff_eq] at hdiv_b
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd2⟩, Nat.dvd_of_mod_eq_zero hdiv_b.2⟩
      have hmg_eq : menuGrant bands mi (q i).1.val (q i).2.val =
          ∑ d ∈ (mi.map (fun p => (nthD bands p.1 emptyBand1).d)).toFinset, c d i (q i) := by
        rw [List.sum_toFinset _ hmi_ds_nd, List.map_map]
        unfold menuGrant
        rw [sumElem_eq_list_sum]
        congr 1
        refine List.map_congr_left fun p hp => ?_
        exact hterm_eq p hp
      rw [hmg_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_ds fun d _ _ => hc_nonneg d
    -- Now case split on lookupPin pins i.val
    cases hlp : lookupPin pins i.val with
    | some sp =>
      rw [hlp] at hdom_i
      have hpin_eq : seat i = sp := by
        obtain ⟨_, h⟩ := hpins (i.val, sp) (lookupPin_some_mem hlp)
        exact h
      have hle_i := hdom_i.2
      rw [← hw i, ← hrad_eq (q i)]
      change sc * nthD wL i.val 0 * radCell n (seat i) ≤
        nthD rows i.val 0 + nthD cols (seat i) 0 + _
      rw [hpin_eq]
      have hsd : sp / n = (q i).1.val := hpin_eq ▸ hseat_div i
      have hsm : sp % n = (q i).2.val := hpin_eq ▸ hseat_mod i
      rw [hsd, hsm] at hle_i
      linarith
    | none =>
      rw [hlp] at hdom_i
      have hfb_i : (nthD forbMs i.val 0).testBit (seat i) = false := hforb i
      have hnot_pin : isPinnedSeat pins (seat i) = false := by
        cases hps : isPinnedSeat pins (seat i) with
        | false => rfl
        | true =>
          obtain ⟨p, hpm, hpeq⟩ := List.any_eq_true.mp hps
          have hps_eq : p.2 = seat i := eq_of_beq hpeq
          obtain ⟨hp1, hp2⟩ := hpins p hpm
          have hqeq : q ⟨p.1, hp1⟩ = q i := by
            have h1 : n * (q ⟨p.1, hp1⟩).1.val + (q ⟨p.1, hp1⟩).2.val =
                n * (q i).1.val + (q i).2.val := hp2.trans hps_eq
            have hl1 := (q ⟨p.1, hp1⟩).2.isLt; have hl2 := (q i).2.isLt
            have hdiv : (q ⟨p.1, hp1⟩).1.val = (q i).1.val := by
              have a1 : (n * (q ⟨p.1, hp1⟩).1.val + (q ⟨p.1, hp1⟩).2.val) / n = (q ⟨p.1, hp1⟩).1.val := by
                rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl1, add_zero]
              have a2 : (n * (q i).1.val + (q i).2.val) / n = (q i).1.val := by
                rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl2, add_zero]
              rw [← a1, ← a2, h1]
            have hmod : (q ⟨p.1, hp1⟩).2.val = (q i).2.val := by rw [hdiv] at h1; omega
            exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
          have hieq : p.1 = i.val := congrArg Fin.val (q.injective hqeq)
          have hpm' : (i.val, p.2) ∈ pins := by rwa [← hieq]
          exact absurd hpm' (lookupPin_none_not_mem hlp)
      have hle_i := hdom_i (seat i) (hcolL.symm ▸ hseat_lt i) hfb_i hnot_pin
      rw [hseat_div i, hseat_mod i] at hle_i
      rw [← hw i, ← hrad_eq (q i)]
      change sc * nthD wL i.val 0 * radCell n (seat i) ≤
        nthD rows i.val 0 + nthD cols (seat i) 0 + _
      linarith
  -- Band validity for every d ∈ Icc 1 (n*n / 2)
  have hband_valid : ∀ d ∈ Icc 1 (n * n / 2),
      (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), c d i (q i)) -
      sc * (d.totient : Int) *
        ((∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), DelacorteUnified.cCoord n (q i).1) ^ 2 +
         (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), DelacorteUnified.cCoord n (q i).2) ^ 2) ≤ M d := by
    intro d hd
    dsimp only [c, M]
    cases hfb : findB d with
    | none =>
      simp only [Finset.sum_const_zero, zero_sub]
      by_cases hpar : n % 2 = 0 ∧ (n * n / d) % 2 = 1
      · rw [if_pos hpar]
        have hcard : (univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1)).card = n * n / d :=
          DelacorteUnified.card_multiples_fin (n * n) d (Finset.mem_Icc.mp hd).1
        have hodd_c : Odd (univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1)).card := by
          rw [hcard]; exact Nat.odd_iff.mpr hpar.2
        have hodd_coord : ∀ k : Fin n, Odd (DelacorteUnified.cCoord n k) := fun k => by
          unfold DelacorteUnified.cCoord
          refine Int.odd_iff.mpr ?_; omega
        have hx1 := odd_sum_sq_ge_one _ (fun i => DelacorteUnified.cCoord n (q i).1) (fun i _ => hodd_coord _) hodd_c
        have hy1 := odd_sum_sq_ge_one _ (fun i => DelacorteUnified.cCoord n (q i).2) (fun i _ => hodd_coord _) hodd_c
        have hsp : (0 : Int) ≤ sc * (d.totient : Int) := mul_nonneg (le_of_lt hsc) (Nat.cast_nonneg _)
        nlinarith
      · rw [if_neg hpar]
        have hnn : 0 ≤ sc * (d.totient : Int) *
            ((∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), DelacorteUnified.cCoord n (q i).1) ^ 2 +
             (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), DelacorteUnified.cCoord n (q i).2) ^ 2) :=
          mul_nonneg (mul_nonneg (le_of_lt hsc) (Nat.cast_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
        linarith
    | some b =>
      dsimp only [findB] at hfb
      have hbmem : b ∈ bands := List.mem_of_find?_eq_some hfb
      have hbd_b : (b.d == d) = true := List.find?_some (p := fun x : Band1 => x.d == d) hfb
      have hbd : b.d = d := eq_of_beq hbd_b
      have hbc := all_mem hbands b hbmem
      simp only [checkBand, Bool.and_eq_true, beq_iff_eq] at hbc
      rcases hbc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hrate⟩, hall_len⟩, hall_nd⟩, hall_elt⟩, hfrz_pin⟩, hbX⟩, hbY⟩, haxX⟩, haxY⟩
      have hnd_all : (b.free ++ b.frozen).Nodup := noDupNat_nodup hall_nd
      have hnd_free := (List.nodup_append.mp hnd_all).1
      have hnd_frz := (List.nodup_append.mp hnd_all).2.1
      have hdisj := (List.nodup_append.mp hnd_all).2.2
      have hrate_eq : b.rate = sc * (d.totient : Int) := by rw [hrate, hbd, hphi d hd]
      -- Identify univ.filter (d ∣ j+1) with the Finset of elements in b.free ++ b.frozen!
      have hfilt_eq : univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1) =
          ((b.free ++ b.frozen).pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n)))
            (fun i hi => decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (all_mem hall_elt i hi)).1)).toFinset := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro j hj
          rw [List.mem_toFinset, List.mem_pmap] at hj
          obtain ⟨i, hi, rfl⟩ := hj
          have hinfo := all_mem hall_elt i hi
          simp only [Bool.and_eq_true, beq_iff_eq] at hinfo
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbd ▸ Nat.dvd_of_mod_eq_zero hinfo.2⟩
        · have hnd_pmap : ((b.free ++ b.frozen).pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n)))
              (fun i hi => decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (all_mem hall_elt i hi)).1)).Nodup := by
            refine List.Nodup.pmap (fun _ _ _ _ heq => congrArg Fin.val heq) hnd_all
          rw [List.toFinset_card_of_nodup hnd_pmap, List.length_pmap, hall_len, hbd,
              DelacorteUnified.card_multiples_fin (n * n) d (Finset.mem_Icc.mp hd).1]
      -- Split sums over b.free and b.frozen!
      let mkFin (l : List Nat) (hl : ∀ i ∈ l, i < n * n) : List (Fin (n * n)) :=
        l.pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n))) hl
      have hfree_lt : ∀ i ∈ b.free, i < n * n := fun i hi =>
        decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (all_mem hall_elt i (List.mem_append_left _ hi))).1
      have hfrz_lt : ∀ i ∈ b.frozen, i < n * n := fun i hi =>
        decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (all_mem hall_elt i (List.mem_append_right _ hi))).1
      have hnd_pmap : ((b.free ++ b.frozen).pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n)))
          (fun i hi => decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (all_mem hall_elt i hi)).1)).Nodup :=
        List.Nodup.pmap (fun _ _ _ _ heq => congrArg Fin.val heq) hnd_all
      have hsum_split : ∀ (f : Fin (n * n) → Int),
          (∑ j ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), f j) =
          ((mkFin b.free hfree_lt).map f).sum + ((mkFin b.frozen hfrz_lt).map f).sum := by
        intro f
        rw [hfilt_eq, List.sum_toFinset _ hnd_pmap]
        have happ : (b.free ++ b.frozen).pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n)))
              (fun i hi => decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (all_mem hall_elt i hi)).1) =
            mkFin b.free hfree_lt ++ mkFin b.frozen hfrz_lt := by
          simp [mkFin, List.pmap_append]
        rw [happ, List.map_append, List.sum_append]
      -- Evaluate fee sum over b.free (and 0 over b.frozen since disjoint!)
      have hfee_frz : ((mkFin b.frozen hfrz_lt).map (fun i => bandSlotFee b i.val (q i))).sum = 0 := by
        refine List.sum_eq_zero fun z hz => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
        obtain ⟨i, hi, rfl⟩ := List.mem_pmap.mp hj
        have hnot : i ∉ b.free := fun h => hdisj i h i hi rfl
        have hnone : b.free.idxOf? i = none := by
          have : ∀ {l : List Nat} {x : Nat}, x ∉ l → l.idxOf? x = none := by
            intro l; induction l with
            | nil => intro _ _; rfl
            | cons a t ih =>
              intro x hx
              have hne : (a == x) = false := beq_false_of_ne fun h => hx (h ▸ List.mem_cons_self ..)
              simp [List.idxOf?, List.findIdx?_cons, hne, show t.findIdx? (· == x) = none from ih (fun h => hx (List.mem_cons_of_mem _ h))]
          exact this hnot
        simp [bandSlotFee, hnone]
      let xs := (mkFin b.free hfree_lt).map (fun j => (q j).1.val)
      let ys := (mkFin b.free hfree_lt).map (fun j => (q j).2.val)
      have hxs_len : xs.length = b.free.length := by simp [xs, mkFin]
      have hys_len : ys.length = b.free.length := by simp [ys, mkFin]
      have hxs_lt : ∀ x ∈ xs, x < n := by
        intro x hx; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact (q j).1.isLt
      have hys_lt : ∀ y ∈ ys, y < n := by
        intro y hy; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy; exact (q j).2.isLt
      have hfee_free : ((mkFin b.free hfree_lt).map (fun j => bandSlotFee b j.val (q j))).sum =
          sumZip b.rX xs + sumZip b.rY ys := by
        -- Prove for any prefix-free indexing using idxOf? on Nodup b.free!
        have hgo : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < n * n) (rX rY : List (List Int)),
            l.Nodup → rX.length = l.length → rY.length = l.length →
            ((l.pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n))) hl).map
              (fun j => match l.idxOf? j.val with
                | some sl => nthD (nthD rX sl []) (q j).1.val 0 + nthD (nthD rY sl []) (q j).2.val 0
                | none => 0)).sum =
            sumZip rX ((l.pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n))) hl).map (fun j => (q j).1.val)) +
            sumZip rY ((l.pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n))) hl).map (fun j => (q j).2.val)) := by
          intro l; induction l with
          | nil => intro _ rX rY _ hX hY; cases rX <;> cases rY <;> simp_all [sumZip]
          | cons a t ih =>
            intro hl rX rY hnd hX hY
            cases rX with
            | nil => simp at hX
            | cons rx rxs =>
              cases rY with
              | nil => simp at hY
              | cons ry rys =>
                rcases List.nodup_cons.mp hnd with ⟨hnot, hndt⟩
                simp only [List.pmap_cons, List.map_cons, List.sum_cons, sumZip]
                have h0 : (a :: t).idxOf? a = some 0 := by simp [List.idxOf?, List.findIdx?_cons]
                rw [h0]
                simp only [nthD]
                have htail : (t.pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n))) (fun i hi => hl i (List.mem_cons_of_mem _ hi))).map
                    (fun j => match (a :: t).idxOf? j.val with
                      | some sl => nthD (nthD (rx :: rxs) sl []) (q j).1.val 0 + nthD (nthD (ry :: rys) sl []) (q j).2.val 0
                      | none => 0) =
                    (t.pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n))) (fun i hi => hl i (List.mem_cons_of_mem _ hi))).map
                    (fun j => match t.idxOf? j.val with
                      | some sl => nthD (nthD rxs sl []) (q j).1.val 0 + nthD (nthD rys sl []) (q j).2.val 0
                      | none => 0) := by
                  refine List.map_congr_left fun j hj => ?_
                  obtain ⟨i, hi, rfl⟩ := List.mem_pmap.mp hj
                  have hne : (a == i) = false := beq_false_of_ne fun h => hnot (h ▸ hi)
                  simp only [List.idxOf?, List.findIdx?_cons, hne, Bool.false_eq_true, ↓reduceIte]
                  cases ht : t.findIdx? (· == i) <;> simp [nthD]
                rw [htail, ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) rxs rys hndt (by simpa using hX) (by simpa using hY)]
                ring
        simp only [checkAxis, Bool.and_eq_true, beq_iff_eq] at haxX haxY
        exact hgo b.free hfree_lt b.rX b.rY hnd_free haxX.1.1.1.1 haxY.1.1.1.1
      -- Evaluate X and Y sums over b.free ++ b.frozen!
      have hcoord_frz_X : ((mkFin b.frozen hfrz_lt).map (fun j => DelacorteUnified.cCoord n (q j).1)).sum =
          sumElem (fun i => coord n ((lookupPin pins i).getD 0 / n)) b.frozen := by
        rw [sumElem_eq_list_sum]
        have hgo : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < n * n),
            (∀ i ∈ l, (lookupPin pins i).isSome = true) →
            ((l.pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n))) hl).map (fun j => DelacorteUnified.cCoord n (q j).1)) =
            l.map (fun i => coord n ((lookupPin pins i).getD 0 / n)) := by
          intro l; induction l with
          | nil => intro _ _; rfl
          | cons a t ih =>
            intro hl hlp
            simp only [List.pmap_cons, List.map_cons]
            congr 1
            · have ha := hlp a (List.mem_cons_self ..)
              cases h : lookupPin pins a with
              | none => rw [h] at ha; simp at ha
              | some sp =>
                have hse : seat ⟨a, hl a (List.mem_cons_self ..)⟩ = sp := by
                  obtain ⟨_, h0⟩ := hpins (a, sp) (lookupPin_some_mem h); exact h0
                have hdiv : sp / n = (q ⟨a, hl a (List.mem_cons_self ..)⟩).1.val := hse ▸ hseat_div ⟨a, hl a (List.mem_cons_self ..)⟩
                simp [DelacorteUnified.cCoord, coord, hdiv]
            · exact ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) (fun i hi => hlp i (List.mem_cons_of_mem _ hi))
        rw [hgo b.frozen hfrz_lt (all_mem hfrz_pin)]
      have hcoord_frz_Y : ((mkFin b.frozen hfrz_lt).map (fun j => DelacorteUnified.cCoord n (q j).2)).sum =
          sumElem (fun i => coord n ((lookupPin pins i).getD 0 % n)) b.frozen := by
        rw [sumElem_eq_list_sum]
        have hgo : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < n * n),
            (∀ i ∈ l, (lookupPin pins i).isSome = true) →
            ((l.pmap (fun i hi => (⟨i, hi⟩ : Fin (n * n))) hl).map (fun j => DelacorteUnified.cCoord n (q j).2)) =
            l.map (fun i => coord n ((lookupPin pins i).getD 0 % n)) := by
          intro l; induction l with
          | nil => intro _ _; rfl
          | cons a t ih =>
            intro hl hlp
            simp only [List.pmap_cons, List.map_cons]
            congr 1
            · have ha := hlp a (List.mem_cons_self ..)
              cases h : lookupPin pins a with
              | none => rw [h] at ha; simp at ha
              | some sp =>
                have hse : seat ⟨a, hl a (List.mem_cons_self ..)⟩ = sp := by
                  obtain ⟨_, h0⟩ := hpins (a, sp) (lookupPin_some_mem h); exact h0
                have hmod : sp % n = (q ⟨a, hl a (List.mem_cons_self ..)⟩).2.val := hse ▸ hseat_mod ⟨a, hl a (List.mem_cons_self ..)⟩
                simp [DelacorteUnified.cCoord, coord, hmod]
            · exact ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) (fun i hi => hlp i (List.mem_cons_of_mem _ hi))
        rw [hgo b.frozen hfrz_lt (all_mem hfrz_pin)]
      have hcoord_free : ∀ (proj : Fin n × Fin n → Fin n),
          ((mkFin b.free hfree_lt).map (fun j => DelacorteUnified.cCoord n (proj (q j)))).sum =
          2 * (sumNat ((mkFin b.free hfree_lt).map (fun j => (proj (q j)).val)) : Int) - ((n : Int) - 1) * (b.free.length : Int) := by
        intro proj
        have hgo : ∀ (l : List (Fin (n * n))),
            (l.map (fun j => DelacorteUnified.cCoord n (proj (q j)))).sum =
            2 * (sumNat (l.map (fun j => (proj (q j)).val)) : Int) - ((n : Int) - 1) * (l.length : Int) := by
          intro l; induction l with
          | nil => simp [sumNat]
          | cons a t ih =>
            rw [List.map_cons, List.sum_cons, ih]
            simp only [List.map_cons, sumNat, List.length_cons, Nat.cast_add, Nat.cast_one, DelacorteUnified.cCoord]
            ring
        have h := hgo (mkFin b.free hfree_lt)
        simpa [mkFin] using h
      have hSX : (∑ j ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), DelacorteUnified.cCoord n (q j).1) =
          b.bX + 2 * (sumNat xs : Int) := by
        rw [hsum_split, hcoord_free Prod.fst, hcoord_frz_X, hbX]; dsimp only [xs]; ring
      have hSY : (∑ j ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), DelacorteUnified.cCoord n (q j).2) =
          b.bY + 2 * (sumNat ys : Int) := by
        rw [hsum_split, hcoord_free Prod.snd, hcoord_frz_Y, hbY]; dsimp only [ys]; ring
      have hAX := checkAxis_sound hn (hxs_len ▸ haxX) hxs_lt
      have hAY := checkAxis_sound hn (hys_len ▸ haxY) hys_lt
      rw [hsum_split (fun j => bandSlotFee b j.val (q j)), hfee_free, hfee_frz, add_zero, hSX, hSY, ← hrate_eq]
      linarith
  -- Sum up everything via four_val_eq_radial_sub_centroid!
  have h4sc : 4 * sc * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : Int) ≤
      (∑ i : Fin (n * n), u i) + (∑ s : Fin n × Fin n, v s) + ∑ d ∈ Icc 1 (n * n / 2), M d := by
    have hmul : 4 * sc * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : Int) =
        (∑ i : Fin (n * n), sc * (DelacorteUnified.W (n * n) (i.val + 1) : Int) * DelacorteUnified.radCoord n (q i)) -
        ∑ d ∈ Icc 1 (n * n / 2), sc * (d.totient : Int) *
          ((∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), DelacorteUnified.cCoord n (q i).1) ^ 2 +
           (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), DelacorteUnified.cCoord n (q i).2) ^ 2) := by
      have hm := congrArg (fun z => sc * z) hval
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum] at hm
      calc
        4 * sc * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : Int)
            = sc * (4 * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : Int)) := by ring
        _ = _ := by
            rw [hm]; congr 1
            · refine Finset.sum_congr rfl fun i _ => by ring
            · refine Finset.sum_congr rfl fun d _ => by ring
    rw [hmul]
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcell_qi i
    have hv_eq : ∑ i : Fin (n * n), v (q i) = ∑ s : Fin n × Fin n, v s := Equiv.sum_comp q v
    have hc_eq : (∑ i : Fin (n * n), ∑ d ∈ (Icc 1 (n * n / 2)).filter (fun d => d ∣ i.val + 1), c d i (q i)) =
        ∑ d ∈ Icc 1 (n * n / 2), ∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), c d i (q i) := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib] at h1
    rw [hv_eq, hc_eq] at h1
    have h2 := Finset.sum_le_sum hband_valid
    rw [Finset.sum_sub_distrib] at h2
    linarith
  -- Identify ∑ u, ∑ v, ∑ M with totalCap!
  have hu_sum : ∑ i : Fin (n * n), u i = sumI rows := (sumI_eq_fin_sum rows hrowL).symm
  have hv_sum : ∑ s : Fin n × Fin n, v s = sumI cols := by
    have hbij : ∑ s : Fin n × Fin n, v s = ∑ k : Fin (n * n), nthD cols k.val 0 := by
      let e : Fin n × Fin n ≃ Fin (n * n) :=
        { toFun := fun s => ⟨n * s.1.val + s.2.val, by have := s.1.isLt; have := s.2.isLt; nlinarith⟩
          invFun := fun k => (⟨k.val / n, (Nat.div_lt_iff_lt_mul (by omega)).mpr k.isLt⟩,
                              ⟨k.val % n, Nat.mod_lt _ (by omega)⟩)
          left_inv := fun s => by
            have h2 := s.2.isLt
            ext
            · dsimp; rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, add_zero]
            · dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
          right_inv := fun k => by ext; dsimp; exact Nat.div_add_mod k.val n }
      exact Equiv.sum_comp e (fun k => nthD cols k.val 0)
    rw [hbij, ← sumI_eq_fin_sum cols hcolL]
  have hM_sum : ∑ d ∈ Icc 1 (n * n / 2), M d =
      sumElem (fun b => b.mX + b.mY) bands - parityBonus n sc phiL bands := by
    -- Split Icc 1 (N/2) into those in bands.map Band1.d and those not in it
    let D := (bands.map Band1.d).toFinset
    have hD_sub : D ⊆ Icc 1 (n * n / 2) := by
      intro d hd
      rw [List.mem_toFinset] at hd
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
      have hbc := all_mem hbands b hb
      simp only [checkBand, Bool.and_eq_true] at hbc
      exact Finset.mem_Icc.mpr ⟨decide_eq_true_eq.mp hbc.1.1.1.1.1.1.1.1.1.1,
                                decide_eq_true_eq.mp hbc.1.1.1.1.1.1.1.1.1.2⟩
    rw [← Finset.sum_sdiff hD_sub]
    have hin : ∑ d ∈ D, M d = sumElem (fun b => b.mX + b.mY) bands := by
      rw [List.sum_toFinset _ hnodup_d, sumElem_eq_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun b hb => ?_
      have hfb : findB b.d = some b := by
        have h1 : ∀ {l : List Band1}, (l.map Band1.d).Nodup → b ∈ l → l.find? (fun x => x.d == b.d) = some b := by
          intro l; induction l with
          | nil => intro _ h; exact nomatch h
          | cons a t ih =>
            intro hnd hm
            simp only [List.map_cons, List.nodup_cons] at hnd
            rcases List.mem_cons.mp hm with rfl | hmt
            · simp
            · have hne : a.d ≠ b.d := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hmt)
              simp [beq_false_of_ne hne, ih hnd.2 hmt]
        exact h1 hnodup_d hb
      simp [M, hfb]
    have hout : ∑ d ∈ Icc 1 (n * n / 2) \ D, M d = -parityBonus n sc phiL bands := by
      unfold parityBonus
      by_cases heven : n % 2 = 0
      · have hne_b : (n % 2 != 0) = false := by simp [heven]
        rw [hne_b]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sumElem_range_eq_fin]
        let g : Nat → Int := fun d =>
          if d >= 1 && (n * n / d) % 2 == 1 && !(bands.map Band1.d).any (fun bd => bd == d)
          then 2 * sc * nthD phiL d 0 else 0
        change ∑ d ∈ Icc 1 (n * n / 2) \ D, M d = -(∑ i : Fin (n * n / 2 + 1), g i.val)
        rw [Fin.sum_univ_eq_sum_range g]
        dsimp only [g]
        -- Rewrite sum over range (N/2 + 1) as sum over Icc 1 (N/2) \ D
        have h0 : (if (0 : Nat) >= 1 ∧ (n * n / 0) % 2 == 1 ∧ !(bands.map Band1.d).any (fun bd => bd == 0)
            then 2 * sc * nthD phiL 0 0 else 0) = 0 := by simp
        have hrg : (∑ d ∈ Finset.range (n * n / 2 + 1),
            if d >= 1 && (n * n / d) % 2 == 1 && !(bands.map Band1.d).any (fun bd => bd == d)
            then 2 * sc * nthD phiL d 0 else 0) =
            ∑ d ∈ Icc 1 (n * n / 2) \ D,
              if (n * n / d) % 2 = 1 then 2 * sc * (d.totient : Int) else 0 := by
          have hsub' : Icc 1 (n * n / 2) \ D ⊆ Finset.range (n * n / 2 + 1) := by
            intro d hd
            have hmem := (Finset.mem_sdiff.mp hd).1
            simp only [Finset.mem_Icc, Finset.mem_range] at hmem ⊢; omega
          rw [← Finset.sum_subset hsub']
          · refine Finset.sum_congr rfl fun d hd => ?_
            have h1 := (Finset.mem_sdiff.mp hd).1
            have h2 := (Finset.mem_sdiff.mp hd).2
            have hd1 : d ≥ 1 := (Finset.mem_Icc.mp h1).1
            have hnot_any : (bands.map Band1.d).any (fun bd => bd == d) = false := by
              cases h : (bands.map Band1.d).any (fun bd => bd == d) with
              | false => rfl
              | true =>
                obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp h
                exact absurd (List.mem_toFinset.mpr ((eq_of_beq hxe) ▸ hx)) h2
            rw [hnot_any, hphi d h1]
            by_cases hodd : (n * n / d) % 2 = 1
            · simp [hd1, hodd]
            · simp [hd1, hodd]
          · intro d hd hnot
            simp only [Finset.mem_range] at hd
            by_cases hd0 : d = 0
            · subst hd0; simp
            · have hin_icc : d ∈ Icc 1 (n * n / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              have hin_D : d ∈ D := by
                by_contra hnd; exact hnot (Finset.mem_sdiff.mpr ⟨hin_icc, hnd⟩)
              have hany : (bands.map Band1.d).any (fun bd => bd == d) = true :=
                List.any_eq_true.mpr ⟨d, List.mem_toFinset.mp hin_D, beq_self_eq_true d⟩
              simp [hany]
        rw [hrg, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hnotD : d ∉ D := (Finset.mem_sdiff.mp hd).2
        have hfb : findB d = none := by
          cases h : findB d with
          | none => rfl
          | some b =>
            dsimp only [findB] at h
            have hbm := List.mem_of_find?_eq_some h
            have hbd_b : (b.d == d) = true := List.find?_some (p := fun x : Band1 => x.d == d) h
            have hbd := eq_of_beq hbd_b
            exact absurd (List.mem_toFinset.mpr (hbd ▸ List.mem_map_of_mem hbm)) hnotD
        dsimp only [M]; rw [hfb]
        by_cases hodd : (n * n / d) % 2 = 1
        · simp [heven, hodd]
        · simp [heven, hodd]
      · have hne_b : (n % 2 != 0) = true := by rw [bne_iff_ne]; exact heven
        rw [hne_b]; simp only [↓reduceIte, neg_zero]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hnotD : d ∉ D := (Finset.mem_sdiff.mp hd).2
        have hfb : findB d = none := by
          cases h : findB d with
          | none => rfl
          | some b =>
            dsimp only [findB] at h
            have hbd_b : (b.d == d) = true := List.find?_some (p := fun x : Band1 => x.d == d) h
            exact absurd (List.mem_toFinset.mpr ((eq_of_beq hbd_b) ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some h))) hnotD
        simp [M, hfb, heven]
    rw [hin, hout]; ring
  rw [hu_sum, hv_sum, hM_sum] at h4sc
  unfold totalCap at hcap
  have htot_lt : 4 * sc * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : Int) <
      4 * sc * ((target : Int) + 1) := by linarith only [h4sc, hcap]
  have h4s : (0 : Int) < 4 * sc := by omega
  have hlt_int : (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : Int) < (target : Int) + 1 :=
    lt_of_mul_lt_mul_left htot_lt (le_of_lt h4s)
  omega

/-- **`D_4` Fundamental Domain Reduction (All `n`)**:
Given any bijection `q : Fin (n*n) ≃ Fin n × Fin n` and any label `lbl : Fin (n*n)`,
there exists a `D_4`-equivalent bijection `q'` with the **exact same `OMA.S_oeis_a261177.val n`**
such that `q' lbl` lies in the upper-left fundamental triangle
`(q' lbl).1.val ≤ (q' lbl).2.val ∧ (q' lbl).2.val < (n + 1) / 2`. -/
theorem exists_d4_in_fd {n : Nat} (q : Fin (n * n) ≃ Fin n × Fin n) (lbl : Fin (n * n)) :
    ∃ q' : Fin (n * n) ≃ Fin n × Fin n,
      OMA.S_oeis_a261177.val n (fun s => (q'.symm s).val + 1) =
      OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) ∧
      (q' lbl).1.val ≤ (q' lbl).2.val ∧ (q' lbl).2.val < (n + 1) / 2 := by
  let flipFin : Equiv.Perm (Fin n) :=
    { toFun := fun k => ⟨n - 1 - k.val, by have := k.isLt; omega⟩
      invFun := fun k => ⟨n - 1 - k.val, by have := k.isLt; omega⟩
      left_inv := fun k => by ext; dsimp; have := k.isLt; omega
      right_inv := fun k => by ext; dsimp; have := k.isLt; omega }
  let flipRow : Equiv.Perm (Fin n × Fin n) :=
    { toFun := fun s => (flipFin s.1, s.2)
      invFun := fun s => (flipFin s.1, s.2)
      left_inv := fun s => Prod.ext (flipFin.left_inv s.1) rfl
      right_inv := fun s => Prod.ext (flipFin.right_inv s.1) rfl }
  let flipCol : Equiv.Perm (Fin n × Fin n) :=
    { toFun := fun s => (s.1, flipFin s.2)
      invFun := fun s => (s.1, flipFin s.2)
      left_inv := fun s => Prod.ext rfl (flipFin.left_inv s.2)
      right_inv := fun s => Prod.ext rfl (flipFin.right_inv s.2) }
  let swapRC : Equiv.Perm (Fin n × Fin n) := Equiv.prodComm (Fin n) (Fin n)
  let σ1 : Equiv.Perm (Fin n × Fin n) := if (q lbl).1.val < (n + 1) / 2 then Equiv.refl _ else flipRow
  let σ2 : Equiv.Perm (Fin n × Fin n) := if (σ1 (q lbl)).2.val < (n + 1) / 2 then Equiv.refl _ else flipCol
  let σ3 : Equiv.Perm (Fin n × Fin n) := if (σ2 (σ1 (q lbl))).1.val ≤ (σ2 (σ1 (q lbl))).2.val then Equiv.refl _ else swapRC
  let σ : Equiv.Perm (Fin n × Fin n) := (σ1.trans σ2).trans σ3
  let q' : Fin (n * n) ≃ Fin n × Fin n := q.trans σ
  have hflip_dist : ∀ (a b : Fin n), ((flipFin a).val : Int) - (flipFin b).val = -((a.val : Int) - b.val) := by
    intro a b; dsimp [flipFin]; have := a.isLt; have := b.isLt; omega
  have hiso_fr : ∀ s t, (((flipRow s).1.val : Int) - (flipRow t).1.val) ^ 2 + (((flipRow s).2.val : Int) - (flipRow t).2.val) ^ 2 =
      ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2 := by
    intro s t; dsimp only [flipRow, Equiv.coe_fn_mk]; rw [hflip_dist s.1 t.1]; ring
  have hiso_fc : ∀ s t, (((flipCol s).1.val : Int) - (flipCol t).1.val) ^ 2 + (((flipCol s).2.val : Int) - (flipCol t).2.val) ^ 2 =
      ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2 := by
    intro s t; dsimp only [flipCol, Equiv.coe_fn_mk]; rw [hflip_dist s.2 t.2]; ring
  have hiso_sw : ∀ s t, (((swapRC s).1.val : Int) - (swapRC t).1.val) ^ 2 + (((swapRC s).2.val : Int) - (swapRC t).2.val) ^ 2 =
      ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2 := by
    intro s t; dsimp [swapRC]; ring
  have hiso_σ : ∀ s t, (((σ s).1.val : Int) - (σ t).1.val) ^ 2 + (((σ s).2.val : Int) - (σ t).2.val) ^ 2 =
      ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2 := by
    have step : ∀ (τ : Equiv.Perm (Fin n × Fin n)),
        (∀ s t, (((τ s).1.val : Int) - (τ t).1.val) ^ 2 + (((τ s).2.val : Int) - (τ t).2.val) ^ 2 =
          ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2) →
        ∀ (p : Prop) [Decidable p] s t,
          ((((if p then Equiv.refl _ else τ) s).1.val : Int) - ((if p then Equiv.refl _ else τ) t).1.val) ^ 2 +
          ((((if p then Equiv.refl _ else τ) s).2.val : Int) - ((if p then Equiv.refl _ else τ) t).2.val) ^ 2 =
          ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2 := by
      intro τ hτ p _ s t
      split_ifs
      · rfl
      · exact hτ s t
    intro s t
    dsimp only [σ, Equiv.trans_apply]
    rw [step swapRC hiso_sw _ _ _, step flipCol hiso_fc _ _ _, step flipRow hiso_fr _ _ _]
  have hiso_symm : ∀ s t, (((σ.symm s).1.val : Int) - (σ.symm t).1.val) ^ 2 + (((σ.symm s).2.val : Int) - (σ.symm t).2.val) ^ 2 =
      ((s.1.val : Int) - t.1.val) ^ 2 + ((s.2.val : Int) - t.2.val) ^ 2 := by
    intro s t
    have h := hiso_σ (σ.symm s) (σ.symm t)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  have hval_eq : OMA.S_oeis_a261177.val n (fun s => (q'.symm s).val + 1) =
      OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) := by
    have hcomp : (fun s => (q'.symm s).val + 1) = (fun s => (q.symm s).val + 1) ∘ σ.symm := rfl
    rw [hcomp]
    exact DelacorteSymmetry.val_spatial_isometry σ.symm hiso_symm (fun s => (q.symm s).val + 1)
  have hr1 : (σ1 (q lbl)).1.val < (n + 1) / 2 := by
    dsimp only [σ1]; split_ifs with h
    · exact h
    · dsimp only [flipRow, flipFin, Equiv.coe_fn_mk]
      have := (q lbl).1.isLt; omega
  have hr2 : (σ2 (σ1 (q lbl))).1.val < (n + 1) / 2 := by
    dsimp only [σ2]; split_ifs <;> simpa [flipCol] using hr1
  have hc2 : (σ2 (σ1 (q lbl))).2.val < (n + 1) / 2 := by
    dsimp only [σ2]; split_ifs with h
    · exact h
    · dsimp only [flipCol, flipFin, Equiv.coe_fn_mk]
      have := (σ1 (q lbl)).2.isLt; omega
  refine ⟨q', hval_eq, ?_, ?_⟩
  · dsimp only [q', σ, Equiv.trans_apply, σ3]; split_ifs with h
    · exact h
    · dsimp [swapRC]; omega
  · dsimp only [q', σ, Equiv.trans_apply, σ3]; split_ifs with h
    · exact hc2
    · dsimp [swapRC]; exact hr2

end DelacorteS1Bridge
