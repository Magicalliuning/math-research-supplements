import UnboundedSig
import NonzeroFlow

/-!
# General modular obstructions, 9-locking/LTE/repunit exclusions, and modular DAG nz-bounds
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-29).
Does not modify any previously verified module.

Extends `UnboundedSig.lean` beyond `c = 0` divisibility to nonzero residue
obstructions and acyclic residue-set (DAG) bounds:
1. **Guarded-prefix modular DAG theorem (`guarded_mod_dag_bounds_nz`)**: if
   `a i % q ∈ P` eventually and `P` admits a bounded rank `≤ R` strictly
   increasing along every guarded-prefix transition `c → (10^t * (10 * c + d)) % q`
   (`1 ≤ d ≤ 9`), then every late term `a i` has at most `L + 1 + R` nonzero
   decimal digits.
2. **9-locking coprime obstruction (`no_eventually_mod_9m_mul_m`,
   `greedy_no_eventually_mod_9m_mul_m`)**: for EVERY `m` coprime to `10` with
   `¬ (m ∣ 9)` (including `m = 7` and every prime `p ≥ 7`) and EVERY `c` with
   `m ∣ c`, `a i % (9 * m)` cannot eventually equal `c % (9 * m)`.
3. **Repunit obstruction (`greedy_no_eventually_repunit_mul_m`)**: for every
   `k ≥ 2`, every `m ∣ (10^k - 1)` with `¬ (m ∣ 9)`, and every `c` with `m ∣ c`,
   `a i % (10^k - 1)` cannot eventually equal `c % (10^k - 1)`.
4. **3-adic LTE obstruction (`no_eventually_mod_27_mul_3`,
   `greedy_no_eventually_mod_27_mul_3`, `greedy_div3_forces_mod27_oscillation`)**:
   for EVERY `c` with `3 ∣ c`, `a i % 27` cannot eventually equal `c % 27`.
   Thus eventual `3 ∣ a i` forces `a i % 27` to oscillate indefinitely.
5. **Mod-21, mod-63, and mod-99 exclusions (`no_eventually_mod_21_mul_7`,
   `greedy_div7_forces_mod3_oscillation`, `greedy_div7_avoid_mod3_bounds_nz`,
   `greedy_mod9_const_rules_out_mod7_0_and_4`,
   `greedy_no_eventually_mod99_ne10`)**:
   - Eventual `7 ∣ a i` forces `a i % 3` to oscillate (and avoiding any residue
     mod `3` forces bounded nonzero digits `nz (a i) ≤ L + 2`).
   - Eventual constancy of `a i % 9` rules out both `a i % 7 = 0` and `a i % 7 = 4`.
   - Modulo `99`, 90 of the 99 residue classes (`c % 11 ≠ 10`) are excluded.
-/

namespace Sum301.ModObstructions
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.UnboundedSig
open Sum301.NonzeroFlow
open scoped Classical

private theorem V_replicate_zero' (k : ℕ) : V (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp [V]
  | succ k ih =>
    rw [List.replicate_succ', concat, ih]
    simp [V]

private theorem prefix_val_pos' {x : ℕ} (hx : 0 < x) {w t : List ℕ}
    (hw : w ≠ []) (he : D x = w ++ t) : 0 < V w := by
  obtain ⟨d, u, hd, hnz⟩ := starts hx
  cases w with
  | nil => exact (hw rfl).elim
  | cons b bs =>
    have hb : b = d := by
      rw [he] at hd
      exact (List.cons.inj hd).1
    have hbnz : b ≠ 0 := hb ▸ hnz
    have hconcat : V (b :: bs) = V bs + 10 ^ bs.length * V [b] := by
      simpa using concat [b] bs
    have hVb : V [b] = b := by simp [V]
    rw [hconcat, hVb]
    have hpow : 0 < 10 ^ bs.length := by positivity
    have hpos : 0 < 10 ^ bs.length * b := Nat.mul_pos hpow (Nat.pos_of_ne_zero hbnz)
    omega

private theorem list_eq_replicate_zero' {l : List ℕ} (h : ∀ c ∈ l, c = 0) :
    l = List.replicate l.length 0 := by
  induction l with
  | nil => simp
  | cons d t ih =>
    have hd : d = 0 := h d (List.mem_cons_self ..)
    have ht : t = List.replicate t.length 0 := ih (fun c hc => h c (List.mem_cons_of_mem d hc))
    rw [hd, List.length_cons, List.replicate_succ]
    exact congrArg (0 :: ·) ht

private theorem nz_eq_card_pos (w : List ℕ) :
    (w.filter (· ≠ 0)).length =
      ((Finset.range w.length).filter (fun p => w.getD p 0 ≠ 0)).card := by
  induction w with
  | nil => simp
  | cons d t ih =>
    have hsplit : (Finset.range (t.length + 1)).filter (fun p => (d :: t).getD p 0 ≠ 0) =
        (if d ≠ 0 then {0} else ∅) ∪
          ((Finset.range t.length).filter (fun p => t.getD p 0 ≠ 0)).image Nat.succ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      cases p with
      | zero =>
        by_cases hd : d ≠ 0 <;> simp [hd]
      | succ k =>
        by_cases hd : d ≠ 0
        · simp [if_pos hd]
        · simp [if_neg hd]
    have hdisj : Disjoint (if d ≠ 0 then ({0} : Finset ℕ) else ∅)
        (((Finset.range t.length).filter (fun p => t.getD p 0 ≠ 0)).image Nat.succ) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      by_cases hd : d ≠ 0
      · rw [if_pos hd] at hx; simp at hx
      · rw [if_neg hd] at hx; simp at hx
    rw [List.length_cons, hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Nat.succ_injective, List.filter_cons]
    by_cases hd : d ≠ 0
    · rw [if_pos hd, Finset.card_singleton]
      simp only [decide_eq_true hd, ↓reduceIte, List.length_cons, ih]
      omega
    · rw [if_neg hd, Finset.card_empty, Nat.zero_add]
      simp only [decide_eq_false hd, Bool.false_eq_true, ↓reduceIte, ih]

/-- Guarded-prefix modular DAG theorem: if `a i % q ∈ P` for all `i ≥ N` on a
`Valid ∧ Guarded` sequence and `rank` is bounded by `R` on `P` while strictly
increasing along every transition `c → (10^t * (10 * c + d)) % q` (`1 ≤ d ≤ 9`)
within `P`, then every late term `a i` (`i ≥ max r N`) has at most `L + 1 + R`
nonzero decimal digits. -/
theorem guarded_mod_dag_bounds_nz {a : ℕ → ℕ} {r q N R : ℕ}
    {P : ℕ → Prop} {rank : ℕ → ℕ}
    (ha : Valid a) (cut : Guarded a r)
    (hP : ∀ i ≥ N, P (a i % q))
    (hbound : ∀ c, P c → rank c ≤ R)
    (hinc : ∀ c, P c → ∀ d, 1 ≤ d → d < 10 → ∀ t,
      P ((10 ^ t * (10 * c + d)) % q) →
      rank c < rank ((10 ^ t * (10 * c + d)) % q)) :
    let S := max r N
    let L := (Finset.range S).sup (fun t => (D (a t)).length)
    ∀ i ≥ S, nz (a i) ≤ L + 1 + R := by
  intro S L i hi
  let w := D (a i)
  let allNz := (Finset.range w.length).filter (fun p => w.getD p 0 ≠ 0)
  let lowNz := allNz.filter (fun p => p ≤ L)
  let hiNz := allNz.filter (fun p => L < p)
  have hpart : allNz.card = lowNz.card + hiNz.card := by
    have hdisj : Disjoint lowNz hiNz := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      omega
    have hunion : lowNz ∪ hiNz = allNz := by
      ext p
      simp only [Finset.mem_union, lowNz, hiNz, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hle : p ≤ L <;> [exact Or.inl ⟨h, hle⟩; exact Or.inr ⟨h, by omega⟩]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hlow : lowNz.card ≤ L + 1 := by
    have hsub : lowNz ⊆ Finset.range (L + 1) := by
      intro p hp
      have hle : p ≤ L := (Finset.mem_filter.mp hp).2
      exact Finset.mem_range.mpr (by omega)
    exact (Finset.card_le_card hsub).trans (by simp)
  -- For every `p ∈ hiNz`, `V (w.take p)` is a late term, hence `P (V (w.take p) % q)`.
  have hmem_P : ∀ p ∈ hiNz, P (V (w.take p) % q) := by
    intro p hp
    have hp_all := (Finset.mem_filter.mp hp).1
    have hLp : L < p := (Finset.mem_filter.mp hp).2
    have hplen : p < w.length := Finset.mem_range.mp (Finset.mem_filter.mp hp_all).1
    have hpnz : w[p]'hplen ≠ 0 := by
      have h := (Finset.mem_filter.mp hp_all).2
      rwa [getD_zero_eq hplen] at h
    have hu_len : (w.take p).length = p := by
      rw [List.length_take, min_eq_left hplen.le]
    have hu_ne : w.take p ≠ [] := by
      intro h; rw [h] at hu_len; simp at hu_len; omega
    have hsplit : D (a i) = w.take p ++ w[p]'hplen :: w.drop (p + 1) := by
      have h1 := (List.take_append_drop p w).symm
      rw [List.drop_eq_getElem_cons hplen] at h1
      exact h1
    have hpos : 0 < V (w.take p) := prefix_val_pos' (ha.1 i) hu_ne hsplit
    have hD : D (V (w.take p)) = w.take p := digits_of_prefix_val (ha.1 i) hu_ne hsplit
    have hsplit' : D (a i) = D (V (w.take p)) ++ w[p]'hplen :: w.drop (p + 1) := by rwa [hD]
    obtain ⟨l, _, hl⟩ := cut i ((le_max_left r N).trans hi) (V (w.take p)) (w[p]'hplen)
      (w.drop (p + 1)) hpos hpnz hsplit'
    have hl_ge : S ≤ l := by
      by_contra! hlt
      have hle : (D (a l)).length ≤ L :=
        Finset.le_sup (f := fun t => (D (a t)).length) (Finset.mem_range.mpr hlt)
      rw [hl, hD, hu_len] at hle
      omega
    rw [← hl]
    exact hP l ((le_max_right r N).trans hl_ge)
  -- Local step: from any `p ∈ hiNz` to either the next element in `hiNz` or the end `a i`.
  have hstep : ∀ p ∈ hiNz,
      (∀ p' ∈ hiNz, p' ≤ p) ∧ rank (V (w.take p) % q) < rank (a i % q) ∨
      ∃ p' ∈ hiNz, p < p' ∧ (∀ p'' ∈ hiNz, p < p'' → p' ≤ p'') ∧
        rank (V (w.take p) % q) < rank (V (w.take p') % q) := by
    intro p hp
    have hp_all := (Finset.mem_filter.mp hp).1
    have hLp : L < p := (Finset.mem_filter.mp hp).2
    have hplen : p < w.length := Finset.mem_range.mp (Finset.mem_filter.mp hp_all).1
    have hpnz : w[p]'hplen ≠ 0 := by
      have h := (Finset.mem_filter.mp hp_all).2
      rwa [getD_zero_eq hplen] at h
    have hd_lt : w[p]'hplen < 10 :=
      Nat.digits_lt_base (by decide : 1 < 10)
        (List.mem_reverse.mp (List.getElem_mem hplen))
    have hPp : P (V (w.take p) % q) := hmem_P p hp
    let rest := w.drop (p + 1)
    have hsplit : D (a i) = w.take p ++ w[p]'hplen :: rest := by
      have h1 := (List.take_append_drop p w).symm
      rw [List.drop_eq_getElem_cons hplen] at h1
      exact h1
    by_cases hgt : (hiNz.filter (fun p' => p < p')).Nonempty
    · right
      let p' := (hiNz.filter (fun p' => p < p')).min' hgt
      have hp'_mem := Finset.mem_filter.mp (Finset.min'_mem _ hgt)
      have hp'_in : p' ∈ hiNz := hp'_mem.1
      have hp_lt_p' : p < p' := hp'_mem.2
      have hp'_min : ∀ p'' ∈ hiNz, p < p'' → p' ≤ p'' := fun p'' h1 h2 =>
        Finset.min'_le _ p'' (Finset.mem_filter.mpr ⟨h1, h2⟩)
      have hp'_len : p' < w.length :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp'_in).1).1
      let z := (w.drop (p + 1)).take (p' - (p + 1))
      have hz_len : z.length = p' - (p + 1) := by
        simp [z, List.length_take, List.length_drop]; omega
      have hz_zero : ∀ c ∈ z, c = 0 := by
        intro c hc
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
        have hidx_lt : idx < p' - (p + 1) := by omega
        have hpos_lt : p + 1 + idx < w.length := by omega
        have hget : z[idx]'hidx = w[p + 1 + idx]'hpos_lt := by
          simp [z, List.getElem_take, List.getElem_drop]
        rw [hget]
        by_contra hnz
        have hmem_hi : p + 1 + idx ∈ hiNz := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hpos_lt, ?_⟩, by omega⟩
          rwa [getD_zero_eq hpos_lt]
        have := hp'_min _ hmem_hi (by omega)
        omega
      have hz_rep : z = List.replicate z.length 0 := list_eq_replicate_zero' hz_zero
      have htake_p' : w.take p' = (w.take p ++ [w[p]'hplen]) ++ z := by
        have h1 : w.take p' = w.take (p + 1) ++ z := by
          have := (List.take_append_drop (p + 1) (w.take p')).symm
          rw [List.take_take, min_eq_left (by omega : p + 1 ≤ p')] at this
          have h2 : (w.take p').drop (p + 1) = z := by
            rw [List.drop_take]
          rwa [h2] at this
        have h2 : w.take (p + 1) = w.take p ++ [w[p]'hplen] := by
          have htp_len : (w.take p).length = p := by
            rw [List.length_take, min_eq_left hplen.le]
          conv_lhs => rw [show w = w.take p ++ w[p]'hplen :: rest from hsplit]
          rw [List.take_append, htp_len, List.take_of_length_le (by rw [htp_len]; omega)]
          simp
        rw [h1, h2]
      have hval_p' : V (w.take p') = 10 ^ z.length * (10 * V (w.take p) + w[p]'hplen) := by
        rw [htake_p', concat, hz_rep, V_replicate_zero', List.length_replicate,
          Nat.zero_add, concat]
        have hVd : V [w[p]'hplen] = w[p]'hplen := by simp [V]
        rw [hVd, List.length_singleton, pow_one]
        linarith
      have hcong : V (w.take p') % q =
          (10 ^ z.length * (10 * (V (w.take p) % q) + w[p]'hplen)) % q := by
        rw [hval_p', Nat.mul_mod, Nat.mul_mod (10 ^ z.length),
          Nat.add_mod (10 * V (w.take p)), Nat.add_mod (10 * (V (w.take p) % q)),
          Nat.mul_mod 10 (V (w.take p)), Nat.mul_mod 10 (V (w.take p) % q), Nat.mod_mod]
      have hPp' : P ((10 ^ z.length * (10 * (V (w.take p) % q) + w[p]'hplen)) % q) := by
        rw [← hcong]; exact hmem_P p' hp'_in
      refine ⟨p', hp'_in, hp_lt_p', hp'_min, ?_⟩
      rw [hcong]
      exact hinc _ hPp _ (Nat.pos_of_ne_zero hpnz) hd_lt z.length hPp'
    · left
      have hmax : ∀ p' ∈ hiNz, p' ≤ p := by
        intro p' hp'
        by_contra! hlt
        exact hgt ⟨p', Finset.mem_filter.mpr ⟨hp', hlt⟩⟩
      have hrest_zero : ∀ c ∈ rest, c = 0 := by
        intro c hc
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
        have hpos_lt : p + 1 + idx < w.length := by
          simp only [rest, List.length_drop] at hidx; omega
        have hget : rest[idx]'hidx = w[p + 1 + idx]'hpos_lt := by
          simp [rest, List.getElem_drop]
        rw [hget]
        by_contra hnz
        have hmem_hi : p + 1 + idx ∈ hiNz := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hpos_lt, ?_⟩, by omega⟩
          rwa [getD_zero_eq hpos_lt]
        have := hmax _ hmem_hi
        omega
      have hrep : rest = List.replicate rest.length 0 := list_eq_replicate_zero' hrest_zero
      have hval_ai : a i = 10 ^ rest.length * (10 * V (w.take p) + w[p]'hplen) := by
        have h1 := congrArg V hsplit
        have hcons : w.take p ++ w[p]'hplen :: rest = (w.take p ++ [w[p]'hplen]) ++ rest := by
          rw [List.append_assoc]; rfl
        rw [eval_digits, hcons, concat, hrep, V_replicate_zero', List.length_replicate,
          Nat.zero_add, concat] at h1
        have hVd : V [w[p]'hplen] = w[p]'hplen := by simp [V]
        rw [hVd, List.length_singleton, pow_one] at h1
        linarith
      have hcong : a i % q =
          (10 ^ rest.length * (10 * (V (w.take p) % q) + w[p]'hplen)) % q := by
        rw [hval_ai, Nat.mul_mod, Nat.mul_mod (10 ^ rest.length),
          Nat.add_mod (10 * V (w.take p)), Nat.add_mod (10 * (V (w.take p) % q)),
          Nat.mul_mod 10 (V (w.take p)), Nat.mul_mod 10 (V (w.take p) % q), Nat.mod_mod]
      have hPai : P ((10 ^ rest.length * (10 * (V (w.take p) % q) + w[p]'hplen)) % q) := by
        rw [← hcong]; exact hP i ((le_max_right r N).trans hi)
      refine ⟨hmax, ?_⟩
      rw [hcong]
      exact hinc _ hPp _ (Nat.pos_of_ne_zero hpnz) hd_lt rest.length hPai
  -- Strong downward induction shows `rank (V (w.take p) % q)` is strictly increasing on `hiNz`
  -- and strictly below `rank (a i % q) ≤ R`.
  have hmono_and_lt : ∀ d : ℕ, ∀ p ∈ hiNz, w.length - p = d →
      rank (V (w.take p) % q) < rank (a i % q) ∧
      ∀ p' ∈ hiNz, p < p' → rank (V (w.take p) % q) < rank (V (w.take p') % q) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro p hp hd
      rcases hstep p hp with ⟨hmax, hlt_ai⟩ | ⟨p', hp', hpp', hmin, hlt_p'⟩
      · exact ⟨hlt_ai, fun p' hp' hlt => (lt_irrefl _ (hlt.trans_le (hmax p' hp'))).elim⟩
      · have hp'_lt : p' < w.length :=
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp').1).1
        have hrec := ih (w.length - p') (by omega) p' hp' rfl
        refine ⟨hlt_p'.trans hrec.1, ?_⟩
        intro p'' hp'' hpp''
        rcases lt_or_eq_of_le (hmin p'' hp'' hpp'') with hlt'' | rfl
        · exact hlt_p'.trans (hrec.2 p'' hp'' hlt'')
        · exact hlt_p'
  have hhi_card : hiNz.card ≤ R := by
    let f : ℕ → ℕ := fun p => rank (V (w.take p) % q)
    have hmap : hiNz.image f ⊆ Finset.range R := by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      have hlt := (hmono_and_lt (w.length - p) p hp rfl).1
      have hle : rank (a i % q) ≤ R := hbound _ (hP i ((le_max_right r N).trans hi))
      exact Finset.mem_range.mpr (hlt.trans_le hle)
    have hinj : Set.InjOn f ↑hiNz := by
      intro p1 hp1 p2 hp2 heq
      rcases lt_trichotomy p1 p2 with h12 | rfl | h21
      · exact ((hmono_and_lt (w.length - p1) p1 hp1 rfl).2 p2 hp2 h12).ne heq |> False.elim
      · rfl
      · exact ((hmono_and_lt (w.length - p2) p2 hp2 rfl).2 p1 hp1 h21).ne heq.symm |> False.elim
    have hc := Finset.card_le_card hmap
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hc
    exact hc
  rw [nz_eq_D]
  change (w.filter (· ≠ 0)).length ≤ L + 1 + R
  rw [nz_eq_card_pos]
  change allNz.card ≤ L + 1 + R
  omega

/-! ### 9-locking coprime, repunit, 3-adic LTE, mod-21, mod-63, and mod-99 obstructions -/

private theorem pow10_mod9 (t : ℕ) : 10 ^ t % 9 = 1 := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem pow10_mod3 (t : ℕ) : 10 ^ t % 3 = 1 := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem pow10_mod27 (t : ℕ) :
    10 ^ t % 27 = if t % 3 = 0 then 1 else if t % 3 = 1 then 10 else 19 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private theorem pow10_mod11 (t : ℕ) :
    10 ^ t % 11 = if t % 2 = 0 then 1 else 10 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private theorem digit_eq_nine_of_mod9 {c d t : ℕ} (hd1 : 1 ≤ d) (hd2 : d < 10)
    (h : (10 ^ t * (10 * c + d)) % 9 = c % 9) : d = 9 := by
  rw [Nat.mul_mod, pow10_mod9, one_mul, Nat.mod_mod] at h
  omega

/-- 9-locking coprime obstruction: for EVERY `m` coprime to `10` with `¬ (m ∣ 9)`
(including `m = 7` and every prime `p ≥ 7`) and EVERY `c` with `m ∣ c`,
`a i % (9 * m)` cannot eventually equal `c % (9 * m)`. -/
theorem no_eventually_mod_9m_mul_m {a : ℕ → ℕ} {r m c : ℕ}
    (ha : Valid a) (cut : Guarded a r)
    (hcop : Nat.Coprime m 10) (hnd9 : ¬ (m ∣ 9)) (hmc : m ∣ c) (N : ℕ) :
    ∃ i ≥ N, a i % (9 * m) ≠ c % (9 * m) := by
  apply no_eventually_const_mod_of_no_digit_sol ha cut
  intro d hd1 hd2 t heq
  have h9 : (10 ^ t * (10 * c + d)) % 9 = c % 9 := by
    have h1 := congrArg (· % 9) heq
    rwa [Nat.mod_mod_of_dvd _ (dvd_mul_right 9 m),
      Nat.mod_mod_of_dvd _ (dvd_mul_right 9 m)] at h1
  have hd9 : d = 9 := digit_eq_nine_of_mod9 hd1 hd2 h9
  subst hd9
  have hm : (10 ^ t * (10 * c + 9)) % m = c % m := by
    have h1 := congrArg (· % m) heq
    rwa [Nat.mod_mod_of_dvd _ (dvd_mul_left m 9),
      Nat.mod_mod_of_dvd _ (dvd_mul_left m 9)] at h1
  rw [Nat.mod_eq_zero_of_dvd hmc] at hm
  have hdvd1 : m ∣ 10 ^ t * (10 * c + 9) := Nat.dvd_of_mod_eq_zero hm
  have hdvd2 : m ∣ 10 * c + 9 := (hcop.pow_right t).dvd_of_dvd_mul_left hdvd1
  have hdvd3 : m ∣ 9 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hmc 10)).mp hdvd2
  exact hnd9 hdvd3

theorem greedy_no_eventually_mod_9m_mul_m {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {m c : ℕ} (hcop : Nat.Coprime m 10) (hnd9 : ¬ (m ∣ 9)) (hmc : m ∣ c) (N : ℕ) :
    ∃ i ≥ N, a i % (9 * m) ≠ c % (9 * m) :=
  let hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  no_eventually_mod_9m_mul_m hv (Inventory.guards ha hv) hcop hnd9 hmc N

/-- Repunit obstruction: for every `k ≥ 2`, every divisor `m ∣ (10^k - 1)` not
dividing `9`, and every `c` with `m ∣ c`, `a i % (10^k - 1)` cannot eventually
equal `c % (10^k - 1)`. -/
theorem greedy_no_eventually_repunit_mul_m {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {k m c : ℕ} (hk : 2 ≤ k) (hmdvd : m ∣ 10 ^ k - 1) (hnd9 : ¬ (m ∣ 9)) (hmc : m ∣ c) (N : ℕ) :
    ∃ i ≥ N, a i % (10 ^ k - 1) ≠ c % (10 ^ k - 1) := by
  have h9dvd : 9 ∣ 10 ^ k - 1 := by
    have hpow := pow10_mod9 k
    have hge : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
    omega
  have hcop_rep : Nat.Coprime (10 ^ k - 1) 10 := by
    have hge : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
    have h1 : Nat.gcd (10 ^ k - 1) 10 ∣ 10 ^ k := by
      have hk1 : 1 ≤ k := by omega
      exact (Nat.gcd_dvd_right _ _).trans (dvd_pow_self 10 (by omega))
    have h2 : Nat.gcd (10 ^ k - 1) 10 ∣ 10 ^ k - 1 := Nat.gcd_dvd_left _ _
    have h3 : Nat.gcd (10 ^ k - 1) 10 ∣ 1 := by
      have hsub := Nat.dvd_sub h1 h2
      simpa [Nat.sub_sub_self hge] using hsub
    exact Nat.eq_one_of_dvd_one h3
  have hcop : Nat.Coprime m 10 := hcop_rep.coprime_dvd_left hmdvd
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  apply no_eventually_const_mod_of_no_digit_sol hv (Inventory.guards ha hv)
  intro d hd1 hd2 t heq
  have h9 : (10 ^ t * (10 * c + d)) % 9 = c % 9 := by
    have h1 := congrArg (· % 9) heq
    rwa [Nat.mod_mod_of_dvd _ h9dvd, Nat.mod_mod_of_dvd _ h9dvd] at h1
  have hd9 : d = 9 := digit_eq_nine_of_mod9 hd1 hd2 h9
  subst hd9
  have hm : (10 ^ t * (10 * c + 9)) % m = c % m := by
    have h1 := congrArg (· % m) heq
    rwa [Nat.mod_mod_of_dvd _ hmdvd, Nat.mod_mod_of_dvd _ hmdvd] at h1
  rw [Nat.mod_eq_zero_of_dvd hmc] at hm
  have hdvd1 : m ∣ 10 ^ t * (10 * c + 9) := Nat.dvd_of_mod_eq_zero hm
  have hdvd2 : m ∣ 10 * c + 9 := (hcop.pow_right t).dvd_of_dvd_mul_left hdvd1
  have hdvd3 : m ∣ 9 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hmc 10)).mp hdvd2
  exact hnd9 hdvd3

/-- 3-adic LTE obstruction modulo `27`: for EVERY `c` with `3 ∣ c`,
`a i % 27` cannot eventually equal `c % 27`. -/
theorem no_eventually_mod_27_mul_3 {a : ℕ → ℕ} {r c : ℕ}
    (ha : Valid a) (cut : Guarded a r) (hc3 : 3 ∣ c) (N : ℕ) :
    ∃ i ≥ N, a i % 27 ≠ c % 27 := by
  apply no_eventually_const_mod_of_no_digit_sol ha cut
  intro d hd1 hd2 t heq
  have h9 : (10 ^ t * (10 * c + d)) % 9 = c % 9 := by
    have h1 := congrArg (· % 9) heq
    rwa [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 27),
      Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 27)] at h1
  have hd9 : d = 9 := digit_eq_nine_of_mod9 hd1 hd2 h9
  subst hd9
  obtain ⟨k, rfl⟩ := hc3
  rw [Nat.mul_mod, pow10_mod27] at heq
  split_ifs at heq <;> omega

theorem greedy_no_eventually_mod_27_mul_3 {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {c : ℕ} (hc3 : 3 ∣ c) (N : ℕ) :
    ∃ i ≥ N, a i % 27 ≠ c % 27 :=
  let hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  no_eventually_mod_27_mul_3 hv (Inventory.guards ha hv) hc3 N

/-- If `3 ∣ a i` eventually on A301743, then `a i % 27` can never stabilize to
any constant residue modulo `27`. -/
theorem greedy_div3_forces_mod27_oscillation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N0 : ℕ} (h3 : ∀ i ≥ N0, 3 ∣ a i) (c N : ℕ) :
    ∃ i ≥ N, a i % 27 ≠ c % 27 := by
  by_cases hc3 : 3 ∣ c
  · exact greedy_no_eventually_mod_27_mul_3 ha hc3 N
  · refine ⟨max N N0, le_max_left N N0, ?_⟩
    intro heq
    have hmod3 : a (max N N0) % 3 = c % 3 := by
      have h1 := congrArg (· % 3) heq
      rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 27),
        Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 27)] at h1
    have hdiv := Nat.mod_eq_zero_of_dvd (h3 (max N N0) (le_max_right N N0))
    rw [hdiv] at hmod3
    exact hc3 (Nat.dvd_of_mod_eq_zero hmod3.symm)

/-- Mod-21 obstruction: for EVERY `c` with `7 ∣ c`, `a i % 21 ≠ c % 21` infinitely often. -/
theorem no_eventually_mod_21_mul_7 {a : ℕ → ℕ} {r c : ℕ}
    (ha : Valid a) (cut : Guarded a r) (hc7 : 7 ∣ c) (N : ℕ) :
    ∃ i ≥ N, a i % 21 ≠ c % 21 := by
  apply no_eventually_const_mod_of_no_digit_sol ha cut
  intro d hd1 hd2 t heq
  have h3 : (10 ^ t * (10 * c + d)) % 3 = c % 3 := by
    have h1 := congrArg (· % 3) heq
    rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 21),
      Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 21)] at h1
  rw [Nat.mul_mod, pow10_mod3, one_mul, Nat.mod_mod] at h3
  have hd3 : 3 ∣ d := by omega
  have h7 : (10 ^ t * (10 * c + d)) % 7 = c % 7 := by
    have h1 := congrArg (· % 7) heq
    rwa [Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 21),
      Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 21)] at h1
  rw [Nat.mod_eq_zero_of_dvd hc7] at h7
  have hdvd1 : 7 ∣ 10 ^ t * (10 * c + d) := Nat.dvd_of_mod_eq_zero h7
  have hdvd2 : 7 ∣ 10 * c + d :=
    ((by decide : Nat.Coprime 7 10).pow_right t).dvd_of_dvd_mul_left hdvd1
  have hd7 : 7 ∣ d := (Nat.dvd_add_right (dvd_mul_of_dvd_right hc7 10)).mp hdvd2
  omega

/-- If `7 ∣ a i` eventually on A301743, then `a i % 3` cannot stabilize to any
constant residue (`0`, `1`, or `2`). -/
theorem greedy_div7_forces_mod3_oscillation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N0 : ℕ} (h7 : ∀ i ≥ N0, 7 ∣ a i) (c N : ℕ) :
    ∃ i ≥ N, a i % 3 ≠ c % 3 := by
  by_contra! hconst
  let c21 := 7 * (c % 3)
  have hc7 : 7 ∣ c21 := dvd_mul_right 7 _
  have hc3 : c21 % 3 = c % 3 := by dsimp [c21]; omega
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  obtain ⟨i, hi, hne⟩ := no_eventually_mod_21_mul_7 hv (Inventory.guards ha hv) hc7 (max N N0)
  have hi7 : 7 ∣ a i := h7 i ((le_max_right N N0).trans hi)
  have hi3 : a i % 3 = c % 3 := hconst i ((le_max_left N N0).trans hi)
  apply hne
  omega

/-- Stronger DAG consequence under eventual `7 ∣ a i`: if `a i % 3` eventually
avoids even a single residue `bad < 3`, then `nz (a i)` is uniformly bounded! -/
theorem greedy_div7_avoid_mod3_bounds_nz {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N0 bad : ℕ} (hbad : bad < 3)
    (h7 : ∀ i ≥ N0, 7 ∣ a i) (havoid : ∀ i ≥ N0, a i % 3 ≠ bad) :
    let S := max 12 N0
    let L := (Finset.range S).sup (fun t => (D (a t)).length)
    ∀ i ≥ S, nz (a i) ≤ L + 2 := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  let P : ℕ → Prop := fun x => 7 ∣ x ∧ x % 3 ≠ bad
  let rank : ℕ → ℕ := fun x => (x % 3 + 3 - (bad + 1) % 3) % 3
  have hP : ∀ i ≥ N0, P (a i % 21) := by
    intro i hi
    refine ⟨?_, ?_⟩
    · have := h7 i hi; omega
    · have := havoid i hi; omega
  have hbound : ∀ c, P c → rank c ≤ 1 := by
    intro c hc
    have hne : c % 3 ≠ bad := hc.2
    dsimp [rank]
    omega
  have hinc : ∀ c, P c → ∀ d, 1 ≤ d → d < 10 → ∀ t,
      P ((10 ^ t * (10 * c + d)) % 21) →
      rank c < rank ((10 ^ t * (10 * c + d)) % 21) := by
    intro c hc d hd1 hd2 t hnext
    have h7next : 7 ∣ 10 ^ t * (10 * c + d) := by
      have := hnext.1; omega
    have h7cd : 7 ∣ 10 * c + d :=
      ((by decide : Nat.Coprime 7 10).pow_right t).dvd_of_dvd_mul_left h7next
    have h7d : 7 ∣ d := (Nat.dvd_add_right (dvd_mul_of_dvd_right hc.1 10)).mp h7cd
    have hd7 : d = 7 := by omega
    subst hd7
    have hmod3 : ((10 ^ t * (10 * c + 7)) % 21) % 3 = (c % 3 + 1) % 3 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 21), Nat.mul_mod, pow10_mod3, one_mul, Nat.mod_mod]
      omega
    have hne1 : c % 3 ≠ bad := hc.2
    have hne2 : ((10 ^ t * (10 * c + 7)) % 21) % 3 ≠ bad := hnext.2
    dsimp [rank]
    rw [hmod3] at hne2 ⊢
    generalize hc3_eq : c % 3 = r0 at hne1 hne2 ⊢
    have hr0 : r0 < 3 := by rw [← hc3_eq]; exact Nat.mod_lt c (by decide)
    interval_cases r0 <;> interval_cases bad <;> simp_all
  exact guarded_mod_dag_bounds_nz hv (Inventory.guards ha hv) hP hbound hinc

/-- Mod-63 obstruction: if `a i % 9` is eventually constant, then `a i % 7`
can eventually equal neither `0` nor `4`. -/
theorem greedy_mod9_const_rules_out_mod7_0_and_4 {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {c : ℕ} (hc7 : c % 7 = 0 ∨ c % 7 = 4) (N : ℕ) :
    ∃ i ≥ N, a i % 63 ≠ c % 63 := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  apply no_eventually_const_mod_of_no_digit_sol hv (Inventory.guards ha hv)
  intro d hd1 hd2 t heq
  have h9 : (10 ^ t * (10 * c + d)) % 9 = c % 9 := by
    have h1 := congrArg (· % 9) heq
    rwa [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 63),
      Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 63)] at h1
  have hd9 : d = 9 := digit_eq_nine_of_mod9 hd1 hd2 h9
  subst hd9
  have h7 : (10 ^ t * (10 * c + 9)) % 7 = c % 7 := by
    have h1 := congrArg (· % 7) heq
    rwa [Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 63),
      Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 63)] at h1
  rcases hc7 with h0 | h4
  · rw [h0] at h7
    have hd1' : 7 ∣ 10 ^ t * (10 * c + 9) := Nat.dvd_of_mod_eq_zero h7
    have hd2' : 7 ∣ 10 * c + 9 :=
      ((by decide : Nat.Coprime 7 10).pow_right t).dvd_of_dvd_mul_left hd1'
    omega
  · have hdiv49 : 7 ∣ 10 * c + 9 := by omega
    have hzero : (10 ^ t * (10 * c + 9)) % 7 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdiv49 _)
    omega

/-- Mod-99 obstruction: 90 of the 99 residue classes modulo `99` (every `c` with
`c % 11 ≠ 10`) cannot eventually occur on A301743. -/
theorem greedy_no_eventually_mod99_ne10 {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {c : ℕ} (hc : c % 11 ≠ 10) (N : ℕ) :
    ∃ i ≥ N, a i % 99 ≠ c % 99 := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  apply no_eventually_const_mod_of_no_digit_sol hv (Inventory.guards ha hv)
  intro d hd1 hd2 t heq
  have h9 : (10 ^ t * (10 * c + d)) % 9 = c % 9 := by
    have h1 := congrArg (· % 9) heq
    rwa [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 99),
      Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 99)] at h1
  have hd9 : d = 9 := digit_eq_nine_of_mod9 hd1 hd2 h9
  subst hd9
  have h11 : (10 ^ t * (10 * c + 9)) % 11 = c % 11 := by
    have h1 := congrArg (· % 11) heq
    rwa [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 99),
      Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 99)] at h1
  rw [Nat.mul_mod, pow10_mod11] at h11
  split_ifs at h11 <;> omega

end Sum301.ModObstructions
