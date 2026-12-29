import ZeroSparse
import ZeroOrder

/-!
# Unbounded significant parts and unconditional coprime-to-10 divisibility obstructions
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-29).
Does not modify any previously verified module.

Proves two families of unconditional theorems for OEIS A301743 (and, more
generally, for every `Valid` or `Valid ∧ Guarded` sequence):
1. **Unbounded significant-part width (`no_bounded_sig_width`,
   `unbounded_sig_length`, `unbounded_sig_part`)**: using only `Valid a` and
   `Crossings.deep_cuts`, no fixed index `L` can eventually bound the position
   of the last nonzero digit of `a i`. In particular, stripping trailing decimal
   zeroes from `a i` yields terms of unbounded decimal length and unbounded size.
2. **Eventual divisibility and residue obstructions**:
   - `no_eventually_const_mod_of_no_digit_sol`: if `a` is `Valid` and `Guarded`,
     and no nonzero digit `d ∈ {1, ..., 9}` and zero-run `t` satisfy
     `10^t * (10 * c + d) ≡ c (mod q)`, then `a i % q` cannot eventually equal `c`.
   - `no_eventually_divisible_coprime10` and `no_eventually_divisible_large_coprime_part`:
     for EVERY integer `q` having a divisor `m ≥ 10` coprime to `10` (in
     particular every prime `p ≥ 11`, as well as `21`, `27`, `49`, and all their
     multiples), A301743 contains infinitely many terms NOT divisible by `q`.
   - `coprime10_dvd_tail_digits`: for the remaining coprime-to-10 moduli
     `q ∈ {3, 7, 9}`, eventual divisibility `q ∣ a i` forces every decimal digit
     past the seed length `L` to be divisible by `q` (i.e. in `{0, 3, 6, 9}`,
     `{0, 7}`, or `{0, 9}` respectively).
-/

namespace Sum301.UnboundedSig
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.ZeroOrder
open scoped Classical

/-- Exact trailing-zero valuation `v_{10}(x)` for positive `x` (0 at 0). -/
noncomputable def v10 (x : ℕ) : ℕ :=
  if hp : 0 < x then Nat.find (exists_order x hp) else 0

/-- Significant part of `x`, obtained by stripping all trailing decimal zeroes. -/
noncomputable def sigPart (x : ℕ) : ℕ := x / 10 ^ v10 x

theorem v10_exact {x : ℕ} (hx : 0 < x) : Exact x (v10 x) := by
  unfold v10
  rw [dif_pos hx]
  exact Nat.find_spec (exists_order x hx)

theorem sigPart_mul_pow {x : ℕ} (hx : 0 < x) :
    10 ^ v10 x * sigPart x = x :=
  Nat.mul_div_cancel' (v10_exact hx).1

theorem sigPart_pos {x : ℕ} (hx : 0 < x) : 0 < sigPart x := by
  have hm := sigPart_mul_pow hx
  by_contra! hz
  have h0 : sigPart x = 0 := Nat.eq_zero_of_le_zero hz
  rw [h0, Nat.mul_zero] at hm
  omega

theorem sigPart_mod_ten_ne_zero {x : ℕ} (hx : 0 < x) : sigPart x % 10 ≠ 0 := by
  intro hmod
  have h10 : 10 ∣ sigPart x := Nat.dvd_of_mod_eq_zero hmod
  obtain ⟨q, hq⟩ := h10
  have hdvd : 10 ^ (v10 x + 1) ∣ x := by
    refine ⟨q, ?_⟩
    calc
      x = 10 ^ v10 x * sigPart x := (sigPart_mul_pow hx).symm
      _ = 10 ^ v10 x * (10 * q) := by rw [hq]
      _ = 10 ^ (v10 x + 1) * q := by rw [pow_succ]; ring
  exact (v10_exact hx).2 hdvd

theorem digits_eq_sigPart_append_zeros {x : ℕ} (hx : 0 < x) :
    D x = D (sigPart x) ++ List.replicate (v10 x) 0 := by
  have h := Nat.digits_append_zeroes_append_digits (b := 10) (k := v10 x) (n := 0)
    (by decide) (sigPart_pos hx)
  simp only [Nat.digits_zero, List.length_nil, Nat.zero_add, List.nil_append] at h
  rw [sigPart_mul_pow hx] at h
  unfold D
  rw [← h, List.reverse_append, List.reverse_replicate]

private theorem V_replicate_zero (k : ℕ) : V (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp [V]
  | succ k ih =>
    rw [List.replicate_succ', concat, ih]
    simp [V]

private theorem V_lt_pow_len {w : List ℕ} (hd : ∀ d ∈ w, d < 10) :
    V w < 10 ^ w.length := by
  unfold V
  have h := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide : 1 < 10) (l := w.reverse)
    (fun d hdm => hd d (List.mem_reverse.mp hdm))
  simpa using h

private theorem prefix_val_pos {x : ℕ} (hx : 0 < x) {w t : List ℕ}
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

/-- Core unconditional obstruction: in ANY `Valid` sequence `a`, there is no
fixed cutoff `L` past which every late term has only zero digits. -/
theorem no_bounded_sig_width {a : ℕ → ℕ} (ha : Valid a) (L N : ℕ) :
    ∃ i ≥ N, ∃ p, ∃ hp : p < (D (a i)).length, L < p ∧ (D (a i))[p]'hp ≠ 0 := by
  by_contra! hzero
  have hvan : Vanishes a := by
    intro k
    obtain ⟨M0, hM0⟩ := late_large ha.2.1 (10 ^ (L + 1 + k))
    refine ⟨max N M0, ?_⟩
    intro i hi
    have hbig : 10 ^ (L + 1 + k) ≤ a i := hM0 i ((le_max_right N M0).trans hi)
    have hlen : L + 1 + k < (D (a i)).length := by
      simpa only [D, List.length_reverse] using
        (Nat.lt_digits_length_iff (by decide : 1 < 10) (a i)).mpr hbig
    have hdrop : (D (a i)).drop ((D (a i)).length - k) = List.replicate k 0 := by
      apply list_drop_eq_replicate_zero (by omega)
      intro j hj1
      exact hzero i ((le_max_left N M0).trans hi) ((D (a i)).length - k + j) (by omega) (by omega)
    have hsplit : D (a i) = (D (a i)).take ((D (a i)).length - k) ++ List.replicate k 0 := by
      have ht := (List.take_append_drop ((D (a i)).length - k) (D (a i))).symm
      rwa [hdrop] at ht
    have hval := congrArg V hsplit
    rw [eval_digits, concat, V_replicate_zero, List.length_replicate, Nat.zero_add] at hval
    exact ⟨V ((D (a i)).take ((D (a i)).length - k)), hval⟩
  obtain ⟨i, hi, j, hj, w, d, v, hd, hw, h10, _, hDj⟩ := deep_cuts ha hvan N (L + 1)
  have hjN : N ≤ j := by omega
  have hpos : 0 < V w := prefix_val_pos (ha.1 j) hw hDj
  have hdigits : ∀ c ∈ w, c < 10 := by
    intro c hc
    have hm : c ∈ D (a j) := by rw [hDj]; exact List.mem_append_left _ hc
    exact Nat.digits_lt_base (by decide : 1 < 10) (by simpa [D] using hm : c ∈ Nat.digits 10 (a j))
  have hlt : V w < 10 ^ w.length := V_lt_pow_len hdigits
  have hle : 10 ^ (L + 1) ≤ V w := Nat.le_of_dvd hpos h10
  have hwlen : L + 1 < w.length :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp (hle.trans_lt hlt)
  have hp_lt : w.length < (D (a j)).length := by
    rw [hDj, List.length_append, List.length_cons]
    omega
  have hget : (D (a j))[w.length]'hp_lt = d := by
    simp [hDj]
  exact hd (hget.symm.trans (hzero j hjN w.length hp_lt (by omega)))

/-- Unconditionally, the decimal length of the trailing-zero-stripped
significant part `sigPart (a i)` is unbounded along any `Valid` sequence. -/
theorem unbounded_sig_length {a : ℕ → ℕ} (ha : Valid a) (K N : ℕ) :
    ∃ i ≥ N, K < (D (sigPart (a i))).length := by
  obtain ⟨i, hi, p, hp, hKp, hnz⟩ := no_bounded_sig_width ha K N
  refine ⟨i, hi, ?_⟩
  by_contra! hle
  have hDj := digits_eq_sigPart_append_zeros (ha.1 i)
  have hp_ge : (D (sigPart (a i))).length ≤ p := by omega
  have hget : (D (a i))[p]'hp = 0 := by
    have hp' : p < (D (sigPart (a i)) ++ List.replicate (v10 (a i)) 0).length := hDj ▸ hp
    have h1 : (D (a i))[p]'hp = (D (sigPart (a i)) ++ List.replicate (v10 (a i)) 0)[p]'hp' := by
      congr 1
    rw [h1, List.getElem_append_right hp_ge, List.getElem_replicate]
  exact hnz hget

/-- Unconditionally, the trailing-zero-stripped significant part `sigPart (a i)`
itself is unbounded along any `Valid` sequence. -/
theorem unbounded_sig_part {a : ℕ → ℕ} (ha : Valid a) (B N : ℕ) :
    ∃ i ≥ N, B < sigPart (a i) := by
  obtain ⟨i, hi, hlen⟩ := unbounded_sig_length ha (D B).length N
  refine ⟨i, hi, ?_⟩
  by_contra! hle
  exact hlen.not_ge (len_mono hle)

private theorem after_zeros (l : List ℕ) :
    (∀ d ∈ l, d = 0) ∨ ∃ z e u, l = z ++ e :: u ∧ (∀ c ∈ z, c = 0) ∧ e ≠ 0 := by
  induction l with
  | nil => left; simp
  | cons d t ih =>
    by_cases hd : d = 0
    · rcases ih with hz | ⟨z, e, u, ht, hzero, he⟩
      · left
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hd
        · exact hz c hc'
      · right
        refine ⟨0 :: z, e, u, by rw [hd, ht]; rfl, ?_, he⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · rfl
        · exact hzero c hc'
    · right
      exact ⟨[], d, t, rfl, by simp, hd⟩

private theorem list_eq_replicate_zero {l : List ℕ} (h : ∀ c ∈ l, c = 0) :
    l = List.replicate l.length 0 := by
  induction l with
  | nil => simp
  | cons d t ih =>
    have hd : d = 0 := h d (List.mem_cons_self ..)
    have ht : t = List.replicate t.length 0 := ih (fun c hc => h c (List.mem_cons_of_mem d hc))
    rw [hd, List.length_cons, List.replicate_succ]
    exact congrArg (0 :: ·) ht

/-- Set-valued guarded-prefix modular step: if `P (a i % q)` holds for all
`i ≥ N` on a `Valid ∧ Guarded` sequence, then every nonzero digit `d = (D (a i))[p]`
past the seed length `L = max_{j < max r N} |D (a j)|` induces a transition
`c1 → (10^t * (10 * c1 + d)) % q` inside `P`. -/
theorem guarded_mod_set_digit_constraint {a : ℕ → ℕ} {r q N : ℕ} {P : ℕ → Prop}
    (ha : Valid a) (cut : Guarded a r) (hP : ∀ i ≥ N, P (a i % q)) :
    let S := max r N
    let L := (Finset.range S).sup (fun t => (D (a t)).length)
    ∀ i ≥ S, ∀ p (hp : p < (D (a i)).length), L < p →
      (D (a i))[p]'hp ≠ 0 →
      ∃ c1 t : ℕ, P c1 ∧ P ((10 ^ t * (10 * c1 + (D (a i))[p]'hp)) % q) := by
  intro S L i hi p hp hLp hnz
  let w := D (a i)
  let d := w[p]'hp
  let u1 := w.take p
  let rest := w.drop (p + 1)
  have hu1_len : u1.length = p := by
    simp [u1, w, List.length_take, min_eq_left (by omega : p ≤ (D (a i)).length)]
  have hu1_ne : u1 ≠ [] := by
    intro h; rw [h] at hu1_len; simp at hu1_len; omega
  have hw_split : D (a i) = u1 ++ d :: rest := by
    have h1 := (List.take_append_drop p w).symm
    have h2 := List.drop_eq_getElem_cons hp
    rw [h2] at h1
    exact h1
  have hpos1 : 0 < V u1 := prefix_val_pos (ha.1 i) hu1_ne hw_split
  have hD1 : D (V u1) = u1 := digits_of_prefix_val (ha.1 i) hu1_ne hw_split
  have hw_split1 : D (a i) = D (V u1) ++ d :: rest := by rwa [hD1]
  obtain ⟨l1, _, hl1⟩ := cut i ((le_max_left r N).trans hi) (V u1) d rest hpos1 hnz hw_split1
  have hl1_ge : S ≤ l1 := by
    by_contra! hlt
    have hle : (D (a l1)).length ≤ L :=
      Finset.le_sup (f := fun t => (D (a t)).length) (Finset.mem_range.mpr hlt)
    rw [hl1, hD1, hu1_len] at hle
    omega
  have hP1 : P (V u1 % q) := by
    rw [← hl1]; exact hP l1 ((le_max_right r N).trans hl1_ge)
  rcases after_zeros rest with hall0 | ⟨z, e, tail, hrest, hz0, he⟩
  · refine ⟨V u1 % q, rest.length, hP1, ?_⟩
    have hrep : rest = List.replicate rest.length 0 := list_eq_replicate_zero hall0
    have hw_val : a i = 10 ^ rest.length * (10 * V u1 + d) := by
      have h1 := congrArg V hw_split
      have hcons : u1 ++ d :: rest = (u1 ++ [d]) ++ rest := by simp
      rw [eval_digits, hcons, concat, hrep, V_replicate_zero, List.length_replicate,
        Nat.zero_add, concat] at h1
      have hVd : V [d] = d := by simp [V]
      rw [hVd, List.length_singleton, pow_one] at h1
      linarith
    have hPi : P (a i % q) := hP i ((le_max_right r N).trans hi)
    rw [hw_val] at hPi
    have hcong : (10 ^ rest.length * (10 * V u1 + d)) % q =
        (10 ^ rest.length * (10 * (V u1 % q) + d)) % q := by
      rw [Nat.mul_mod, Nat.mul_mod (10 ^ rest.length),
        Nat.add_mod (10 * V u1), Nat.add_mod (10 * (V u1 % q)),
        Nat.mul_mod 10 (V u1), Nat.mul_mod 10 (V u1 % q), Nat.mod_mod]
    rwa [hcong] at hPi
  · refine ⟨V u1 % q, z.length, hP1, ?_⟩
    let u2 := u1 ++ d :: z
    have hu2_len : u2.length = p + 1 + z.length := by
      simp [u2, hu1_len]; omega
    have hu2_ne : u2 ≠ [] := by simp [u2, hu1_ne]
    have hw_split2 : D (a i) = u2 ++ e :: tail := by
      rw [hw_split, hrest]; simp [u2, List.append_assoc]
    have hpos2 : 0 < V u2 := prefix_val_pos (ha.1 i) hu2_ne hw_split2
    have hD2 : D (V u2) = u2 := digits_of_prefix_val (ha.1 i) hu2_ne hw_split2
    have hw_split2' : D (a i) = D (V u2) ++ e :: tail := by rwa [hD2]
    obtain ⟨l2, _, hl2⟩ := cut i ((le_max_left r N).trans hi) (V u2) e tail hpos2 he hw_split2'
    have hl2_ge : S ≤ l2 := by
      by_contra! hlt
      have hle : (D (a l2)).length ≤ L :=
        Finset.le_sup (f := fun t => (D (a t)).length) (Finset.mem_range.mpr hlt)
      rw [hl2, hD2, hu2_len] at hle
      omega
    have hP2 : P (V u2 % q) := by
      rw [← hl2]; exact hP l2 ((le_max_right r N).trans hl2_ge)
    have hrep : z = List.replicate z.length 0 := list_eq_replicate_zero hz0
    have hu2_val : V u2 = 10 ^ z.length * (10 * V u1 + d) := by
      have hcons : u2 = (u1 ++ [d]) ++ z := by simp [u2]
      rw [hcons, concat, hrep, V_replicate_zero, List.length_replicate,
        Nat.zero_add, concat]
      have hVd : V [d] = d := by simp [V]
      rw [hVd, List.length_singleton, pow_one]
      linarith
    rw [hu2_val] at hP2
    have hcong : (10 ^ z.length * (10 * V u1 + d)) % q =
        (10 ^ z.length * (10 * (V u1 % q) + d)) % q := by
      rw [Nat.mul_mod, Nat.mul_mod (10 ^ z.length),
        Nat.add_mod (10 * V u1), Nat.add_mod (10 * (V u1 % q)),
        Nat.mul_mod 10 (V u1), Nat.mul_mod 10 (V u1 % q), Nat.mod_mod]
    rwa [hcong] at hP2

/-- Independent-set modular obstruction: if a residue set `P` modulo `q` has NO
edge `c1 → (10^t * (10 * c1 + d)) % q` for `1 ≤ d ≤ 9`, then `a i % q` cannot
eventually stay in `P`. -/
theorem no_eventually_in_mod_independent_set {a : ℕ → ℕ} {r q : ℕ} {P : ℕ → Prop}
    (ha : Valid a) (cut : Guarded a r)
    (hno : ∀ c, P c → ∀ d, 1 ≤ d → d < 10 → ∀ t, ¬ P ((10 ^ t * (10 * c + d)) % q)) (N : ℕ) :
    ∃ i ≥ N, ¬ P (a i % q) := by
  by_contra! hP
  let S := max r N
  let L := (Finset.range S).sup (fun t => (D (a t)).length)
  obtain ⟨i, hi, p, hp, hLp, hnz⟩ := no_bounded_sig_width ha L S
  obtain ⟨c1, t, hc1, hnext⟩ := guarded_mod_set_digit_constraint ha cut hP i hi p hp hLp hnz
  have hd_lt : (D (a i))[p]'hp < 10 :=
    Nat.digits_lt_base (by decide : 1 < 10)
      (List.mem_reverse.mp (List.getElem_mem hp))
  exact hno c1 hc1 ((D (a i))[p]'hp) (Nat.pos_of_ne_zero hnz) hd_lt t hnext

/-- Core guarded-prefix modular step for a single constant residue `c % q`. -/
theorem guarded_mod_digit_constraint {a : ℕ → ℕ} {r q c N : ℕ}
    (ha : Valid a) (cut : Guarded a r) (hmod : ∀ i ≥ N, a i % q = c % q) :
    let S := max r N
    let L := (Finset.range S).sup (fun t => (D (a t)).length)
    ∀ i ≥ S, ∀ p (hp : p < (D (a i)).length), L < p →
      (D (a i))[p]'hp ≠ 0 →
      ∃ t : ℕ, (10 ^ t * (10 * c + (D (a i))[p]'hp)) % q = c % q := by
  intro S L i hi p hp hLp hnz
  obtain ⟨c1, t, hc1, hnext⟩ :=
    guarded_mod_set_digit_constraint (P := fun x => x = c % q) ha cut hmod i hi p hp hLp hnz
  refine ⟨t, ?_⟩
  have hcong : (10 ^ t * (10 * c + (D (a i))[p]'hp)) % q =
      (10 ^ t * (10 * c1 + (D (a i))[p]'hp)) % q := by
    rw [hc1, Nat.mul_mod, Nat.mul_mod (10 ^ t),
      Nat.add_mod (10 * c), Nat.add_mod (10 * (c % q)),
      Nat.mul_mod 10 c, Nat.mul_mod 10 (c % q), Nat.mod_mod]
  exact hcong.trans hnext

/-- General modular exclusion theorem: if no nonzero decimal digit `d ∈ {1..9}`
and zero-run `t` solve `10^t * (10 * c + d) ≡ c (mod q)`, then `a i % q` cannot
eventually stay equal to `c % q`. -/
theorem no_eventually_const_mod_of_no_digit_sol {a : ℕ → ℕ} {r q c : ℕ}
    (ha : Valid a) (cut : Guarded a r)
    (hno : ∀ d, 1 ≤ d → d < 10 → ∀ t, (10 ^ t * (10 * c + d)) % q ≠ c % q) (N : ℕ) :
    ∃ i ≥ N, a i % q ≠ c % q := by
  apply no_eventually_in_mod_independent_set (P := fun x => x = c % q) ha cut
  intro c1 hc1 d hd1 hd2 t hnext
  have hcong : (10 ^ t * (10 * c + d)) % q = (10 ^ t * (10 * c1 + d)) % q := by
    rw [hc1, Nat.mul_mod, Nat.mul_mod (10 ^ t),
      Nat.add_mod (10 * c), Nat.add_mod (10 * (c % q)),
      Nat.mul_mod 10 c, Nat.mul_mod 10 (c % q), Nat.mod_mod]
  exact hno d hd1 hd2 t (hcong.trans hnext)

/-- For ANY `q` coprime to 10, eventual divisibility `q ∣ a i` forces every
decimal digit of `a i` past the seed length `L` to be divisible by `q`. -/
theorem coprime10_dvd_tail_digits {a : ℕ → ℕ} {r q N : ℕ}
    (ha : Valid a) (cut : Guarded a r) (hcop : Nat.Coprime q 10)
    (hdvd : ∀ i ≥ N, q ∣ a i) :
    let S := max r N
    let L := (Finset.range S).sup (fun t => (D (a t)).length)
    ∀ i ≥ S, ∀ p (hp : p < (D (a i)).length), L < p →
      q ∣ (D (a i))[p]'hp := by
  intro S L i hi p hp hLp
  by_cases hnz : (D (a i))[p]'hp = 0
  · rw [hnz]; exact dvd_zero q
  · have hmod : ∀ j ≥ N, a j % q = 0 % q := by
      intro j hj; simp [Nat.mod_eq_zero_of_dvd (hdvd j hj)]
    obtain ⟨t, ht⟩ := guarded_mod_digit_constraint ha cut hmod i hi p hp hLp hnz
    simp only [Nat.mul_zero, Nat.zero_add, Nat.zero_mod] at ht
    have hq_mul : q ∣ 10 ^ t * (D (a i))[p]'hp := Nat.dvd_of_mod_eq_zero ht
    exact (hcop.pow_right t).dvd_of_dvd_mul_left hq_mul

/-- Unconditional divisibility obstruction: for EVERY `q ≥ 10` coprime to `10`,
no `Valid ∧ Guarded` sequence can be eventually divisible by `q`. -/
theorem no_eventually_divisible_coprime10 {a : ℕ → ℕ} {r q : ℕ}
    (ha : Valid a) (cut : Guarded a r) (hq : 10 ≤ q) (hcop : Nat.Coprime q 10) (N : ℕ) :
    ∃ i ≥ N, ¬ (q ∣ a i) := by
  by_contra! hdvd
  let S := max r N
  let L := (Finset.range S).sup (fun t => (D (a t)).length)
  obtain ⟨i, hi, p, hp, hLp, hnz⟩ := no_bounded_sig_width ha L S
  have hqd := coprime10_dvd_tail_digits ha cut hcop hdvd i hi p hp hLp
  have hd_lt : (D (a i))[p]'hp < 10 :=
    Nat.digits_lt_base (by decide : 1 < 10)
      (List.mem_reverse.mp (List.getElem_mem hp))
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hqd
  omega

/-- Strongest general form: for EVERY modulus `q` having ANY divisor `m ≥ 10`
coprime to `10` (i.e. every `q` whose `{2, 5}`-free part is `≥ 10`, leaving only
`2^a * 5^b * d` with `d ∈ {1, 3, 7, 9}`), `a` has infinitely many terms not
divisible by `q`. -/
theorem no_eventually_divisible_large_coprime_part {a : ℕ → ℕ} {r q : ℕ}
    (ha : Valid a) (cut : Guarded a r)
    (hm : ∃ m, 10 ≤ m ∧ Nat.Coprime m 10 ∧ m ∣ q) (N : ℕ) :
    ∃ i ≥ N, ¬ (q ∣ a i) := by
  obtain ⟨m, hm10, hcop, hmq⟩ := hm
  obtain ⟨i, hi, hnd⟩ := no_eventually_divisible_coprime10 ha cut hm10 hcop N
  exact ⟨i, hi, fun h => hnd (hmq.trans h)⟩

/-! ### Concrete specializations to the actual OEIS A301743 greedy sequence -/

theorem greedy_unbounded_sig_length {a : ℕ → ℕ} (ha : IsLexEarliest a) (K N : ℕ) :
    ∃ i ≥ N, K < (D (sigPart (a i))).length :=
  unbounded_sig_length (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1 K N

theorem greedy_unbounded_sig_part {a : ℕ → ℕ} (ha : IsLexEarliest a) (B N : ℕ) :
    ∃ i ≥ N, B < sigPart (a i) :=
  unbounded_sig_part (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1 B N

theorem greedy_no_eventually_divisible_coprime10 {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {q : ℕ} (hq : 10 ≤ q) (hcop : Nat.Coprime q 10) (N : ℕ) :
    ∃ i ≥ N, ¬ (q ∣ a i) :=
  let hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  no_eventually_divisible_coprime10 hv (Inventory.guards ha hv) hq hcop N

theorem greedy_no_eventually_divisible_large_coprime_part {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {q : ℕ} (hm : ∃ m, 10 ≤ m ∧ Nat.Coprime m 10 ∧ m ∣ q) (N : ℕ) :
    ∃ i ≥ N, ¬ (q ∣ a i) :=
  let hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  no_eventually_divisible_large_coprime_part hv (Inventory.guards ha hv) hm N

/-- For every prime `p ≥ 11`, A301743 contains infinitely many terms not divisible by `p`. -/
theorem greedy_no_eventually_divisible_prime_ge_11 {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {p : ℕ} (hp : Nat.Prime p) (h11 : 11 ≤ p) (N : ℕ) :
    ∃ i ≥ N, ¬ (p ∣ a i) := by
  have hcop : Nat.Coprime p 10 := by
    rw [hp.coprime_iff_not_dvd]
    intro hdiv
    have hle := Nat.le_of_dvd (by decide : 0 < 10) hdiv
    omega
  exact greedy_no_eventually_divisible_coprime10 ha (by omega) hcop N

/-- A301743 contains infinitely many terms not divisible by 21, 27, or 49. -/
theorem greedy_no_eventually_divisible_21_27_49 {a : ℕ → ℕ} (ha : IsLexEarliest a) (N : ℕ) :
    (∃ i ≥ N, ¬ (21 ∣ a i)) ∧ (∃ i ≥ N, ¬ (27 ∣ a i)) ∧ (∃ i ≥ N, ¬ (49 ∣ a i)) :=
  ⟨greedy_no_eventually_divisible_coprime10 ha (by decide) (by decide) N,
   greedy_no_eventually_divisible_coprime10 ha (by decide) (by decide) N,
   greedy_no_eventually_divisible_coprime10 ha (by decide) (by decide) N⟩

/-- Nonzero-residue illustration: `a i % 11` cannot eventually equal `5`. -/
theorem greedy_no_eventually_mod11_eq5 {a : ℕ → ℕ} (ha : IsLexEarliest a) (N : ℕ) :
    ∃ i ≥ N, a i % 11 ≠ 5 := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have hno : ∀ d, 1 ≤ d → d < 10 → ∀ t, (10 ^ t * (10 * 5 + d)) % 11 ≠ 5 % 11 := by
    intro d hd1 hd2 t
    have hpow : 10 ^ t % 11 = if t % 2 = 0 then 1 else 10 := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ, Nat.mul_mod, ih]
        split_ifs <;> omega
    rw [Nat.mul_mod, hpow]
    split_ifs <;> omega
  simpa using no_eventually_const_mod_of_no_digit_sol hv (Inventory.guards ha hv) hno N

/-- Tail-digit forcing for the remaining coprime-to-10 factors `3`, `7`, and `9`:
eventual divisibility by `q ∈ {3, 7, 9}` forces all digits past the seed length
to lie in `{0, 3, 6, 9}`, `{0, 7}`, or `{0, 9}` respectively. -/
theorem greedy_div3_7_9_tail_digits {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {q N : ℕ} (hq : q = 3 ∨ q = 7 ∨ q = 9) (hdvd : ∀ i ≥ N, q ∣ a i) :
    let S := max 12 N
    let L := (Finset.range S).sup (fun t => (D (a t)).length)
    ∀ i ≥ S, ∀ p (hp : p < (D (a i)).length), L < p →
      q ∣ (D (a i))[p]'hp := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have hcop : Nat.Coprime q 10 := by rcases hq with rfl | rfl | rfl <;> decide
  exact coprime10_dvd_tail_digits hv (Inventory.guards ha hv) hcop hdvd

end Sum301.UnboundedSig
