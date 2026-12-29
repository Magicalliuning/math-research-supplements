import SlowGrowth
import Lookahead
import Mathlib.Data.Nat.Log

/-!
# Quantitative sparsity and superpolynomial digit length under vanishing residues
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-29).
-/

namespace Sum301.ZeroCost
open OMA.S_oeis_a301743 Crossings
open scoped Classical

/-- Direct version of SlowGrowth.subpower assuming only Vanishes a
and the guarded cut property. -/
theorem subpower_of_vanishes {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r)
    (van : Vanishes a) (d : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, (levels (Set.range a) n).card^d ≤ C * 10^n := by
  obtain ⟨t, ht, hpow⟩ := choose_width d
  obtain ⟨N, hN⟩ := van t
  let B := r + N + 2
  refine ⟨10^t * B^d, ?_⟩
  intro n
  let j := n / t + 1
  have ge : n ≤ t * j := by
    have eq := Nat.mod_add_div n t
    have bound := Nat.mod_lt n ht
    unfold j; rw [Nat.mul_succ]; omega
  have le : (levels (Set.range a) n).card ≤ (1 + 9 * t)^j * B := by
    have h := (cover_terms a r n).trans (Nat.add_le_add
      (level_mono (Prefixes a r) ge) le_rfl)
    have add := power_estimate cut hN j
    unfold B; omega
  refine (Nat.pow_le_pow_left le d).trans ?_
  rw [mul_pow, pow_right_comm, show 10^t * B^d * 10^n = 10^(n + t) * B^d by rw [pow_add]; ring]
  apply Nat.mul_le_mul_right
  refine (Nat.pow_le_pow_left hpow j).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold j; rw [Nat.mul_succ]; exact Nat.add_le_add_right (Nat.mul_div_le n t) _

theorem digitStr_length_eq_sum (a : ℕ → ℕ) (n : ℕ) :
    (digitStr a n).length = ∑ i ∈ Finset.range n, (D (a i)).length := by
  induction n with
  | zero => simp [digitStr]
  | succ n ih => rw [step a n, List.length_append, Finset.sum_range_succ, ih]

/-- Under Vanishes a, total digit length grows faster than d * n * log10 n
for every positive integer d. -/
theorem superpoly_digit_length {a : ℕ → ℕ} {r : ℕ} (ha : Valid a) (cut : Guarded a r)
    (van : Vanishes a) (d : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, d * n * Nat.log 10 n ≤ (digitStr a n).length := by
  let e := 2 * d + 2
  obtain ⟨C, hC⟩ := subpower_of_vanishes cut van e
  refine ⟨max 10 (2^e * C + 1), ?_⟩
  intro n hn
  have h10 : 10 ≤ n := (le_max_left _ _).trans hn
  have hbig : 2^e * C < n := (le_max_right _ _).trans hn
  let k := Nat.log 10 n
  have hk_pow : 10^k ≤ n := Nat.pow_log_le_self 10 (by omega)
  let L := (2 * d + 1) * k
  let small := (Finset.range n).filter (fun i => a i < 10^L)
  let big := (Finset.range n).filter (fun i => ¬ a i < 10^L)
  have hcard_small : small.card ≤ (levels (Set.range a) L).card := by
    have sub : small.image a ⊆ levels (Set.range a) L := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact at_level.mpr ⟨(Finset.mem_filter.mp hi).2, i, rfl⟩
    calc
      small.card = (small.image a).card := (Finset.card_image_of_injective _ ha.2.1).symm
      _ ≤ (levels (Set.range a) L).card := Finset.card_le_card sub
  have h10L : 10^L ≤ n^(2 * d + 1) := by
    unfold L; rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hk_pow (2 * d + 1)
  have hsmall_lt : 2 * small.card < n := by
    by_contra! hge
    have hpow := Nat.pow_le_pow_left hge e
    have hbound : (2 * small.card)^e ≤ 2^e * C * n^(2 * d + 1) := by
      rw [mul_pow]
      calc
        2^e * small.card^e ≤ 2^e * (levels (Set.range a) L).card^e :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard_small e)
        _ ≤ 2^e * (C * 10^L) := Nat.mul_le_mul_left _ (hC L)
        _ ≤ 2^e * (C * n^(2 * d + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h10L)
        _ = 2^e * C * n^(2 * d + 1) := by ring
    have hne : n^e = n * n^(2 * d + 1) := by unfold e; rw [← pow_succ']
    have hbad : n * n^(2 * d + 1) ≤ 2^e * C * n^(2 * d + 1) := by
      rw [← hne]; exact hpow.trans hbound
    have hpos : 0 < n^(2 * d + 1) := by positivity
    exact hbig.not_ge (Nat.le_of_mul_le_mul_right hbad hpos)
  have hpart : small.card + big.card = n := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range n)
      (p := fun i => a i < 10^L)
    simpa [small, big, Finset.card_range] using this
  have hbig_ge : n ≤ 2 * big.card := by omega
  have hsum_big : big.card * L ≤ (digitStr a n).length := by
    rw [digitStr_length_eq_sum]
    calc
      big.card * L = ∑ _i ∈ big, L := by simp
      _ ≤ ∑ i ∈ big, (D (a i)).length := by
            apply Finset.sum_le_sum
            intro i hi
            have hge' : 10^L ≤ a i := Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
            have hlt : L < (Nat.digits 10 (a i)).length :=
              (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr hge'
            simpa only [D, List.length_reverse] using hlt.le
      _ ≤ ∑ i ∈ Finset.range n, (D (a i)).length :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)
  have hmul : 2 * (d * n * k) ≤ 2 * (digitStr a n).length := by
    calc
      2 * (d * n * k) = n * (2 * d * k) := by ring
      _ ≤ n * L := Nat.mul_le_mul_left n (by unfold L; nlinarith)
      _ ≤ (2 * big.card) * L := Nat.mul_le_mul_right L hbig_ge
      _ = 2 * (big.card * L) := by ring
      _ ≤ 2 * (digitStr a n).length := Nat.mul_le_mul_left 2 hsum_big
  exact Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 2)

theorem digits_of_prefix_val {x : ℕ} (hx : 0 < x) {u l : List ℕ}
    (hu : u ≠ []) (he : D x = u ++ l) : D (V u) = u := by
  have valid : ∀ t ∈ u.reverse, t < 10 := by
    intro t ht
    have hm : t ∈ D x := by rw [he]; exact List.mem_append_left _ (List.mem_reverse.mp ht)
    exact Nat.digits_lt_base (by decide : 1 < 10) (by simpa [D] using hm : t ∈ Nat.digits 10 x)
  unfold D V
  rw [Nat.digits_ofDigits 10 (by decide) _ valid ?_, List.reverse_reverse]
  intro h
  rw [List.getLast_eq_head_reverse h]
  obtain ⟨d, t, hd, hne⟩ := starts hx
  rw [he] at hd
  cases u with
  | nil => contradiction
  | cons y ys =>
    have := (List.cons.inj hd).1
    simpa [this] using hne

/-- If all terms from N onward are divisible by 10^k, every guarded
prefix of a late term that is not divisible by 10^k must come from an
index strictly below N. -/
theorem k_sparse_cut {a : ℕ → ℕ} {r N k j d : ℕ} {u v : List ℕ}
    (cut : Guarded a r) (late : ∀ i ≥ N, 10^k ∣ a i)
    (hj : max r N ≤ j) (pos : 0 < a j) (hd : d ≠ 0) (hu : u ≠ [])
    (he : D (a j) = u ++ d :: v) (hnd : ¬ 10^k ∣ V u) :
    ∃ l < N, a l = V u := by
  have hp : 0 < V u := (prefix_value pos hu he).1
  have hD : D (V u) = u := digits_of_prefix_val pos hu he
  rw [← hD] at he
  obtain ⟨l, _, hl⟩ := cut j ((le_max_left r N).trans hj) (V u) d v hp hd he
  refine ⟨l, ?_, hl⟩
  by_contra! hge
  exact hnd (hl ▸ late l hge)

theorem k_sparse_cut_len {a : ℕ → ℕ} {r N k j d : ℕ} {u v : List ℕ}
    (cut : Guarded a r) (late : ∀ i ≥ N, 10^k ∣ a i)
    (hj : max r N ≤ j) (pos : 0 < a j) (hd : d ≠ 0) (hu : u ≠ [])
    (he : D (a j) = u ++ d :: v) (hnd : ¬ 10^k ∣ V u) :
    u.length ≤ (D ((Finset.range N).sup a)).length := by
  obtain ⟨l, hl, heq⟩ := k_sparse_cut cut late hj pos hd hu he hnd
  have hle : a l ≤ (Finset.range N).sup a := Finset.le_sup (Finset.mem_range.mpr hl)
  have hlen := len_mono hle
  rw [heq, digits_of_prefix_val pos hu he] at hlen
  exact hlen

theorem not_dvd_append_zeros {u : List ℕ} {x t k : ℕ}
    (hx0 : x ≠ 0) (hx10 : x < 10) (htk : t < k) :
    ¬ 10^k ∣ V (u ++ [x] ++ List.replicate t 0) := by
  intro hdiv
  have h1 : V (u ++ [x] ++ List.replicate t 0) = 10^t * (x + 10 * V u) := by
    rw [concat, concat]
    have hrep : V (List.replicate t 0) = 0 := by
      unfold V
      rw [List.reverse_replicate]
      clear hdiv
      induction t with
      | zero => simp
      | succ t _ => simp [List.replicate_succ, Nat.ofDigits_cons]
    have hsing : V [x] = x := by simp [V]
    simp [hrep, hsing, List.length_replicate]
  rw [h1] at hdiv
  have hdvd : 10^(t + 1) ∣ 10^t * (x + 10 * V u) :=
    (Nat.pow_dvd_pow 10 (show t + 1 ≤ k by omega)).trans hdiv
  rw [pow_succ] at hdvd
  have h10 : 10 ∣ x + 10 * V u := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 10^t) hdvd
  have : 10 ∣ x := (Nat.dvd_add_iff_left (dvd_mul_right 10 (V u))).mpr h10
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) this
  omega

theorem locate_pos {a : ℕ → ℕ} (_pos : ∀ i, 0 < a i) {M p : ℕ}
    (hp : p < (digitStr a M).length) :
    ∃ j < M, (digitStr a j).length ≤ p ∧ p < (digitStr a (j + 1)).length := by
  induction M with
  | zero => simp [digitStr] at hp
  | succ M ih =>
    by_cases h : p < (digitStr a M).length
    · obtain ⟨j, hj, h1, h2⟩ := ih h
      exact ⟨j, by omega, h1, h2⟩
    · exact ⟨M, by omega, by omega, hp⟩

theorem digitStr_prefix_le {a : ℕ → ℕ} {j M : ℕ} (h : j ≤ M) :
    digitStr a j <+: digitStr a M := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction s with
  | zero => exact ⟨[], by simp⟩
  | succ s ih => exact ih.trans ⟨_, (step a (j + s)).symm⟩

theorem digitStr_getElem {a : ℕ → ℕ} {j M idx : ℕ}
    (hM : j + 1 ≤ M) (hidx : idx < (D (a j)).length) :
    (digitStr a M)[(digitStr a j).length + idx]'(by
      have hp := (digitStr_prefix_le (a := a) hM).length_le
      rw [step a j, List.length_append] at hp; omega) = (D (a j))[idx]'hidx := by
  obtain ⟨rest, hrest⟩ := digitStr_prefix_le (a := a) hM
  rw [step a j] at hrest
  have h1 : (digitStr a M)[(digitStr a j).length + idx]'(by
      rw [← hrest, List.length_append, List.length_append]; omega) =
      ((digitStr a j ++ D (a j)) ++ rest)[(digitStr a j).length + idx]'(by
      rw [List.length_append, List.length_append]; omega) := by
    simp [hrest]
  rw [h1, List.getElem_append_left (by rw [List.length_append]; omega),
    List.getElem_append_right (by omega)]
  simp

theorem list_take_eq_replicate_zero {w : List ℕ} {n : ℕ}
    (hn : n ≤ w.length) (hz : ∀ i (hi : i < n), w[i]'(hi.trans_le hn) = 0) :
    w.take n = List.replicate n 0 := by
  apply List.ext_getElem
  · simp [List.length_take, min_eq_left hn]
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_replicate]
    exact hz i (by simp only [List.length_replicate] at h2; exact h2)

theorem list_drop_eq_replicate_zero {w : List ℕ} {s : ℕ}
    (hs : s ≤ w.length) (hz : ∀ i (hi : i < s), w[w.length - s + i]'(by omega) = 0) :
    w.drop (w.length - s) = List.replicate s 0 := by
  apply List.ext_getElem
  · simp [List.length_drop]; omega
  · intro i h1 h2
    simp only [List.getElem_drop, List.getElem_replicate]
    exact hz i (by simp only [List.length_replicate] at h2; exact h2)

theorem getElem_append_mid {s l1 l2 l3 : List ℕ} {i pos : ℕ}
    (hres : l1 ++ l2 ++ l3 = s) (hi : i < l2.length) (hpos : l1.length + i = pos) :
    s[pos]'(by rw [← hres]; simp; omega) = l2[i]'hi := by
  subst hres; subst hpos
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  simp

theorem getD_zero_eq {w : List ℕ} {i : ℕ} (hi : i < w.length) :
    w.getD i 0 = w[i]'hi := by
  simp [List.getD, hi]

theorem not_dvd_of_digit_before_zeros {w : List ℕ} {a_val s k : ℕ}
    (hD : D a_val = w) (hs : s < w.length)
    (hx : w[w.length - s - 1]'(by omega) ≠ 0)
    (hz : ∀ i (hi : i < s), w[w.length - s + i]'(by omega) = 0)
    (hsk : s < k) : ¬ 10^k ∣ a_val := by
  have hsplit : w = w.take (w.length - s - 1) ++ [w[w.length - s - 1]'(by omega)] ++
      List.replicate s 0 := by
    have h1 := (List.take_append_drop (w.length - s - 1) w).symm
    have h2 : w.drop (w.length - s - 1) =
        w[w.length - s - 1]'(by omega) :: w.drop (w.length - s) := by
      rw [List.drop_eq_getElem_cons (by omega)]
      congr 2; omega
    rw [h2, list_drop_eq_replicate_zero hs.le hz] at h1
    exact h1.trans (List.append_assoc (w.take (w.length - s - 1)) [w[w.length - s - 1]'(by omega)]
      (List.replicate s 0)).symm
  have hlt : w[w.length - s - 1]'(by omega) < 10 := by
    have hm : w[w.length - s - 1]'(by omega) ∈ D a_val := by rw [hD]; exact List.getElem_mem _
    exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hm)
  have hval : V w = a_val := by rw [← hD, eval_digits]
  rw [← hval, hsplit]
  exact not_dvd_append_zeros hx hlt hsk

/-- Forbidden close zero-block pattern across any term boundaries:
past max r (max N_t N_k) + 1, the word [z] ++ 0^m ++ [x] ++ 0^t ++ [y] (z,x,y != 0)
cannot appear for any t < k and L_t <= m < k. -/
theorem no_close_zero_block {a : ℕ → ℕ} {r N_t N_k t k m z x y M : ℕ}
    {A B : List ℕ}
    (ha : Valid a) (cut : Guarded a r)
    (late_t : ∀ i ≥ N_t, 10^(t + 1) ∣ a i)
    (late_k : ∀ i ≥ N_k, 10^k ∣ a i)
    (htk : t < k)
    (hmk : m < k)
    (hLm : (D ((Finset.range N_t).sup a)).length ≤ m)
    (hz : z ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hA : (digitStr a (max r (max N_t N_k) + 1)).length ≤ A.length)
    (heq : digitStr a M = A ++ [z] ++ List.replicate m 0 ++ [x] ++ List.replicate t 0 ++ [y] ++ B) :
    False := by
  have hx_lt : x < 10 := by
    have hmem : x ∈ digitStr a M := by rw [heq]; simp
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hmem
    exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hi)
  have hget_z (h : A.length < (digitStr a M).length) : (digitStr a M)[A.length]'h = z :=
    getElem_append_mid (s := digitStr a M) (l1 := A) (l2 := [z])
      (l3 := List.replicate m 0 ++ [x] ++ List.replicate t 0 ++ [y] ++ B)
      (i := 0) (pos := A.length)
      (by rw [heq]; simp [List.append_assoc]) (by simp) (by simp)
  have hget_m (i : ℕ) (hi1 : A.length + 1 ≤ i) (hi2 : i < A.length + 1 + m)
      (h : i < (digitStr a M).length) : (digitStr a M)[i]'h = 0 :=
    (getElem_append_mid (s := digitStr a M) (l1 := A ++ [z]) (l2 := List.replicate m 0)
      (l3 := [x] ++ List.replicate t 0 ++ [y] ++ B)
      (i := i - (A.length + 1)) (pos := i)
      (by rw [heq]; simp [List.append_assoc]) (by simp [List.length_replicate]; omega)
      (by simp; omega)).trans (List.getElem_replicate _)
  have hget_x (h : A.length + 1 + m < (digitStr a M).length) :
      (digitStr a M)[A.length + 1 + m]'h = x :=
    getElem_append_mid (s := digitStr a M) (l1 := A ++ [z] ++ List.replicate m 0) (l2 := [x])
      (l3 := List.replicate t 0 ++ [y] ++ B)
      (i := 0) (pos := A.length + 1 + m)
      (by rw [heq]; simp [List.append_assoc]) (by simp) (by simp [List.length_replicate]; omega)
  have hget_t (i : ℕ) (hi1 : A.length + 1 + m + 1 ≤ i) (hi2 : i < A.length + 1 + m + 1 + t)
      (h : i < (digitStr a M).length) : (digitStr a M)[i]'h = 0 :=
    (getElem_append_mid (s := digitStr a M) (l1 := A ++ [z] ++ List.replicate m 0 ++ [x])
      (l2 := List.replicate t 0) (l3 := [y] ++ B)
      (i := i - (A.length + 1 + m + 1)) (pos := i)
      (by rw [heq]; simp [List.append_assoc]) (by simp [List.length_replicate]; omega)
      (by simp [List.length_replicate]; omega)).trans (List.getElem_replicate _)
  have hget_y (h : A.length + 1 + m + 1 + t < (digitStr a M).length) :
      (digitStr a M)[A.length + 1 + m + 1 + t]'h = y :=
    getElem_append_mid (s := digitStr a M)
      (l1 := A ++ [z] ++ List.replicate m 0 ++ [x] ++ List.replicate t 0)
      (l2 := [y]) (l3 := B)
      (i := 0) (pos := A.length + 1 + m + 1 + t)
      (by rw [heq]) (by simp) (by simp [List.length_replicate]; omega)
  let px := A.length + 1 + m
  have hlen_M : A.length + 1 + m + 1 + t < (digitStr a M).length := by
    rw [heq]; simp [List.length_append, List.length_replicate]; omega
  obtain ⟨j, hjM, hlo, hhi⟩ := locate_pos ha.1 (show px < (digitStr a M).length by omega)
  have hj_ge : max r (max N_t N_k) + 1 ≤ j := by
    by_contra! hlt
    have := (digitStr_prefix_le (a := a) (show j + 1 ≤ max r (max N_t N_k) + 1 by omega)).length_le
    omega
  have hj_len : (digitStr a j).length + (D (a j)).length = (digitStr a (j + 1)).length := by
    rw [step a j, List.length_append]
  let idx_x := px - (digitStr a j).length
  have hidx_x_lt : idx_x < (D (a j)).length := by omega
  have hdx : (D (a j))[idx_x]'hidx_x_lt = x := by
    have h1 := digitStr_getElem (a := a) (j := j) (M := M) (idx := idx_x) hjM hidx_x_lt
    have heqx : (digitStr a j).length + idx_x = px := by omega
    simpa [heqx] using h1.symm.trans (by simpa [heqx] using hget_x (by omega))
  -- If a j ends before y, it ends in x followed by <= t < k zeroes, contradicting 10^k | a j.
  by_cases hshort : (digitStr a (j + 1)).length ≤ A.length + 1 + m + 1 + t
  · let s := (digitStr a (j + 1)).length - (px + 1)
    have hs_lt : s < (D (a j)).length := by omega
    have hpos_x : (D (a j)).length - s - 1 = idx_x := by omega
    have hx_ne : (D (a j))[(D (a j)).length - s - 1]'(by omega) ≠ 0 := by
      simpa [hpos_x] using hdx.symm ▸ hx
    have hzs : ∀ i (hi : i < s), (D (a j))[(D (a j)).length - s + i]'(by omega) = 0 := by
      intro i hi
      have hidx' : (D (a j)).length - s + i < (D (a j)).length := by omega
      have hg := digitStr_getElem (a := a) (j := j) (M := M)
        (idx := (D (a j)).length - s + i) hjM hidx'
      exact hg.symm.trans (hget_t _ (by omega) (by omega) (by omega))
    exact not_dvd_of_digit_before_zeros rfl hs_lt hx_ne hzs (by omega : s < k)
      (late_k j (by omega))
  -- Otherwise a j contains y; guarded cut before y bounds the prefix before y by L_t <= m.
  have hy_in : A.length + 1 + m + 1 + t < (digitStr a (j + 1)).length := by omega
  let idx_y := A.length + 1 + m + 1 + t - (digitStr a j).length
  have hidx_y_lt : idx_y < (D (a j)).length := by omega
  have hdy : (D (a j))[idx_y]'hidx_y_lt = y := by
    have hg := digitStr_getElem (a := a) (j := j) (M := M) (idx := idx_y) hjM hidx_y_lt
    have heqy : (digitStr a j).length + idx_y = A.length + 1 + m + 1 + t := by omega
    simpa [heqy] using hg.symm.trans (by simpa [heqy] using hget_y hlen_M)
  let u := (D (a j)).take idx_y
  have hsplit : D (a j) = u ++ y :: (D (a j)).drop (idx_y + 1) := by
    have h1 := (List.take_append_drop idx_y (D (a j))).symm
    rw [List.drop_eq_getElem_cons hidx_y_lt, hdy] at h1
    exact h1
  have hu_eq : u = (D (a j)).take idx_x ++ [x] ++ List.replicate t 0 := by
    have hdrop : u.drop idx_x = [x] ++ List.replicate t 0 := by
      apply List.ext_getElem
      · simp [u, List.length_drop, List.length_take, min_eq_left hidx_y_lt.le,
          List.length_replicate]; omega
      · intro i hi1 hi2
        simp only [u, List.getElem_drop, List.getElem_take]
        cases i with
        | zero => simpa using hdx
        | succ i =>
          have hi_t : i < t := by simp [List.length_replicate] at hi2; omega
          have hg := digitStr_getElem (a := a) (j := j) (M := M)
            (idx := idx_x + (i + 1)) hjM (by omega)
          have hrhs : ([x] ++ List.replicate t 0)[i + 1]'hi2 = 0 := by
            simp [List.getElem_replicate]
          rw [hrhs]
          exact hg.symm.trans (hget_t _ (by omega) (by omega) (by omega))
    have htake : u.take idx_x = (D (a j)).take idx_x := by
      simp [u, List.take_take, min_eq_left (show idx_x ≤ idx_y by omega)]
    rw [← List.take_append_drop idx_x u, htake, hdrop, List.append_assoc]
  have hu_ne : u ≠ [] := by rw [hu_eq]; simp
  have hnd : ¬ 10^(t + 1) ∣ V u := by
    rw [hu_eq]
    exact not_dvd_append_zeros hx hx_lt (Nat.lt_succ_self t)
  have hu_len : u.length ≤ m :=
    (k_sparse_cut_len cut late_t (show max r N_t ≤ j by omega) (ha.1 j) hy hu_ne hsplit hnd).trans hLm
  have hlen_u : u.length = idx_x + 1 + t := by
    simp [u, List.length_take, min_eq_left hidx_y_lt.le]; omega
  -- So a j starts strictly inside the 0^m block; examine a (j - 1).
  have hstart_lo : A.length + 1 < (digitStr a j).length := by omega
  have hstart_hi : (digitStr a j).length ≤ A.length + 1 + m := by omega
  cases hj0 : j with
  | zero => omega
  | succ j' =>
    have hj'_len : (digitStr a j').length + (D (a j')).length = (digitStr a j).length := by
      rw [hj0, step a j', List.length_append]
    have hj'_ge : N_k ≤ j' := by omega
    by_cases hprev_in : A.length < (digitStr a j').length
    · obtain ⟨d, v, hd, hdnz⟩ := starts (ha.1 j')
      have hd0 : (D (a j'))[0]'(by rw [hd]; simp) = d := by simp [hd]
      have hg := digitStr_getElem (a := a) (j := j') (M := M) (idx := 0) (by omega)
        (by rw [hd]; simp)
      have h0 : (digitStr a M)[(digitStr a j').length]'(by omega) = 0 :=
        hget_m _ (by omega) (by
          have : 0 < (D (a j')).length := by rw [hd]; simp
          omega) (by omega)
      exact hdnz (hd0.symm.trans (hg.symm.trans (by simpa using h0)))
    · let s := (digitStr a j).length - (A.length + 1)
      have hs_pos : 1 ≤ s := by omega
      have hs_le : s ≤ m := by omega
      have hs_lt : s < (D (a j')).length := by omega
      have hg_z := digitStr_getElem (a := a) (j := j') (M := M)
        (idx := (D (a j')).length - s - 1) (by omega) (by omega)
      have hz_eq : (D (a j'))[(D (a j')).length - s - 1]'(by omega) = z :=
        hg_z.symm.trans (by
          have : (digitStr a j').length + ((D (a j')).length - s - 1) = A.length := by omega
          simpa [this] using hget_z (by omega))
      have hzs : ∀ i (hi : i < s), (D (a j'))[(D (a j')).length - s + i]'(by omega) = 0 := by
        intro i hi
        have hg := digitStr_getElem (a := a) (j := j') (M := M)
          (idx := (D (a j')).length - s + i) (by omega) (by omega)
        exact hg.symm.trans (hget_m _ (by omega) (by omega) (by omega))
      exact not_dvd_of_digit_before_zeros rfl hs_lt (hz_eq.symm ▸ hz) hzs
        (by omega : s < k) (late_k j' hj'_ge)

theorem nz_append (u v : List ℕ) :
    ((u ++ v).filter (· ≠ 0)).length = (u.filter (· ≠ 0)).length + (v.filter (· ≠ 0)).length := by
  simp [List.filter_append]

theorem nz_drop_bound {a : ℕ → ℕ} {r N k j L : ℕ}
    (cut : Guarded a r) (late : ∀ i ≥ N, 10^k ∣ a i)
    (hL : (D ((Finset.range N).sup a)).length ≤ L)
    (hj : max r N ≤ j) (pos : 0 < a j) (hk : 0 < k) :
    (k + 1) * (((D (a j)).drop L).filter (· ≠ 0)).length ≤ ((D (a j)).drop L).length := by
  let w := D (a j)
  have hgap : ∀ p q : ℕ, L ≤ p → p < q → (hp : p < w.length) → (hq : q < w.length) →
      w[p]'hp ≠ 0 → w[q]'hq ≠ 0 → p + k < q := by
    intro p q hLp hpq hp hq hwp hwq
    by_contra! hclose
    have hex : ∃ idx, p < idx ∧ ∃ h : idx < w.length, w[idx]'h ≠ 0 := ⟨q, hpq, hq, hwq⟩
    let q' := Nat.find hex
    have hq'_spec := Nat.find_spec hex
    have hq'_le : q' ≤ q := Nat.find_min' hex ⟨hpq, hq, hwq⟩
    have hq'_lt : q' < w.length := hq'_spec.2.1
    let s := q' - p - 1
    let u := w.take q'
    have hsplit : D (a j) = u ++ (w[q']'hq'_lt) :: w.drop (q' + 1) := by
      have h1 := (List.take_append_drop q' w).symm
      rw [List.drop_eq_getElem_cons hq'_lt] at h1
      exact h1
    have hdrop : u.drop p = [w[p]'hp] ++ List.replicate s 0 := by
      apply List.ext_getElem
      · simp [u, List.length_drop, List.length_take, min_eq_left hq'_lt.le,
          List.length_replicate]; omega
      · intro i hi1 hi2
        simp only [u, List.getElem_drop, List.getElem_take]
        cases i with
        | zero => simp
        | succ i =>
          have hi_s : i < s := by simp [List.length_replicate] at hi2; omega
          have hrhs : ([w[p]'hp] ++ List.replicate s 0)[i + 1]'hi2 = 0 := by
            simp [List.getElem_replicate]
          rw [hrhs]
          by_contra hne
          exact Nat.find_min hex (show p + (i + 1) < q' by omega)
            ⟨by omega, by omega, hne⟩
    have hu_eq : u = u.take p ++ [w[p]'hp] ++ List.replicate s 0 := by
      calc
        u = u.take p ++ u.drop p := (List.take_append_drop p u).symm
        _ = u.take p ++ ([w[p]'hp] ++ List.replicate s 0) := by rw [hdrop]
        _ = u.take p ++ [w[p]'hp] ++ List.replicate s 0 := (List.append_assoc _ _ _).symm
    have hwp_lt : w[p]'hp < 10 :=
      Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp (List.getElem_mem hp))
    have hnd : ¬ 10^k ∣ V u := by
      have h1 := not_dvd_append_zeros (u := u.take p) hwp hwp_lt (by omega : s < k)
      rwa [← hu_eq] at h1
    have hu_ne : u ≠ [] := by rw [hu_eq]; simp
    have hlen := k_sparse_cut_len cut late hj pos hq'_spec.2.2 hu_ne hsplit hnd
    have : u.length = q' := by simp [u, List.length_take, min_eq_left hq'_lt.le]
    omega
  have hend : ∀ p : ℕ, (hp : p < w.length) → w[p]'hp ≠ 0 → p + k < w.length := by
    intro p hp hwp
    by_contra! hclose
    let I := (Finset.range w.length).filter (fun idx => w.getD idx 0 ≠ 0)
    have hI : I.Nonempty := ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hp, by rw [getD_zero_eq hp]; exact hwp⟩⟩
    let last := I.max' hI
    have hlast_mem := Finset.mem_filter.mp (Finset.max'_mem I hI)
    have hlast_lt : last < w.length := Finset.mem_range.mp hlast_mem.1
    have hlast_nz : w[last]'hlast_lt ≠ 0 := by
      have h := hlast_mem.2; rw [getD_zero_eq hlast_lt] at h; exact h
    have hple : p ≤ last := Finset.le_max' I p
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, by rw [getD_zero_eq hp]; exact hwp⟩)
    let sl := w.length - last - 1
    have hzs : ∀ i (hi : i < sl), w[w.length - sl + i]'(by omega) = 0 := by
      intro i hi
      by_contra hne
      have hmem' : w.length - sl + i ∈ I := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by
          rw [getD_zero_eq (by omega)]; exact hne⟩
      have := Finset.le_max' I _ hmem'
      omega
    have hlast_eq : w.length - sl - 1 = last := by omega
    have hlast_lt' : w.length - sl - 1 < w.length := by omega
    have hlast_nz' : w[w.length - sl - 1]'hlast_lt' ≠ 0 := by
      simpa [hlast_eq] using hlast_nz
    exact not_dvd_of_digit_before_zeros (w := w) rfl (by omega : sl < w.length)
      hlast_nz' hzs (by omega : sl < k) (late j (by omega))
  -- General spacing lemma on a list segment.
  have space_aux : ∀ (u : List ℕ),
      (∀ p (hp : p < u.length), u[p]'hp ≠ 0 → p + k < u.length) →
      (∀ p q (hp : p < u.length) (hq : q < u.length), p < q → u[p]'hp ≠ 0 → u[q]'hq ≠ 0 →
        p + k < q) →
      (k + 1) * (u.filter (· ≠ 0)).length ≤ u.length := by
    intro u
    suffices ∀ n (u : List ℕ), u.length = n →
      (∀ p (hp : p < u.length), u[p]'hp ≠ 0 → p + k < u.length) →
      (∀ p q (hp : p < u.length) (hq : q < u.length), p < q → u[p]'hp ≠ 0 → u[q]'hq ≠ 0 →
        p + k < q) →
      (k + 1) * (u.filter (· ≠ 0)).length ≤ u.length from this u.length u rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u hu he hg
      cases u with
      | nil => simp
      | cons d xs =>
        by_cases hd : d = 0
        · subst hd
          have ih' := ih xs.length (by simp at hu; omega) xs rfl
            (fun p hp h => by
              have := he (p + 1) (Nat.succ_lt_succ hp) (by simpa using h)
              simp only [List.length_cons] at this; omega)
            (fun p q hp hq hpq h1 h2 => by
              have := hg (p + 1) (q + 1) (Nat.succ_lt_succ hp) (Nat.succ_lt_succ hq)
                (Nat.succ_lt_succ hpq) (by simpa using h1) (by simpa using h2)
              omega)
          have hfilt0 : ((0 :: xs).filter (· ≠ 0)).length = (xs.filter (· ≠ 0)).length := by
            simp
          rw [hfilt0, List.length_cons]
          exact ih'.trans (Nat.le_succ _)
        · have hlen0 : k ≤ xs.length := by
            have := he 0 (by simp) (by simpa using hd)
            simp only [List.length_cons] at this; omega
          have hrest : (k + 1) * ((xs.drop k).filter (· ≠ 0)).length ≤ (xs.drop k).length := by
            apply ih (xs.drop k).length (by simp only [List.length_drop]; simp only [List.length_cons] at hu; omega) (xs.drop k) rfl
            · intro p hp h
              have hp' : (k + p) + 1 < (d :: xs).length := by
                simp only [List.length_drop] at hp; simp only [List.length_cons]; omega
              have hval := he ((k + p) + 1) hp'
                (by
                  have hge : (d :: xs)[(k + p) + 1]'hp' = (xs.drop k)[p]'hp := by
                    rw [List.getElem_cons_succ, List.getElem_drop]
                  rwa [hge])
              simp only [List.length_drop, List.length_cons] at hval ⊢; omega
            · intro p q hp hq hpq h1 h2
              have hp' : (k + p) + 1 < (d :: xs).length := by
                simp only [List.length_drop] at hp; simp only [List.length_cons]; omega
              have hq' : (k + q) + 1 < (d :: xs).length := by
                simp only [List.length_drop] at hq; simp only [List.length_cons]; omega
              have hgep : (d :: xs)[(k + p) + 1]'hp' = (xs.drop k)[p]'hp := by
                rw [List.getElem_cons_succ, List.getElem_drop]
              have hgeq : (d :: xs)[(k + q) + 1]'hq' = (xs.drop k)[q]'hq := by
                rw [List.getElem_cons_succ, List.getElem_drop]
              have hval := hg ((k + p) + 1) ((k + q) + 1) hp' hq' (by omega)
                (by rwa [hgep]) (by rwa [hgeq])
              omega
          have hzero : ((xs.take k).filter (· ≠ 0)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro v hv
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
            have hik : i < k := by simp [List.length_take] at hi; omega
            have hixs : i < xs.length := by omega
            simp only [List.getElem_take, ne_eq, decide_eq_true_eq, not_not]
            by_contra hne
            have := hg 0 (i + 1) (by simp) (Nat.succ_lt_succ hixs) (by omega)
              (by simpa using hd) (by simpa using hne)
            omega
          have hxs_split : (xs.filter (· ≠ 0)).length = ((xs.drop k).filter (· ≠ 0)).length := by
            have := congrArg (fun l : List ℕ => (l.filter (· ≠ 0)).length) (List.take_append_drop k xs)
            rw [nz_append, hzero, Nat.zero_add] at this
            exact this.symm
          have hdrop_len : (xs.drop k).length + k = xs.length := by
            simp [List.length_drop]; omega
          simp only [List.filter_cons, ne_eq, hd, not_false_eq_true, decide_true, ↓reduceIte,
            List.length_cons, hxs_split]
          linarith
  apply space_aux (w.drop L)
  · intro p hp h
    have hp' : L + p < w.length := by simp [List.length_drop] at hp; omega
    have := hend (L + p) hp' (by simpa [List.getElem_drop] using h)
    simp only [List.length_drop]; omega
  · intro p q hp hq hpq h1 h2
    have hp' : L + p < w.length := by simp [List.length_drop] at hp; omega
    have hq' : L + q < w.length := by simp [List.length_drop] at hq; omega
    have := hgap (L + p) (L + q) (by omega) (by omega) hp' hq'
      (by simpa [List.getElem_drop] using h1) (by simpa [List.getElem_drop] using h2)
    omega

/-- Under Vanishes a, the density of nonzero digits in digitStr a n tends to 0. -/
theorem nz_density_zero {a : ℕ → ℕ} {r : ℕ} (ha : Valid a) (cut : Guarded a r)
    (van : Vanishes a) (K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, K * ((digitStr a n).filter (· ≠ 0)).length ≤ (digitStr a n).length := by
  by_cases hK : K = 0
  · subst hK; exact ⟨0, fun _ _ => by simp⟩
  let k := 4 * K
  obtain ⟨Nk, hNk⟩ := van k
  let L := (D ((Finset.range Nk).sup a)).length
  obtain ⟨Nbig, hNbig⟩ := late_large ha.2.1 (10^(k * L))
  let M0 := max (max r Nk) Nbig
  refine ⟨M0 + 2 * K * (digitStr a M0).length, ?_⟩
  intro n hn
  have hM0n : M0 ≤ n := by omega
  have htail_bound (m : ℕ) :
      2 * K * (((digitStr a (M0 + m)).drop (digitStr a M0).length).filter (· ≠ 0)).length ≤
      ((digitStr a (M0 + m)).drop (digitStr a M0).length).length := by
    induction m with
    | zero => simp
    | succ m ih =>
      let j := M0 + m
      have hpref : digitStr a M0 <+: digitStr a j := digitStr_prefix_le (by omega)
      have hdrop_succ : (digitStr a (j + 1)).drop (digitStr a M0).length =
          (digitStr a j).drop (digitStr a M0).length ++ D (a j) := by
        rw [step a j, List.drop_append_of_le_length hpref.length_le]
      have hterm : 2 * K * ((D (a j)).filter (· ≠ 0)).length ≤ (D (a j)).length := by
        have hlen_ge : k * L < (D (a j)).length := by
          have := hNbig j (by unfold j M0; omega)
          simp only [D, List.length_reverse]
          exact (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr this
        have hsplit := congrArg (fun l : List ℕ => (l.filter (· ≠ 0)).length)
          (List.take_append_drop L (D (a j)))
        rw [nz_append] at hsplit
        have hhead : (((D (a j)).take L).filter (· ≠ 0)).length ≤ L :=
          (List.length_filter_le _ _).trans (by simp [List.length_take])
        have hrest := nz_drop_bound cut hNk le_rfl (show max r Nk ≤ j by unfold j M0; omega)
          (ha.1 j) (by unfold k; omega)
        have hdrop_len : ((D (a j)).drop L).length ≤ (D (a j)).length := by simp [List.length_drop]
        have hnz : ((D (a j)).filter (· ≠ 0)).length ≤ L + (((D (a j)).drop L).filter (· ≠ 0)).length := by
          omega
        have h1 : k * ((D (a j)).filter (· ≠ 0)).length ≤
            k * L + (k + 1) * (((D (a j)).drop L).filter (· ≠ 0)).length := by
          calc
            k * ((D (a j)).filter (· ≠ 0)).length
                ≤ k * (L + (((D (a j)).drop L).filter (· ≠ 0)).length) := Nat.mul_le_mul_left k hnz
            _ = k * L + k * (((D (a j)).drop L).filter (· ≠ 0)).length := Nat.mul_add _ _ _
            _ ≤ k * L + (k + 1) * (((D (a j)).drop L).filter (· ≠ 0)).length :=
                  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ k)) _
        have h2 : 4 * K * ((D (a j)).filter (· ≠ 0)).length ≤ 2 * (D (a j)).length := by
          have hk_eq : k = 4 * K := rfl
          rw [← hk_eq]
          linarith
        linarith
      change 2 * K * (((digitStr a (j + 1)).drop (digitStr a M0).length).filter (· ≠ 0)).length ≤
        ((digitStr a (j + 1)).drop (digitStr a M0).length).length
      rw [hdrop_succ, nz_append, List.length_append, Nat.mul_add]
      exact Nat.add_le_add ih hterm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM0n
  have hpref : digitStr a M0 <+: digitStr a (M0 + m) := digitStr_prefix_le (Nat.le_add_right _ _)
  obtain ⟨tail, htail⟩ := hpref
  have hdrop : (digitStr a (M0 + m)).drop (digitStr a M0).length = tail := by
    rw [← htail, List.drop_left]
  have htb := htail_bound m
  have htail_len : ∀ t, t ≤ ((digitStr a (M0 + t)).drop (digitStr a M0).length).length := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      have hpref' : digitStr a M0 <+: digitStr a (M0 + t) := digitStr_prefix_le (Nat.le_add_right _ _)
      have hstep_drop : (digitStr a (M0 + (t + 1))).drop (digitStr a M0).length =
          (digitStr a (M0 + t)).drop (digitStr a M0).length ++ D (a (M0 + t)) := by
        rw [show M0 + (t + 1) = (M0 + t) + 1 by omega, step a (M0 + t),
          List.drop_append_of_le_length hpref'.length_le]
      rw [hstep_drop, List.length_append]
      obtain ⟨d, v, hd, _⟩ := starts (ha.1 (M0 + t))
      have : 0 < (D (a (M0 + t))).length := by rw [hd]; simp
      omega
  have htl := htail_len m
  rw [hdrop] at htb htl
  have hlen_eq : (digitStr a (M0 + m)).length = (digitStr a M0).length + tail.length := by
    rw [← htail, List.length_append]
  have hnz_eq : ((digitStr a (M0 + m)).filter (· ≠ 0)).length =
      ((digitStr a M0).filter (· ≠ 0)).length + (tail.filter (· ≠ 0)).length := by
    rw [← htail, nz_append]
  have hhead_le : ((digitStr a M0).filter (· ≠ 0)).length ≤ (digitStr a M0).length :=
    List.length_filter_le _ _
  rw [hlen_eq, hnz_eq, Nat.mul_add]
  have hm_ge : 2 * K * (digitStr a M0).length ≤ m := by omega
  nlinarith

/-- Every nonzero digit beyond index 0 of a late term corresponds to
a distinct earlier term via Guarded, so nz(a j) <= j + 1. -/
theorem nz_le_index {a : ℕ → ℕ} {r j : ℕ} (cut : Guarded a r)
    (hj : r ≤ j) (pos : 0 < a j) :
    ((D (a j)).filter (· ≠ 0)).length ≤ j + 1 := by
  let w := D (a j)
  let I := (Finset.Ico 1 w.length).filter (fun i => w.getD i 0 ≠ 0)
  let f : ℕ → ℕ := fun i => V (w.take i)
  have hmap : I.image f ⊆ (Finset.range j).image a := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hmem := Finset.mem_filter.mp hi
    have hlo : 1 ≤ i := (Finset.mem_Ico.mp hmem.1).1
    have hhi : i < w.length := (Finset.mem_Ico.mp hmem.1).2
    have hnz : w[i]'hhi ≠ 0 := by have h := hmem.2; rw [getD_zero_eq hhi] at h; exact h
    have hsplit : D (a j) = w.take i ++ (w[i]'hhi) :: w.drop (i + 1) := by
      have h1 := (List.take_append_drop i w).symm
      have h2 := List.drop_eq_getElem_cons hhi
      rw [h2] at h1
      exact h1
    have hu_ne : w.take i ≠ [] := by
      intro he; have hl := congrArg List.length he
      rw [List.length_take, min_eq_left hhi.le, List.length_nil] at hl; omega
    have hpos : 0 < V (w.take i) := (prefix_value pos hu_ne hsplit).1
    have hD : D (V (w.take i)) = w.take i := digits_of_prefix_val pos hu_ne hsplit
    rw [← hD] at hsplit
    obtain ⟨l, hl, heq⟩ := cut j hj (V (w.take i)) (w[i]'hhi) (w.drop (i + 1)) hpos hnz hsplit
    exact Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr hl, heq⟩
  have hinj : Set.InjOn f ↑I := by
    intro i hi k hk heq
    have hhi : i < w.length := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2
    have hhk : k < w.length := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2
    have h1 : w.take i ≠ [] := by
      have hlo : 1 ≤ i := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
      intro he; have hl := congrArg List.length he
      rw [List.length_take, min_eq_left hhi.le, List.length_nil] at hl; omega
    have h2 : w.take k ≠ [] := by
      have hlo : 1 ≤ k := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
      intro he; have hl := congrArg List.length he
      rw [List.length_take, min_eq_left hhk.le, List.length_nil] at hl; omega
    have hd1 : D (V (w.take i)) = w.take i :=
      digits_of_prefix_val pos h1 (List.take_append_drop i w).symm
    have hd2 : D (V (w.take k)) = w.take k :=
      digits_of_prefix_val pos h2 (List.take_append_drop k w).symm
    have hlen := congrArg (fun x => (D x).length) heq
    change (D (V (w.take i))).length = (D (V (w.take k))).length at hlen
    rw [hd1, hd2, List.length_take, List.length_take, min_eq_left hhi.le, min_eq_left hhk.le] at hlen
    exact hlen
  have hI_le : I.card ≤ j := by
    have := Finset.card_le_card hmap
    rw [Finset.card_image_of_injOn hinj] at this
    exact this.trans (Finset.card_image_le.trans (Finset.card_range j).le)
  have hcount : ((w.filter (· ≠ 0)).length) ≤ I.card + 1 := by
    have hfilt : ∀ (l : List ℕ), (l.filter (· ≠ 0)).length =
        ((Finset.range l.length).filter (fun i => l.getD i 0 ≠ 0)).card := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        have hrec : (Finset.range (xs.length + 1)).filter (fun i => (x :: xs).getD i 0 ≠ 0) =
            (if x ≠ 0 then {0} else ∅) ∪
            ((Finset.range xs.length).filter (fun i => xs.getD i 0 ≠ 0)).image Nat.succ := by
          ext i
          cases i with
          | zero => by_cases hx : x ≠ 0 <;> simp [hx]
          | succ i =>
            by_cases hx : x ≠ 0
            · simp [hx]
            · simp [hx]
        rw [List.length_cons, hrec]
        by_cases hx : x ≠ 0
        · rw [if_pos hx, Finset.card_union_of_disjoint (by simp), Finset.card_singleton,
            Finset.card_image_of_injective _ Nat.succ_injective]
          simp only [List.filter_cons, decide_eq_true hx, ↓reduceIte, List.length_cons, ih]
          omega
        · rw [if_neg hx, Finset.empty_union,
            Finset.card_image_of_injective _ Nat.succ_injective]
          simp only [List.filter_cons, decide_eq_false hx, Bool.false_eq_true, ↓reduceIte, ih]
    rw [hfilt w]
    have hsub : (Finset.range w.length).filter (fun i => w.getD i 0 ≠ 0) ⊆ insert 0 I := by
      intro i hi
      by_cases h0 : i = 0
      · exact Finset.mem_insert.mpr (Or.inl h0)
      · have hmem := Finset.mem_filter.mp hi
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, Finset.mem_range.mp hmem.1⟩, hmem.2⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le 0 I)
  exact hcount.trans (Nat.add_le_add_right hI_le 1)

/-- For the greedy A301743 stream, the queue gives an explicit upper
bound on every new term length: S(n+2) <= T(n). -/
theorem queue_length_bound {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ} (hn : 11 ≤ n) :
    (digitStr a (n + 2)).length ≤ (digitStr (sums a) n).length := by
  obtain ⟨r, lag, hr, hprev⟩ := Lookahead.lag_large ha (n := n + 1) (by omega)
  have hlag : digitStr (sums a) n = digitStr a (n + 1) ++ D r := lag
  have hext : ExtendsWith a (n + 1) r :=
    (actual_queue ha).2 n hn r hlag r (by omega)
      (fun i hi => (hprev i (by omega)).ne)
      ⟨[], by simp, by simp⟩
  have hle : a (n + 1) ≤ r := by
    rw [ha (n + 1)]
    exact Nat.sInf_le hext
  rw [step a (n + 1), hlag, List.length_append, List.length_append]
  exact Nat.add_le_add_left (len_mono hle) _

end Sum301.ZeroCost
