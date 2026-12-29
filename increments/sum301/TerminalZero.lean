import ZeroSparse
import NoTail
import Transport
import Significant

/-!
# Zero-inclusive even-tail constraints and vanishing-residue valuation-gap laws
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-29).
Does not modify any previously verified module.
-/

namespace Sum301.TerminalZero
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost
open scoped Classical

/-- If `2 ∣ a i` eventually on a guarded stream, then past the finite seed length
`L`, no odd digit can immediately precede a nonzero digit in any late term. -/
theorem even_tail_no_odd_before_nz {a : ℕ → ℕ} {s N : ℕ} (cut : Guarded a s)
    (ha : Valid a) (h2 : ∀ i ≥ N, 2 ∣ a i) :
    let S := max s N
    let L := (Finset.range S).sup (fun t => (D (a t)).length)
    ∀ i ≥ S, ∀ p (hp : p + 1 < (D (a i)).length), L ≤ p →
      (D (a i))[p + 1]'hp ≠ 0 → 2 ∣ (D (a i))[p]'(by omega) := by
  intro S L i hi p hp hLp hnz
  let w := D (a i)
  have hwlen : w.length = (D (a i)).length := rfl
  let u := w.take (p + 1)
  have hulen : u.length = p + 1 := by
    simp [u, List.length_take, min_eq_left (by omega : p + 1 ≤ w.length)]
  have hu_ne : u ≠ [] := by
    intro he; rw [he] at hulen; simp at hulen
  have hsplit : D (a i) = u ++ w[p + 1]'hp :: w.drop (p + 2) := by
    have h1 := (List.take_append_drop (p + 1) w).symm
    have h2' := List.drop_eq_getElem_cons hp
    rw [h2'] at h1
    exact h1
  have hpos_u : 0 < V u := (prefix_value (ha.1 i) hu_ne hsplit).1
  have hD_u : D (V u) = u := digits_of_prefix_val (ha.1 i) hu_ne hsplit
  rw [← hD_u] at hsplit
  obtain ⟨l, _, hl⟩ := cut i (by omega) (V u) (w[p + 1]'hp) (w.drop (p + 2)) hpos_u hnz hsplit
  have hlate : S ≤ l := by
    by_contra! hlt
    have hle : (D (a l)).length ≤ L :=
      Finset.le_sup (f := fun t => (D (a t)).length) (Finset.mem_range.mpr hlt)
    rw [hl, hD_u, hulen] at hle
    omega
  have hdiv : 2 ∣ V u := hl ▸ h2 l (by omega)
  have hmod_u : V u % 10 = w[p]'(by omega) := by
    have hdecomp : u = w.take p ++ [w[p]'(by omega)] := by
      have h1 := (List.take_append_drop p u).symm
      have ht : u.take p = w.take p := by
        simp [u, List.take_take]
      have hd : u.drop p = [w[p]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega : p < u.length)]
        have hg : u[p]'(by omega) = w[p]'(by omega) := by simp [u]
        have hnil : u.drop (p + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hg, hnil]
      rw [ht, hd] at h1
      exact h1
    have hval := congrArg V hdecomp
    rw [concat] at hval
    have hsing : V [w[p]'(by omega)] = w[p]'(by omega) := by simp [V]
    have hlt10 : w[p]'(by omega) < 10 :=
      Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp (List.getElem_mem _))
    rw [hsing, List.length_singleton, pow_one] at hval
    rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt10]
  have h2_10 : 2 ∣ 10 := by decide
  rw [← hmod_u]
  exact (Nat.dvd_mod_iff h2_10).mpr hdiv

/-- If `2 ∣ a i` eventually on A301743, then every sufficiently late term ending
in `{2, 4, 6, 8}` has an even tens digit, and every late carry sum of two such
terms (`10 < a i % 10 + a (i + 1) % 10`) must match a finite early term `a l`
with `10 ≤ a l`, odd tens digit, and units digit in `{2, 4, 6}`. -/
theorem even_tail_carry_hits_seed {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N : ℕ} (h2 : ∀ i ≥ N, 2 ∣ a i) :
    ∃ K, ∀ i ≥ K,
      (a i % 10 ≠ 0 → 2 ∣ (a i / 10)) ∧
      (a i % 10 ≠ 0 → a (i + 1) % 10 ≠ 0 → 10 < a i % 10 + a (i + 1) % 10 →
        ∃ l < K, 10 ≤ a l ∧
          a l = (a i + a (i + 1)) % 10^((D (a l)).length) ∧
          (a l / 10) % 2 = 1 ∧
          (a l % 10 = 2 ∨ a l % 10 = 4 ∨ a l % 10 = 6)) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have cut : Guarded a 12 := Inventory.guards ha hv
  let S := max 12 N
  let B := (Finset.range S).sup a
  obtain ⟨J, hJ⟩ := late_large hv.2.1 (10 * (B + 1))
  let K := max S J
  let H := (Finset.range K).sup (fun t => (D (a t)).length)
  obtain ⟨A, hA⟩ := ahead hv
  obtain ⟨L, hL⟩ := late_large hv.2.1 (10^(H + 2))
  have htens (m : ℕ) (hm : K ≤ m) (hnz : a m % 10 ≠ 0) : 2 ∣ (a m / 10) := by
    have hbig : B < a m / 10 := by have := hJ m (by omega); omega
    obtain ⟨l, _, hl⟩ := cut_quotient cut (i := m) (t := 0) (y := a m)
      (by omega) (by simp) hnz (by omega)
    have hlate : S ≤ l := by
      by_contra! hlt
      have hle : a l ≤ B := Finset.le_sup (Finset.mem_range.mpr hlt)
      omega
    exact hl ▸ h2 l (by omega)
  have h100_K (m : ℕ) (hm : K ≤ m) : 2 ≤ (D (a m)).length := by
    have h12 : a 1 = 109 := (actual_queue ha).1.1 1 (by decide)
    have h10 : 10 ≤ B := (by decide : 10 ≤ 109).trans
      (h12 ▸ Finset.le_sup (Finset.mem_range.mpr (by unfold S; omega)))
    have hbig : 10^2 ≤ a m := by have := hJ m (by omega); omega
    have hlen := (Nat.lt_digits_length_iff (by decide : 1 < 10) (a m)).mpr hbig
    simpa only [D, List.length_reverse] using hlen.le
  refine ⟨max K (max A L), ?_⟩
  intro i hi
  refine ⟨fun hnz => htens i (by omega) hnz, ?_⟩
  intro hnz1 hnz2 hcarry
  have he1 : a i % 2 = 0 := Nat.mod_eq_zero_of_dvd (h2 i (by omega))
  have he2 : a (i + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd (h2 (i + 1) (by omega))
  have ht1 : (a i / 10) % 2 = 0 := Nat.mod_eq_zero_of_dvd (htens i (by omega) hnz1)
  have ht2 : (a (i + 1) / 10) % 2 = 0 := Nat.mod_eq_zero_of_dvd (htens (i + 1) (by omega) hnz2)
  have hsum_u : (a i + a (i + 1)) % 10 = 2 ∨ (a i + a (i + 1)) % 10 = 4 ∨ (a i + a (i + 1)) % 10 = 6 := by
    omega
  have hsum_t : ((a i + a (i + 1)) / 10) % 2 = 1 := by omega
  have hsum_nz : (a i + a (i + 1)) % 10 ≠ 0 := by omega
  have hlen_sum : H + 2 < (D (sums a i)).length := by
    have hbig : 10^(H + 2) ≤ sums a i := (hL i (by omega)).trans (Nat.le_add_right _ _)
    have h10 := (Nat.lt_digits_length_iff (by decide : 1 < 10) (sums a i)).mpr hbig
    simpa only [D, List.length_reverse] using h10
  have h1 := hA i (by omega)
  obtain ⟨j, hj, w, d, v, hd, hsum, hterm⟩ := locate hv h1
  by_cases hw : w = []
  · subst hw
    rw [List.append_nil] at hsum
    cases j with
    | zero => omega
    | succ j' =>
      have hval := congrArg V hsum
      rw [last, last] at hval
      have hmod100 : (a i + a (i + 1)) % 100 = a j' % 100 := by
        have hmod := congrArg (· % 100) hval
        have hp1 : 100 ∣ 10^(D (sums a i)).length := by
          simpa using Nat.pow_dvd_pow 10 (show 2 ≤ (D (sums a i)).length by omega)
        have hp2 : 100 ∣ 10^(D (a j')).length := by
          simpa using Nat.pow_dvd_pow 10 (h100_K j' (by omega))
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp1 _)] at hmod
        rw [Nat.add_mod (a j'), Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp2 _)] at hmod
        simpa [sums] using hmod
      have hj'_nz : a j' % 10 ≠ 0 := by omega
      have hj'_t : (a j' / 10) % 2 = 0 := Nat.mod_eq_zero_of_dvd (htens j' (by omega) hj'_nz)
      omega
  · have hpos_w : 0 < V w := (prefix_value (hv.1 j) hw hterm).1
    have hD_w : D (V w) = w := digits_of_prefix_val (hv.1 j) hw hterm
    rw [← hD_w] at hterm
    obtain ⟨l, _, hl⟩ := cut j (by omega) (V w) d v hpos_w hd hterm
    have hval := congrArg V hsum
    rw [last, concat, ← hD_w, eval_digits, ← hl] at hval
    have hl_u : a l % 10 = (a i + a (i + 1)) % 10 := by
      have hmod := congrArg (· % 10) hval
      have hlen1 : 1 ≤ (D (sums a i)).length := by omega
      have hlen2 : 1 ≤ (D (a l)).length := by
        obtain ⟨b, u, hb, _⟩ := starts (hv.1 l)
        rw [hb]; simp
      have hp1 : 10 ∣ 10^(D (sums a i)).length := by simpa using Nat.pow_dvd_pow 10 hlen1
      have hp2 : 10 ∣ 10^(D (a l)).length := by simpa using Nat.pow_dvd_pow 10 hlen2
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp1 _)] at hmod
      rw [Nat.add_mod (a l), Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp2 _)] at hmod
      simpa [sums] using hmod.symm
    by_cases hlate : K ≤ l
    · have hmod100 : (a i + a (i + 1)) % 100 = a l % 100 := by
        have hmod := congrArg (· % 100) hval
        have hp1 : 100 ∣ 10^(D (sums a i)).length := by
          simpa using Nat.pow_dvd_pow 10 (show 2 ≤ (D (sums a i)).length by omega)
        have hp2 : 100 ∣ 10^(D (a l)).length := by
          simpa using Nat.pow_dvd_pow 10 (h100_K l hlate)
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp1 _)] at hmod
        rw [Nat.add_mod (a l), Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp2 _)] at hmod
        simpa [sums] using hmod
      have hl_t : (a l / 10) % 2 = 0 := Nat.mod_eq_zero_of_dvd (htens l hlate (by omega))
      omega
    · have hle_sup : (D (a l)).length ≤ H :=
        Finset.le_sup (f := fun t => (D (a t)).length) (Finset.mem_range.mpr (by omega))
      have hpow_dvd : 10^(D (a l)).length ∣ 10^(D (sums a i)).length :=
        Nat.pow_dvd_pow 10 (by omega)
      have heq : a l = (a i + a (i + 1)) % 10^((D (a l)).length) := by
        have hmod := congrArg (· % 10^(D (a l)).length) hval
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hpow_dvd _), Nat.add_zero,
          Nat.mod_mod, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (Sum301.Transport.width (a l))] at hmod
        exact hmod.symm
      have hge10 : 10 ≤ a l := by
        by_contra! hlt10
        have hlen1 : (D (a l)).length = 1 := by
          simp only [D, List.length_reverse]
          exact le_antisymm
            ((Nat.digits_length_le_iff (by decide : 1 < 10) (a l)).mpr (by omega))
            (List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (hv.1 l).ne'))
        cases j with
        | zero => omega
        | succ j' =>
          have hdig := congrArg (fun x => Sum301.Transport.digit x 1) hval
          have hchop := Sum301.Transport.chop (y := V (digitStr a (j' + 1))) (Sum301.Transport.width (a l)) 0
          rw [hlen1, pow_one, Nat.add_zero] at hchop
          rw [Sum301.Transport.low (show 1 < (D (sums a i)).length by omega), hlen1, pow_one, hchop] at hdig
          have hlast_mod : Sum301.Transport.digit (V (digitStr a (j' + 1))) 0 = a j' % 10 := by
            rw [last]
            have hlen2 : 1 ≤ (D (a j')).length := by have := h100_K j' (by omega); omega
            have hp2 : 10 ∣ 10^(D (a j')).length := by simpa using Nat.pow_dvd_pow 10 hlen2
            simp only [Sum301.Transport.digit, pow_zero, Nat.div_one]
            rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp2 _),
              Nat.add_zero, Nat.mod_mod]
          rw [hlast_mod] at hdig
          have hodd_j' : a j' % 2 = 1 := by
            simp only [Sum301.Transport.digit, pow_one, sums] at hdig
            omega
          have hev_j' : a j' % 2 = 0 := Nat.mod_eq_zero_of_dvd (h2 j' (by omega))
          omega
      have hlen2 : 2 ≤ (D (a l)).length := by
        have h10 := (Nat.lt_digits_length_iff (by decide : 1 < 10) (a l)).mpr (by omega : 10^1 ≤ a l)
        simpa only [D, List.length_reverse] using Nat.succ_le_of_lt h10
      have hmod100 : a l % 100 = (a i + a (i + 1)) % 100 := by
        rw [heq, Nat.mod_mod_of_dvd _ (by simpa using Nat.pow_dvd_pow 10 hlen2)]
      refine ⟨l, by omega, hge10, heq, ?_, ?_⟩ <;> omega

/-- Under `∀ i ≥ N, 10^k ∣ a i`, every post-seed term `a i = 10^v * b` (`10 ∤ b`)
with `(D b).length > L_k + 1` must have at least `k` zeros immediately before its
last nonzero digit: `10^k ∣ (b / 10)`. -/
theorem vanishes_trailing_gap {a : ℕ → ℕ} {r N k i v b : ℕ}
    (cut : Guarded a r) (late : ∀ j ≥ N, 10^k ∣ a j)
    (hi : max r N ≤ i) (heq : a i = 10^v * b) (hb_nz : b % 10 ≠ 0)
    (hlong : (D ((Finset.range N).sup a)).length + 1 < (D b).length) :
    10^k ∣ (b / 10) := by
  have hb_pos : 0 < b := by omega
  have ha_pos : 0 < a i := by rw [heq]; positivity
  by_contra hnd
  have hd : D (a i) = D (b / 10) ++ (b % 10) :: List.replicate v 0 := by
    have h1 := Nat.digits_append_zeroes_append_digits (b := 10) (k := v) (n := 0) (by decide) hb_pos
    simp only [Nat.digits_zero, List.length_nil, Nat.zero_add, List.nil_append] at h1
    have h2 := Nat.digits_add 10 (by decide) (b % 10) (b / 10) (by omega) (Or.inl hb_nz)
    rw [Nat.mod_add_div] at h2
    unfold D
    rw [heq, ← h1, h2, List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.append_assoc]
    rfl
  have hlen_b : (D b).length = (D (b / 10)).length + 1 := by
    have h2 := Nat.digits_add 10 (by decide) (b % 10) (b / 10) (by omega) (Or.inl hb_nz)
    rw [Nat.mod_add_div] at h2
    simp [D, h2]
  have hq_pos : 0 < b / 10 := by
    by_contra! hz
    have hz0 : b / 10 = 0 := Nat.eq_zero_of_le_zero hz
    have h0 : (D 0).length = 0 := by simp [D]
    rw [hz0, h0] at hlen_b
    omega
  have hu_ne : D (b / 10) ≠ [] :=
    List.reverse_ne_nil_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hq_pos.ne')
  have hnd' : ¬ 10^k ∣ V (D (b / 10)) := by rwa [eval_digits]
  have hlen := k_sparse_cut_len cut late hi ha_pos hb_nz hu_ne hd hnd'
  omega

private theorem append_suffix_cases {α : Type*} {A B S T : List α}
    (h : A ++ S = B ++ T) :
    (∃ P, S = P ++ T) ∨ (∃ P, P ≠ [] ∧ T = P ++ S) := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append] at hr
  rcases List.append_eq_append_iff.mp hr with ⟨p, hp, _⟩ | ⟨p, hp, _⟩
  · by_cases hpn : p = []
    · subst hpn; left; refine ⟨[], ?_⟩
      have := congrArg List.reverse hp; simpa [List.reverse_append] using this.symm
    · right; refine ⟨p.reverse, List.reverse_ne_nil_iff.mpr hpn, ?_⟩
      have := congrArg List.reverse hp; simpa [List.reverse_append] using this
  · left; refine ⟨p.reverse, ?_⟩
    have := congrArg List.reverse hp; simpa [List.reverse_append] using this

private theorem digitStr_length_ge {a : ℕ → ℕ} (pos : ∀ i, 0 < a i) (n : ℕ) :
    n ≤ (digitStr a n).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step a n, List.length_append]
    obtain ⟨d, t, hd, _⟩ := starts (pos n)
    rw [hd, List.length_cons]
    omega

private theorem D_val_append_rep_zero (t : ℕ) :
    V (List.replicate t 0) = 0 := by
  unfold V; rw [List.reverse_replicate]
  induction t with
  | zero => simp
  | succ t _ => simp [List.replicate_succ, Nat.ofDigits_cons]

private theorem ends_in_nonzero_block {a : ℕ → ℕ} {r N_g g k v x1 x2 j_cut : ℕ}
    {P_sum u_end rest_d pref_all : List ℕ}
    (ha : Valid a) (cut : Guarded a r)
    (late_g : ∀ j ≥ N_g, 10^g ∣ a j)
    (hg : 0 < g) (hgk : g + (D ((Finset.range N_g).sup a)).length ≤ k)
    (hx1_nz : x1 ≠ 0) (_hx1_lt : x1 < 10)
    (hx2_nz : x2 ≠ 0) (hx2_lt : x2 < 10)
    (hj_ge : max r N_g + 1 ≤ j_cut)
    (hsum_suf : P_sum ≠ [] ∧
      pref_all ++ u_end =
        P_sum ++ List.replicate (k - g) 0 ++ ([x2] ++ List.replicate (g - 1) 0 ++ [x1] ++ List.replicate v 0))
    (hu_ne : u_end ≠ [])
    (hu_head : u_end.head hu_ne ≠ 0)
    (hcut_eq : D (a j_cut) = u_end ++ rest_d)
    (hprev_eq : ∃ pref_p, pref_all = pref_p ++ D (a (j_cut - 1))) :
    u_end = [x2] ++ List.replicate (g - 1) 0 ++ [x1] ++ List.replicate v 0 ∧
      ∃ q < N_g, a q = 10^(g - 1) * x2 := by
  let target := [x2] ++ List.replicate (g - 1) 0 ++ [x1] ++ List.replicate v 0
  let mid := List.replicate (k - g) 0
  let full := mid ++ target
  have hlen_target : target.length = g + 1 + v := by
    simp only [target, List.length_append, List.length_singleton, List.length_replicate]
    omega
  have hlen_full : full.length = k + 1 + v := by
    simp only [full, mid, List.length_append, List.length_replicate, hlen_target]
    omega
  have heq_str : pref_all ++ u_end = (P_sum ++ mid) ++ target := by
    simpa [full, mid, target, List.append_assoc] using hsum_suf.2
  have hzero_at : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length),
      L = full → (idx < k - g ∨ (k - g + 1 ≤ idx ∧ idx < k) ∨ k + 1 ≤ idx) →
      L[idx]'hidx = 0 := by
    intro L idx hidx hL hcase
    subst hL
    have hmid_len : mid.length = k - g := by simp [mid]
    rcases hcase with h1 | ⟨h2, h3⟩ | h4
    · change (mid ++ target)[idx]'hidx = 0
      rw [List.getElem_append_left (by omega)]
      exact List.getElem_replicate _
    · change (mid ++ target)[idx]'hidx = 0
      rw [List.getElem_append_right (by omega)]
      have hsub : target[idx - mid.length]'(by omega) =
          (List.replicate (g - 1) 0)[idx - mid.length - 1]'(by simp; omega) := by
        have hteq : target = [x2] ++ (List.replicate (g - 1) 0 ++ ([x1] ++ List.replicate v 0)) := by
          simp [target]
        rw [List.getElem_of_eq hteq (by omega)]
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_singleton]
        exact List.getElem_append_left (by simp; omega)
      exact hsub.trans (List.getElem_replicate _)
    · change (mid ++ target)[idx]'hidx = 0
      rw [List.getElem_append_right (by omega)]
      have hsub : target[idx - mid.length]'(by omega) =
          (List.replicate v 0)[idx - mid.length - (g + 1)]'(by simp; omega) := by
        dsimp only [target]
        rw [List.getElem_append_right (by simp; omega)]
        simp
      exact hsub.trans (List.getElem_replicate _)
  have hval_pre : V ([x2] ++ List.replicate (g - 1) 0) = 10^(g - 1) * x2 := by
    rw [concat, D_val_append_rep_zero]
    simp [V, List.length_replicate]
  have hnd_x2 (pre0 : List ℕ) : ¬ 10^g ∣ V (pre0 ++ [x2] ++ List.replicate (g - 1) 0) :=
    not_dvd_append_zeros hx2_nz hx2_lt (by omega : g - 1 < g)
  rcases append_suffix_cases heq_str with ⟨pre, hpre⟩ | ⟨p_short, hp_ne, hp_eq⟩
  · -- `u_end.length ≥ target.length`: split further against `full = mid ++ target`.
    have heq_full : pref_all ++ u_end = P_sum ++ full := by
      simpa [full, mid, target, List.append_assoc] using hsum_suf.2
    rcases append_suffix_cases heq_full with ⟨pre1, hpre1⟩ | ⟨p_mid, hp_mid_ne, hp_mid_eq⟩
    · -- `u_end = pre1 ++ full`. Must have `pre1 = []` else `k_sparse_cut_len` fails!
      by_cases hpre1_ne : pre1 = []
      · subst hpre1_ne
        rw [List.nil_append] at hpre1
        -- Impossible: `u_end` starts in `mid` (if `k - g > 0`) or IS `target` (if `k - g = 0`).
        by_cases hkg : k - g = 0
        · have hu_eq : u_end = target := by simp [hpre1, full, mid, hkg]
          refine ⟨hu_eq, ?_⟩
          have hD_j : D (a j_cut) = ([x2] ++ List.replicate (g - 1) 0) ++ x1 :: (List.replicate v 0 ++ rest_d) := by
            rw [hcut_eq, hu_eq]; simp [target, List.append_assoc]
          have hnd : ¬ 10^g ∣ V ([x2] ++ List.replicate (g - 1) 0) :=
            by simpa [List.nil_append] using hnd_x2 []
          obtain ⟨q, hq_lt, hq_eq⟩ := k_sparse_cut cut late_g (by omega) (ha.1 j_cut) hx1_nz (by simp) hD_j hnd
          exact ⟨q, hq_lt, hq_eq.trans hval_pre⟩
        · exfalso
          have h0 : u_end.head hu_ne = 0 := by
            have hidx : 0 < full.length := by omega
            have := hzero_at full 0 hidx rfl (Or.inl (by omega))
            have hhd : u_end.head hu_ne = u_end[0]'(List.length_pos_iff.mpr hu_ne) := List.head_eq_getElem _
            rw [hhd]; simpa [hpre1] using this
          exact hu_head h0
      · exfalso
        have hD_j : D (a j_cut) =
            (pre1 ++ mid ++ [x2] ++ List.replicate (g - 1) 0) ++
              x1 :: (List.replicate v 0 ++ rest_d) := by
          rw [hcut_eq, hpre1]; simp [full, mid, target, List.append_assoc]
        have hu1_ne : pre1 ++ mid ++ [x2] ++ List.replicate (g - 1) 0 ≠ [] := by simp
        have hnd : ¬ 10^g ∣ V (pre1 ++ mid ++ [x2] ++ List.replicate (g - 1) 0) := by
          simpa [List.append_assoc] using hnd_x2 (pre1 ++ mid)
        have hlen := k_sparse_cut_len cut late_g (by omega) (ha.1 j_cut) hx1_nz hu1_ne hD_j hnd
        have hlen_pre1 : 1 ≤ pre1.length := List.length_pos_iff.mpr hpre1_ne
        simp only [List.length_append, mid, List.length_singleton, List.length_replicate] at hlen
        omega
    · -- `full = p_mid ++ u_end` with `p_mid ≠ []` and `u_end = pre ++ target`.
      by_cases hpre_ne : pre = []
      · subst hpre_ne
        rw [List.nil_append] at hpre
        refine ⟨hpre, ?_⟩
        have hD_j : D (a j_cut) = ([x2] ++ List.replicate (g - 1) 0) ++ x1 :: (List.replicate v 0 ++ rest_d) := by
          rw [hcut_eq, hpre]; simp [target, List.append_assoc]
        have hnd : ¬ 10^g ∣ V ([x2] ++ List.replicate (g - 1) 0) := by
          change ¬ 10^g ∣ V ([] ++ [x2] ++ List.replicate (g - 1) 0)
          exact hnd_x2 []
        obtain ⟨q, hq_lt, hq_eq⟩ := k_sparse_cut cut late_g (by omega) (ha.1 j_cut) hx1_nz (by simp) hD_j hnd
        exact ⟨q, hq_lt, hq_eq.trans hval_pre⟩
      · exfalso
        have hpm_len : p_mid.length + u_end.length = k + 1 + v := by
          have h := congrArg List.length hp_mid_eq
          simp [full, mid, target] at h
          omega
        have hpre_len : u_end.length = pre.length + g + 1 + v := by
          have := congrArg List.length hpre
          rw [List.length_append, hlen_target] at this; omega
        have hpm_pos : 1 ≤ p_mid.length := List.length_pos_iff.mpr hp_mid_ne
        have hpr_pos : 1 ≤ pre.length := List.length_pos_iff.mpr hpre_ne
        have h0 : u_end.head hu_ne = 0 := by
          have hidx : p_mid.length < full.length := by omega
          have := hzero_at full p_mid.length hidx rfl (Or.inl (by omega))
          have hhd : u_end.head hu_ne = u_end[0]'(List.length_pos_iff.mpr hu_ne) := List.head_eq_getElem _
          have helem : full[p_mid.length]'hidx = u_end[0]'(List.length_pos_iff.mpr hu_ne) := by
            simp only [hp_mid_eq]
            rw [List.getElem_append_right le_rfl]
            simp
          rw [hhd, ← helem]; exact this
        exact hu_head h0
  · exfalso
    -- `target = p_short ++ u_end` with `p_short ≠ []`, so `u_end.length ≤ g + v`.
    have hlen_u : u_end.length < target.length := by
      have h : target.length = p_short.length + u_end.length := by
        rw [hp_eq, List.length_append]
      have hp0 := List.length_pos_iff.mpr hp_ne
      omega
    have hps_pos : 1 ≤ p_short.length := List.length_pos_iff.mpr hp_ne
    have hps_lt : p_short.length < g + 1 + v := by
      have h : target.length = p_short.length + u_end.length := by
        rw [hp_eq, List.length_append]
      have hu0 := List.length_pos_iff.mpr hu_ne
      omega
    by_cases hps_g : p_short.length = g
    · -- `u_end = [x1] ++ 0^v`, so `a (j_cut - 1)` ends in `[x2] ++ 0^{g - 1}`, contradicting `10^g ∣ a (j_cut - 1)`!
      have hp_eq' : p_short = [x2] ++ List.replicate (g - 1) 0 := by
        have h1 : (p_short ++ u_end).take g = ([x2] ++ List.replicate (g - 1) 0 ++ ([x1] ++ List.replicate v 0)).take g := by
          rw [← hp_eq]; simp [target, List.append_assoc]
        rw [List.take_left' hps_g, List.take_left' (by simp; omega)] at h1
        exact h1
      have hdiv_prev : 10^g ∣ a (j_cut - 1) := late_g (j_cut - 1) (by omega)
      have hlen_prev : g ≤ (D (a (j_cut - 1))).length := by
        have hge : 10^g ≤ a (j_cut - 1) := Nat.le_of_dvd (ha.1 (j_cut - 1)) hdiv_prev
        have hlt : g < (Nat.digits 10 (a (j_cut - 1))).length :=
          (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr hge
        simpa only [D, List.length_reverse] using hlt.le
      obtain ⟨pref_p, hpref_p⟩ := hprev_eq
      have hconcat_eq : (pref_p ++ D (a (j_cut - 1))) ++ u_end = ((P_sum ++ mid) ++ p_short) ++ u_end := by
        rw [← hpref_p, heq_str, hp_eq]; simp [List.append_assoc]
      have hleft_eq : pref_p ++ D (a (j_cut - 1)) = (P_sum ++ mid) ++ p_short :=
        List.append_cancel_right hconcat_eq
      have hdrop_eq := congrArg (fun l => l.drop (l.length - g)) hleft_eq
      have hlen_lhs : (pref_p ++ D (a (j_cut - 1))).length - g = pref_p.length + ((D (a (j_cut - 1))).length - g) := by
        rw [List.length_append]; omega
      have hlen_rhs : ((P_sum ++ mid) ++ p_short).length - g = (P_sum ++ mid).length := by
        rw [List.length_append, hps_g, Nat.add_sub_cancel]
      have hd_prev : (D (a (j_cut - 1))).drop ((D (a (j_cut - 1))).length - g) = p_short := by
        rw [hlen_lhs, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          Nat.add_sub_cancel_left] at hdrop_eq
        rw [hlen_rhs, List.drop_left] at hdrop_eq
        exact hdrop_eq
      have htake_prev : D (a (j_cut - 1)) =
          (D (a (j_cut - 1))).take ((D (a (j_cut - 1))).length - g) ++ ([x2] ++ List.replicate (g - 1) 0) := by
        have := (List.take_append_drop ((D (a (j_cut - 1))).length - g) (D (a (j_cut - 1)))).symm
        rwa [hd_prev, hp_eq'] at this
      have hval_prev : a (j_cut - 1) =
          V (([x2] ++ List.replicate (g - 1) 0)) +
            10^g * V ((D (a (j_cut - 1))).take ((D (a (j_cut - 1))).length - g)) := by
        have hv1 := congrArg V htake_prev
        rw [eval_digits, concat] at hv1
        have hlen_ps : ([x2] ++ List.replicate (g - 1) 0).length = g := by simp; omega
        rw [hlen_ps] at hv1
        exact hv1
      rw [hval_prev] at hdiv_prev
      have hbad : 10^g ∣ V ([x2] ++ List.replicate (g - 1) 0) :=
        (Nat.dvd_add_iff_left (dvd_mul_right (10^g) _)).mpr hdiv_prev
      exact hnd_x2 [] (by simpa using hbad)
    · -- Leading digit of `u_end` lies in `0^{g-1}` or `0^v`, contradicting `u_head ≠ 0`.
      have h0 : u_end.head hu_ne = 0 := by
        have hidx : k - g + p_short.length < full.length := by omega
        have hcase : (k - g + p_short.length < k - g) ∨
            (k - g + 1 ≤ k - g + p_short.length ∧ k - g + p_short.length < k) ∨
            k + 1 ≤ k - g + p_short.length := by omega
        have hz := hzero_at full (k - g + p_short.length) hidx rfl hcase
        have hhd : u_end.head hu_ne = u_end[0]'(List.length_pos_iff.mpr hu_ne) := List.head_eq_getElem _
        have hfull_eq : full = (mid ++ p_short) ++ u_end := by
          simp [full, hp_eq]
        have helem : full[k - g + p_short.length]'hidx = u_end[0]'(List.length_pos_iff.mpr hu_ne) := by
          simp only [hfull_eq]
          rw [List.getElem_append_right (by simp [mid])]
          simp [mid]
        rw [hhd, ← helem]; exact hz
      exact hu_head h0

private theorem vanishes_sum_gap_forces_term {a : ℕ → ℕ} {r N_g g k i v x1 x2 Q : ℕ}
    (ha : Valid a) (cut : Guarded a r)
    (late_g : ∀ j ≥ N_g, 10^g ∣ a j)
    (hg : 0 < g) (hgk : g + (D ((Finset.range N_g).sup a)).length ≤ k)
    (hx1_nz : x1 ≠ 0) (hx1_lt : x1 < 10)
    (hx2_nz : x2 ≠ 0) (hx2_lt : x2 < 10)
    (hQ_pos : 0 < Q)
    (hsum_eq : sums a i = 10^v * (x1 + 10^g * x2 + 10^(k + 1) * Q))
    (hA_i : (digitStr a (i + 1)).length < (digitStr (sums a) (i + 1)).length)
    (hi_big : (digitStr a (max r N_g + 2)).length ≤ i) :
    (∃ l, a l = 10^v * (x1 + 10^g * x2)) ∧
    (∃ q < N_g, a q = 10^(g - 1) * x2) := by
  let s_val := x1 + 10^g * x2
  have hs_pos : 0 < s_val := by unfold s_val; positivity
  have hD_s : D s_val = [x2] ++ List.replicate (g - 1) 0 ++ [x1] := by
    have h1 := Nat.digits_append_zeroes_append_digits (b := 10) (k := g - 1) (n := x1)
      (by decide) (by omega : 0 < x2)
    have hlen_x1 : (Nat.digits 10 x1).length = 1 := by
      rw [Nat.digits_of_lt 10 x1 hx1_nz hx1_lt]; simp
    rw [hlen_x1, show 1 + (g - 1) = g by omega,
      Nat.digits_of_lt 10 x1 hx1_nz hx1_lt, Nat.digits_of_lt 10 x2 hx2_nz hx2_lt] at h1
    change [x1] ++ List.replicate (g - 1) 0 ++ [x2] = Nat.digits 10 s_val at h1
    unfold D
    rw [← h1, List.reverse_append, List.reverse_append, List.reverse_replicate]
    simp
  have hD_sum : D (sums a i) =
      D Q ++ List.replicate (k - g) 0 ++ ([x2] ++ List.replicate (g - 1) 0 ++ [x1] ++ List.replicate v 0) := by
    have hs_len : (Nat.digits 10 s_val).length = g + 1 := by
      have := congrArg List.length hD_s
      simp only [D, List.length_reverse, List.length_append, List.length_singleton,
        List.length_replicate] at this
      omega
    have hinner := Nat.digits_append_zeroes_append_digits (b := 10) (k := k - g) (n := s_val)
      (by decide) hQ_pos
    rw [hs_len, show g + 1 + (k - g) = k + 1 by omega] at hinner
    have houter := Nat.digits_append_zeroes_append_digits (b := 10) (k := v) (n := 0)
      (by decide) (show 0 < s_val + 10^(k + 1) * Q by positivity)
    simp only [Nat.digits_zero, List.length_nil, Nat.zero_add, List.nil_append] at houter
    unfold D
    rw [hsum_eq, ← houter, ← hinner, List.reverse_append, List.reverse_append, List.reverse_append,
      List.reverse_replicate, List.reverse_replicate]
    have hDs : (Nat.digits 10 s_val).reverse = [x2] ++ List.replicate (g - 1) 0 ++ [x1] := hD_s
    rw [hDs]
    simp [List.append_assoc]
  have hD_target : D (10^v * s_val) = [x2] ++ List.replicate (g - 1) 0 ++ [x1] ++ List.replicate v 0 := by
    have houter := Nat.digits_append_zeroes_append_digits (b := 10) (k := v) (n := 0) (by decide) hs_pos
    simp only [Nat.digits_zero, List.length_nil, Nat.zero_add, List.nil_append] at houter
    unfold D
    rw [← houter, List.reverse_append, List.reverse_replicate]
    exact congrArg (· ++ List.replicate v 0) hD_s
  have hDQ_ne : D Q ≠ [] := List.reverse_ne_nil_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hQ_pos.ne')
  have hPsum_ne : digitStr (sums a) i ++ D Q ≠ [] := List.append_ne_nil_of_right_ne_nil _ hDQ_ne
  obtain ⟨j, _, w, d, tail, hd, hsum_str, hterm_str⟩ := locate ha hA_i
  have hj_big : max r N_g + 2 ≤ j := by
    by_contra! hlt
    have hlen1 := digitStr_length_ge (fun t => show 0 < sums a t by unfold sums; have := ha.1 t; omega) (i + 1)
    have hlen2 : (digitStr (sums a) (i + 1)).length ≤ (digitStr a (j + 1)).length := by
      rw [hsum_str, step a j, hterm_str]
      simp
    have hlen3 := (digitStr_prefix_le (a := a) (show j + 1 ≤ max r N_g + 2 by omega)).length_le
    omega
  have hsum_rhs : digitStr (sums a) (i + 1) =
      (digitStr (sums a) i ++ D Q) ++ List.replicate (k - g) 0 ++
        ([x2] ++ List.replicate (g - 1) 0 ++ [x1] ++ List.replicate v 0) := by
    rw [step (sums a) i, hD_sum]
    simp [List.append_assoc]
  by_cases hw : w = []
  · subst hw
    rw [List.append_nil] at hsum_str
    cases j with
    | zero => omega
    | succ j' =>
      have hu_ne : D (a j') ≠ [] :=
        List.reverse_ne_nil_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (ha.1 j').ne')
      have hu_head : (D (a j')).head hu_ne ≠ 0 := by
        obtain ⟨b0, t0, hb0, hbnz⟩ := starts (ha.1 j')
        simp [hb0, hbnz]
      have hprev_eq : ∃ pref_p, digitStr a j' = pref_p ++ D (a (j' - 1)) := by
        cases j' with
        | zero => omega
        | succ j'' => exact ⟨digitStr a j'', by simpa using step a j''⟩
      have hres := ends_in_nonzero_block ha cut late_g hg hgk hx1_nz hx1_lt hx2_nz hx2_lt
        (j_cut := j') (P_sum := digitStr (sums a) i ++ D Q) (u_end := D (a j'))
        (rest_d := []) (pref_all := digitStr a j')
        (by omega) ⟨hPsum_ne, by rw [← step a j', ← hsum_str, hsum_rhs]⟩
        hu_ne hu_head (by simp) hprev_eq
      refine ⟨⟨j', ?_⟩, hres.2⟩
      have := congrArg V hres.1
      rw [eval_digits, ← hD_target, eval_digits] at this
      exact this
  · have hpos_w : 0 < V w := (prefix_value (ha.1 j) hw hterm_str).1
    have hD_w : D (V w) = w := digits_of_prefix_val (ha.1 j) hw hterm_str
    have hw_head : w.head hw ≠ 0 := by
      obtain ⟨b0, t0, hb0, hbnz⟩ := starts hpos_w
      rw [hD_w] at hb0
      simp [hb0, hbnz]
    have hprev_eq : ∃ pref_p, digitStr a j = pref_p ++ D (a (j - 1)) := by
      cases j with
      | zero => omega
      | succ j'' => exact ⟨digitStr a j'', by simpa using step a j''⟩
    have hres := ends_in_nonzero_block ha cut late_g hg hgk hx1_nz hx1_lt hx2_nz hx2_lt
      (j_cut := j) (P_sum := digitStr (sums a) i ++ D Q) (u_end := w)
      (rest_d := d :: tail) (pref_all := digitStr a j)
      (by omega) ⟨hPsum_ne, by rw [← hsum_str, hsum_rhs]⟩
      hw hw_head hterm_str hprev_eq
    have hterm' : D (a j) = D (V w) ++ d :: tail := by rwa [hD_w]
    obtain ⟨l, _, hl⟩ := cut j (by omega) (V w) d tail hpos_w hd hterm'
    refine ⟨⟨l, ?_⟩, hres.2⟩
    have hvw : V w = 10^v * s_val := by
      rw [hres.1, ← hD_target, eval_digits]
    exact hl.trans hvw

private theorem q_div_pos {b k : ℕ} (hb_nz : b % 10 ≠ 0) (hgap : 10^k ∣ (b / 10))
    (hlong : 1 < (D b).length) : 0 < b / 10 / 10^k := by
  have hlen_b : (D b).length = (D (b / 10)).length + 1 := by
    have h2 := Nat.digits_add 10 (by decide) (b % 10) (b / 10) (Nat.mod_lt b (by decide)) (Or.inl hb_nz)
    rw [Nat.mod_add_div] at h2; simp [D, h2]
  have hq : 0 < b / 10 := by
    by_contra! hz
    have hz0 : b / 10 = 0 := Nat.eq_zero_of_le_zero hz
    have h0 : (D 0).length = 0 := by simp [D]
    rw [hz0, h0] at hlen_b; omega
  exact Nat.div_pos (Nat.le_of_dvd hq hgap) (by positivity)

/-- Valuation-gap theorem under `Vanishes` (upward step `v_{i+1} = v_i + g`):
when two sufficiently late terms have trailing-zero counts `v` and `v + g`
(`0 < g`, `g + L_g ≤ k`) and long significant parts (`> L_k + 1` digits), their
adjacent sum forces an earlier term `(10^g * x2 + x1) * 10^v` (`x1 = b1 % 10`,
`x2 = b2 % 10`) AND forces `x2 * 10^(g - 1) ∈ {a q | q < N_g}`. -/
theorem vanishes_close_val_forces_small_term {a : ℕ → ℕ} {r N_g N_k g k : ℕ}
    (ha : Valid a) (cut : Guarded a r)
    (late_g : ∀ j ≥ N_g, 10^g ∣ a j)
    (late_k : ∀ j ≥ N_k, 10^k ∣ a j)
    (hg : 0 < g)
    (hgk : g + (D ((Finset.range N_g).sup a)).length ≤ k) :
    ∃ I, ∀ i ≥ I, ∀ v b1 b2,
      a i = 10^v * b1 → a (i + 1) = 10^(v + g) * b2 →
      b1 % 10 ≠ 0 → b2 % 10 ≠ 0 →
      (D ((Finset.range N_k).sup a)).length + 1 < (D b1).length →
      (D ((Finset.range N_k).sup a)).length + 1 < (D b2).length →
      (∃ l, a l = 10^v * (b1 % 10 + 10^g * (b2 % 10))) ∧
      (∃ q < N_g, a q = 10^(g - 1) * (b2 % 10)) := by
  obtain ⟨A, hA⟩ := ahead ha
  refine ⟨max (max r (max N_g N_k)) (max A (digitStr a (max r N_g + 2)).length), ?_⟩
  intro i hi v b1 b2 hb1 hb2 hnz1 hnz2 hlong1 hlong2
  have hgap1 : 10^k ∣ (b1 / 10) := vanishes_trailing_gap cut late_k (by omega) hb1 hnz1 hlong1
  have hgap2 : 10^k ∣ (b2 / 10) := vanishes_trailing_gap cut late_k (by omega) hb2 hnz2 hlong2
  have hsum_eq : sums a i =
      10^v * (b1 % 10 + 10^g * (b2 % 10) +
        10^(k + 1) * (b1 / 10 / 10^k + 10^g * (b2 / 10 / 10^k))) := by
    have e1 : b1 = b1 % 10 + 10 * (b1 / 10) := (Nat.mod_add_div b1 10).symm
    have e2 : b2 = b2 % 10 + 10 * (b2 / 10) := (Nat.mod_add_div b2 10).symm
    have q1 : b1 / 10 = 10^k * (b1 / 10 / 10^k) := (Nat.mul_div_cancel' hgap1).symm
    have q2 : b2 / 10 = 10^k * (b2 / 10 / 10^k) := (Nat.mul_div_cancel' hgap2).symm
    unfold sums
    conv_lhs => rw [hb1, hb2, e1, e2, q1, q2]
    rw [pow_add 10 v g]
    ring
  have hQ_pos : 0 < b1 / 10 / 10^k + 10^g * (b2 / 10 / 10^k) := by
    have := q_div_pos hnz1 hgap1 (by omega); omega
  exact vanishes_sum_gap_forces_term ha cut late_g hg hgk hnz1 (Nat.mod_lt b1 (by decide))
    hnz2 (Nat.mod_lt b2 (by decide)) hQ_pos hsum_eq (hA i (by omega)) (by omega)

/-- Symmetric downward valuation-gap theorem (`v_i = v_{i+1} + g`, `0 < g`). -/
theorem vanishes_close_val_forces_small_term_down {a : ℕ → ℕ} {r N_g N_k g k : ℕ}
    (ha : Valid a) (cut : Guarded a r)
    (late_g : ∀ j ≥ N_g, 10^g ∣ a j)
    (late_k : ∀ j ≥ N_k, 10^k ∣ a j)
    (hg : 0 < g)
    (hgk : g + (D ((Finset.range N_g).sup a)).length ≤ k) :
    ∃ I, ∀ i ≥ I, ∀ v b1 b2,
      a i = 10^(v + g) * b1 → a (i + 1) = 10^v * b2 →
      b1 % 10 ≠ 0 → b2 % 10 ≠ 0 →
      (D ((Finset.range N_k).sup a)).length + 1 < (D b1).length →
      (D ((Finset.range N_k).sup a)).length + 1 < (D b2).length →
      (∃ l, a l = 10^v * (b2 % 10 + 10^g * (b1 % 10))) ∧
      (∃ q < N_g, a q = 10^(g - 1) * (b1 % 10)) := by
  obtain ⟨A, hA⟩ := ahead ha
  refine ⟨max (max r (max N_g N_k)) (max A (digitStr a (max r N_g + 2)).length), ?_⟩
  intro i hi v b1 b2 hb1 hb2 hnz1 hnz2 hlong1 hlong2
  have hgap1 : 10^k ∣ (b1 / 10) := vanishes_trailing_gap cut late_k (by omega) hb1 hnz1 hlong1
  have hgap2 : 10^k ∣ (b2 / 10) := vanishes_trailing_gap cut late_k (by omega) hb2 hnz2 hlong2
  have hsum_eq : sums a i =
      10^v * (b2 % 10 + 10^g * (b1 % 10) +
        10^(k + 1) * (b2 / 10 / 10^k + 10^g * (b1 / 10 / 10^k))) := by
    have e1 : b1 = b1 % 10 + 10 * (b1 / 10) := (Nat.mod_add_div b1 10).symm
    have e2 : b2 = b2 % 10 + 10 * (b2 / 10) := (Nat.mod_add_div b2 10).symm
    have q1 : b1 / 10 = 10^k * (b1 / 10 / 10^k) := (Nat.mul_div_cancel' hgap1).symm
    have q2 : b2 / 10 = 10^k * (b2 / 10 / 10^k) := (Nat.mul_div_cancel' hgap2).symm
    unfold sums
    conv_lhs => rw [hb1, hb2, e1, e2, q1, q2]
    rw [pow_add 10 v g]
    ring
  have hQ_pos : 0 < b2 / 10 / 10^k + 10^g * (b1 / 10 / 10^k) := by
    have := q_div_pos hnz2 hgap2 (by omega); omega
  exact vanishes_sum_gap_forces_term ha cut late_g hg hgk hnz2 (Nat.mod_lt b2 (by decide))
    hnz1 (Nat.mod_lt b1 (by decide)) hQ_pos hsum_eq (hA i (by omega)) (by omega)

/-- Equal-valuation carry law under `Vanishes`: when two sufficiently late long
terms share the same trailing-zero count `v` and carry (`10 < b1 % 10 + b2 % 10`),
their adjacent sum forces an earlier term equal to `10^v * (b1 % 10 + b2 % 10)`
AND forces `1 ∈ {a q | q < N_1}`. -/
theorem vanishes_equal_val_carry_forces_term {a : ℕ → ℕ} {r N_1 N_k k : ℕ}
    (ha : Valid a) (cut : Guarded a r)
    (late_1 : ∀ j ≥ N_1, 10^1 ∣ a j)
    (late_k : ∀ j ≥ N_k, 10^k ∣ a j)
    (hk1 : 1 + (D ((Finset.range N_1).sup a)).length ≤ k) :
    ∃ I, ∀ i ≥ I, ∀ v b1 b2,
      a i = 10^v * b1 → a (i + 1) = 10^v * b2 →
      b1 % 10 ≠ 0 → b2 % 10 ≠ 0 →
      10 < b1 % 10 + b2 % 10 →
      (D ((Finset.range N_k).sup a)).length + 1 < (D b1).length →
      (D ((Finset.range N_k).sup a)).length + 1 < (D b2).length →
      (∃ l, a l = 10^v * (b1 % 10 + b2 % 10)) ∧
      (∃ q < N_1, a q = 1) := by
  obtain ⟨A, hA⟩ := ahead ha
  refine ⟨max (max r (max N_1 N_k)) (max A (digitStr a (max r N_1 + 2)).length), ?_⟩
  intro i hi v b1 b2 hb1 hb2 hnz1 hnz2 hcarry hlong1 hlong2
  have hgap1 : 10^k ∣ (b1 / 10) := vanishes_trailing_gap cut late_k (by omega) hb1 hnz1 hlong1
  have hgap2 : 10^k ∣ (b2 / 10) := vanishes_trailing_gap cut late_k (by omega) hb2 hnz2 hlong2
  let y1 := b1 % 10 + b2 % 10 - 10
  have hy1_nz : y1 ≠ 0 := by omega
  have hy1_lt : y1 < 10 := by omega
  have hsum_eq : sums a i =
      10^v * (y1 + 10^1 * 1 + 10^(k + 1) * (b1 / 10 / 10^k + b2 / 10 / 10^k)) := by
    have e1 : b1 = b1 % 10 + 10 * (b1 / 10) := (Nat.mod_add_div b1 10).symm
    have e2 : b2 = b2 % 10 + 10 * (b2 / 10) := (Nat.mod_add_div b2 10).symm
    have q1 : b1 / 10 = 10^k * (b1 / 10 / 10^k) := (Nat.mul_div_cancel' hgap1).symm
    have q2 : b2 / 10 = 10^k * (b2 / 10 / 10^k) := (Nat.mul_div_cancel' hgap2).symm
    have hy : y1 + 10^1 * 1 = b1 % 10 + b2 % 10 := by omega
    unfold sums
    conv_lhs => rw [hb1, hb2, e1, e2, q1, q2]
    rw [hy]
    ring
  have hQ_pos : 0 < b1 / 10 / 10^k + b2 / 10 / 10^k :=
    Nat.add_pos_left (q_div_pos hnz1 hgap1 (by omega)) _
  have hres := vanishes_sum_gap_forces_term ha cut late_1 (by decide : 0 < 1) hk1
    hy1_nz hy1_lt (by decide : (1 : ℕ) ≠ 0) (by decide : (1 : ℕ) < 10) hQ_pos hsum_eq
    (hA i (by omega)) (by omega)
  refine ⟨?_, by simpa using hres.2⟩
  obtain ⟨l, hl⟩ := hres.1
  exact ⟨l, by simpa only [pow_one, mul_one, show y1 + 10 = b1 % 10 + b2 % 10 by omega] using hl⟩

end Sum301.TerminalZero
