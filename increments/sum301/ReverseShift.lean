import Bridge
import MissingEnding

/-!
# Strict weakening of Shift.lean (R1.H2.R2.H2.R1) and Window.lean (R1.H2.R1.H2.R1)
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-29).

Shows that the exact reverse-de-Bruijn deficit hypothesis of Shift.lean (`H1 ∧ H2`)
can be replaced by the single `liminf = 0` condition
`∀ L K, ∃ n ≥ K, ∃ M, L * (B n M).card < (A n M).card`
(dropping both the right-deficit `R` and the uniform constant `c`), and also
derives the unconditional bound `(B n M).card ≤ 10 * (10^n - (A n M).card)`
and the asymptotic-prefix-density-1 corollary. Also gives the coupled-window
weakening of `Window.lean` (`R1.H2.R1.H2.R1`).
-/

namespace Sum301.ReverseShift
open OMA.S_oeis_a301743
open scoped Classical

/-- The single `liminf = 0` reverse-de-Bruijn deficit condition, strictly weaker
than the pair `(Shift.H1, Shift.H2)` of `R1.H2.R2.H2.R1`. -/
def WeakReverseShift : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1,109,878,8,6,14,20,3,4,2,37,63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i+1)) n = digitStr a (n+1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n+1) ∧ (∀ i ≤ n, a i ≠ a (n+1)) ∧ (∃ u, D r = D (a (n+1)) ++ u ∧ ∀ v, u ≠ 0::v)) ∧
      ∀ x, 0 < x → (∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0::v) → (∀ i ≤ n, a i ≠ x) → a (n+1) ≤ x) →
    let P := fun (N x : ℕ) => ∃ i, 12 ≤ i ∧ i < N ∧ D x <+: D (a i)
    let A := fun n N : ℕ => (Finset.range (10^n)).filter (P N)
    let B := fun n N : ℕ => (A n N).filter (fun x => ∃ d < 10, (x + 10^n*d)/10 ∉ A n N)
    ∀ L K : ℕ, ∃ n ≥ K, ∃ M : ℕ, L * (B n M).card < (A n M).card

/-- `Shift.H1 ∧ Shift.H2` strictly implies `WeakReverseShift`. -/
theorem weak_of_shift (h1 : OMA.R_oeis_a301743_R1_H2_R2_H2_R1.H1)
    (h2 : OMA.R_oeis_a301743_R1_H2_R2_H2_R1.H2) : WeakReverseShift := by
  intro a seed law P A B L K
  obtain ⟨c, hc⟩ := h2 a seed law
  obtain ⟨n, hn, N, hN⟩ := h1 a seed law (L * c) K
  obtain ⟨M, hM, hB⟩ := hc n N
  refine ⟨n, hn, M, ?_⟩
  have hgrow : (A n N).card ≤ (A n M).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hr, j, hj, hj', hp⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hr, j, hj, lt_of_lt_of_le hj' hM, hp⟩
  have hmul : L * (B n M).card ≤ (L * c) * (((A n N).filter (fun x => ∃ d < 10, ¬ P N (10*x+d))).card + 1) := by
    calc
      L * (B n M).card ≤ L * (c * (((A n N).filter (fun x => ∃ d < 10, ¬ P N (10*x+d))).card + 1)) :=
        Nat.mul_le_mul_left L hB
      _ = (L * c) * (((A n N).filter (fun x => ∃ d < 10, ¬ P N (10*x+d))).card + 1) := by ring
  exact hmul.trans_lt (hN.trans_le hgrow)

/-- `WeakReverseShift` alone implies the exact suffix exposure hypothesis `R1.H2.R2.H2`. -/
theorem shift_of_weak (hw : WeakReverseShift) : OMA.R_oeis_a301743_R1_H2_R2.H2 := by
  intro a seed law i d z e u he _ hn
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  change D (a i) = d :: (z ++ e :: u) at he
  let P := fun (N x : ℕ) => ∃ j, 12 ≤ j ∧ j < N ∧ D x <+: D (a j)
  let A := fun n N : ℕ => (Finset.range (10^n)).filter (P N)
  let B := fun n N : ℕ => (A n N).filter (fun x => ∃ v < 10, (x + 10^n*v)/10 ∉ A n N)
  have digit (v : ℕ) (hv : v ∈ e :: u) : v < 10 := by
    have hv' : v ∈ D (a i) := by rw [he]; exact List.mem_cons_of_mem _ (List.mem_append_right z hv)
    exact Nat.digits_lt_base (by decide : 1 < 10)
      (by simpa [D] using hv' : v ∈ Nat.digits 10 (a i))
  let p := Nat.ofDigits 10 (e::u).reverse
  have hp : D p = e::u := by
    dsimp [D, p]
    rw [Nat.digits_ofDigits 10 (by decide) _ (fun v hv => digit v (List.mem_reverse.mp hv)) ?_,
      List.reverse_reverse]
    intro h
    rw [List.getLast_eq_head_reverse h]
    simpa using hn
  have pp : 0 < p := by
    by_contra! h
    have h0 : p = 0 := by omega
    simp [D, h0] at hp
  let k := (Nat.digits 10 p).length
  have hpk : p < 10^k := (Nat.digits_length_le_iff (by decide : 1 < 10) p).mp le_rfl
  obtain ⟨n, hnk, M, hM⟩ := hw a seed law (10^k) k
  change 10^k * (B n M).card < (A n M).card at hM
  have small : 10^k * (B n M).card < (10 - 1) * (A n M).card + (B n M).card := by omega
  have move : ∀ x ∈ A n M, x ∉ B n M → ∀ v < 10, (x + 10^n*v)/10 ∈ A n M := by
    intro x hx hgood v hv
    by_contra h
    exact hgood (Finset.mem_filter.mpr ⟨hx, v, hv, h⟩)
  obtain ⟨x, hx, hq⟩ := OMA.R_oeis_a301743_R1_H2_R2_H2_R1.covers (by decide : 1 < 10)
    (A n M) (B n M) (fun _ h => Finset.mem_range.mp (Finset.mem_filter.mp h).1) move hnk small hpk
  obtain ⟨j, hj, _, hpre⟩ := (Finset.mem_filter.mp hx).2
  have hl : (Nat.digits 10 (x % 10^(n-k))).length ≤ n-k :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (Nat.mod_lt _ (by positivity))
  have ht := Nat.digits_append_zeroes_append_digits (b := 10)
    (k := n - k - (Nat.digits 10 (x % 10^(n-k))).length) (n := x % 10^(n-k)) (by decide) pp
  rw [Nat.add_sub_of_le hl, ← hq, Nat.mod_add_div, hq] at ht
  refine ⟨j, hj, List.IsPrefix.trans ?_ hpre⟩
  rw [← hp]
  dsimp only [D]
  rw [← ht, List.reverse_append]
  exact ⟨_, rfl⟩

/-- `FullGrowth` together with `WeakReverseShift` resolves the full A301743 conjecture. -/
theorem perm_of_growth_and_weak_shift (g : OMA.R_oeis_a301743_R1_H2_R2.H1)
    (hw : WeakReverseShift) :
    ∀ a : ℕ → ℕ, IsLexEarliest a →
      Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  intro a ha
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  refine ⟨hv.2.1, hv.1, ?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have aux (j : ℕ) : ∃ i, 0 < j → j < m → a i = j := by
      by_cases h : 0 < j ∧ j < m
      · obtain ⟨i, hi⟩ := ih j h.2 h.1; exact ⟨i, fun _ _ => hi⟩
      · exact ⟨0, fun hj hjm => (h ⟨hj, hjm⟩).elim⟩
    choose f hf using aux
    let N := (Finset.range m).sup f + 1
    have covered (j : ℕ) (hj : 0 < j) (hjm : j < m) : ∃ i < N, a i = j :=
      ⟨f j, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.mpr hjm)), hf j hj hjm⟩
    by_contra missing
    obtain ⟨n, hn, b, hb, same, hnm⟩ :=
      OMA.R_oeis_a301743_R1_H2_R2.main g (shift_of_weak hw) a ha hv m N hm covered
        (fun i _ he => missing ⟨i, he⟩)
    have le : a n ≤ m := by rw [ha n]; exact Nat.sInf_le ⟨b, hb, same, hnm⟩
    obtain ⟨i, hi, eq⟩ := covered (a n) (hv.1 n) (le.lt_of_ne (fun h => missing ⟨n, h⟩))
    exact (lt_of_lt_of_le hi hn).ne (hv.2.1 eq)

/-- For any finite subset `S ⊆ Finset.range (10^n)`, the reverse-de-Bruijn deficit
is bounded by `10` times the number of missing integers in `[0, 10^n)`. -/
theorem reverse_deficit_le_ten_missing {n : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.range (10^n)) :
    (S.filter (fun x => ∃ d < 10, (x + 10^n * d) / 10 ∉ S)).card ≤
      10 * (Finset.range (10^n) \ S).card := by
  let Miss := Finset.range (10^n) \ S
  let T := (Miss ×ˢ Finset.range 10).image (fun z => (z.1 % 10^n) * 10 % 10^n + z.2)
  have hsub : S.filter (fun x => ∃ d < 10, (x + 10^n * d) / 10 ∉ S) ⊆ T := by
    intro x hx
    obtain ⟨hxS, d, hd, hnot⟩ := Finset.mem_filter.mp hx
    have hxlt : x < 10^n := Finset.mem_range.mp (hS hxS)
    let y := (x + 10^n * d) / 10
    have hylt : y < 10^n := by
      dsimp only [y]
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
      have h1 : 10^n * d ≤ 10^n * 9 := Nat.mul_le_mul_left _ (by omega)
      omega
    have hymiss : y ∈ Miss := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hylt, hnot⟩
    refine Finset.mem_image.mpr ⟨(y, x % 10), Finset.mem_product.mpr
      ⟨hymiss, Finset.mem_range.mpr (Nat.mod_lt x (by decide))⟩, ?_⟩
    cases n with
    | zero =>
      simp only [pow_zero] at hxlt ⊢
      have : x = 0 := by omega
      simp [this, Nat.mod_one]
    | succ m =>
      have hpow : 10^(m + 1) = 10 * 10^m := pow_succ' 10 m
      have hyeq : y = x / 10 + 10^m * d := by
        dsimp only [y]
        rw [hpow, show 10 * 10^m * d = 10 * (10^m * d) by ring,
          Nat.add_mul_div_left _ _ (by decide : 0 < 10)]
      have hqlt : x / 10 < 10^m :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by rw [← pow_succ]; exact hxlt)
      change (y % 10^(m + 1)) * 10 % 10^(m + 1) + x % 10 = x
      rw [Nat.mod_eq_of_lt hylt, hyeq, Nat.add_mul,
        show 10^m * d * 10 = 10^(m + 1) * d by rw [hpow]; ring,
        Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by rw [hpow, Nat.mul_comm 10]; exact Nat.mul_lt_mul_of_pos_right hqlt (by decide))]
      omega
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_range, Nat.mul_comm]

/-- Pointwise asymptotic-density-1 corollary: if `Prefixes a 12` achieves upper
decimal density `1`, then `a` hits every positive integer (without assuming `FullGrowth`
or `WeakReverseShift` separately). -/
theorem perm_of_limsup_density_one {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hdens : ∀ L : ℕ, ∃ n ≥ L,
      L * (10^n - (levels (Prefixes a 12) n).card) < (levels (Prefixes a 12) n).card) :
    ∀ m : ℕ, 0 < m → ∃ i, a i = m := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  intro m hm
  let p := 1 + 10 * m
  let k := (Nat.digits 10 p).length
  have hp_pos : 0 < p := by unfold p; omega
  have hp_lt : p < 10^k := (Nat.digits_length_le_iff (by decide : 1 < 10) p).mp le_rfl
  obtain ⟨n, hn, hbig⟩ := hdens (10^k)
  have hnk : k ≤ n := (Nat.lt_pow_self (by decide : 1 < 10)).le.trans hn
  let S := levels (Prefixes a 12) n
  let Q := 10^(n - k)
  have hpow : 10^n = Q * 10^k := by
    dsimp only [Q]; rw [← pow_add, Nat.sub_add_cancel hnk]
  have hhit : ∃ x ∈ S, x / Q = p := by
    by_contra! hno
    let block := (Finset.range Q).image (fun r => Q * p + r)
    have hdisj : Disjoint block S := by
      rw [Finset.disjoint_left]
      intro x hxb hxs
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hxb
      have hrQ : r < Q := Finset.mem_range.mp hr
      have hdiv : (Q * p + r) / Q = p := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity : 0 < Q),
          Nat.div_eq_of_lt hrQ, Nat.zero_add]
      exact hno _ hxs hdiv
    have hsub : block ⊆ Finset.range (10^n) := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      have hrQ : r < Q := Finset.mem_range.mp hr
      refine Finset.mem_range.mpr ?_
      have h1 : Q * (p + 1) ≤ Q * 10^k := Nat.mul_le_mul_left Q hp_lt
      rw [Nat.mul_succ, ← hpow] at h1
      omega
    have hcard_block : block.card = Q := by
      have hinj : Function.Injective (fun r => Q * p + r) := fun _ _ h => Nat.add_left_cancel h
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hle : block.card + S.card ≤ 10^n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_card (Finset.union_subset hsub (Finset.filter_subset _ _))).trans
        (by rw [Finset.card_range])
    have hQ : Q ≤ 10^n - S.card := by omega
    have hSle : S.card ≤ 10^n := by
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have h1 : 10^k * Q ≤ 10^k * (10^n - S.card) := Nat.mul_le_mul_left _ hQ
    rw [Nat.mul_comm (10^k) Q, ← hpow] at h1
    have hSle2 : S.card ≤ 10^n := hSle
    exact (lt_of_le_of_lt hSle2 (h1.trans_lt (by
      have hbad : 10^k * (10^n - S.card) < S.card := hbig
      omega))).false
  obtain ⟨x, hx, hdiv⟩ := hhit
  obtain ⟨_, i, hi, w, hw⟩ := Finset.mem_filter.mp hx
  have hl : (Nat.digits 10 (x % Q)).length ≤ n - k :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (Nat.mod_lt _ (by positivity))
  have hs := Nat.digits_append_zeroes_append_digits (b := 10)
    (k := n - k - (Nat.digits 10 (x % Q)).length) (n := x % Q) (by decide) hp_pos
  rw [Nat.add_sub_of_le hl, ← hdiv, Nat.mod_add_div] at hs
  have hpm : Nat.digits 10 (x / Q) = 1 :: Nat.digits 10 m := by
    rw [hdiv]
    exact Nat.digits_add 10 (by decide) 1 m (by decide) (Or.inl (by decide))
  rw [hpm] at hs
  rw [← hs, List.reverse_append, List.reverse_cons, List.append_assoc, List.append_assoc] at hw
  obtain ⟨j, _, hj⟩ := OMA.R_oeis_a301743_R1_H2_R1_H2_R1.guarded_cut ha hv hi
    (m := m) hm (d := 1) (by decide) hw.symm
  exact ⟨j, hj⟩

/-- Coupled-window weakening of `Window.lean` (`R1.H2.R1.H2.R1`): `H1` and `H2`
only need to hold simultaneously at arbitrarily large windows `(n, n + k)`. -/
theorem leading_block_coupled (P : ℕ → Prop) :
    let A := fun t : ℕ => (Finset.range (10^t)).filter P
    let B := fun t => (A t).filter (fun y => ∃ d, y < 10^(d + 1) ∧ ¬ P (y % 10^d))
    (∀ k L M : ℕ, 0 < k → ∃ n ≥ M,
      2 * (10^k * (A n).card) < 2 * (A (n + k)).card + (A n).card ∧
      L * (B (n + k)).card ≤ (A (n + k)).card) →
    ∀ k p : ℕ, 0 < k → p < 10^k → ∀ M, ∃ n ≥ M, ∃ x, P x ∧ x / 10^n = p := by
  intro A B hcoupled k p hk hp M
  let D := 10^k
  let t := k * D
  obtain ⟨n, hn, hg', hs'⟩ := hcoupled k ((2 * D + 1) * t) M hk
  refine ⟨n, hn, ?_⟩
  by_contra bad
  have bound : (A (n + k)).card ≤ (D - 1) * (A n).card + t * (B (n + k)).card :=
    OMA.R_oeis_a301743_R1_H2_R1_H2_R1.missing_block P n k p hp (fun x hx eq => bad ⟨x, hx, eq⟩)
  have hpos : 0 < D := by unfold D; positivity
  have hmul : (D - 1) * (A n).card + (A n).card = D * (A n).card := by
    rw [← Nat.succ_mul, show (D - 1).succ = D by omega]
  change 2 * (D * (A n).card) < 2 * (A (n + k)).card + (A n).card at hg'
  have small : (A n).card < 2 * (t * (B (n + k)).card) := by omega
  have larger := Nat.mul_lt_mul_of_pos_left small hpos
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc 2 D, Nat.mul_assoc 2,
    Nat.mul_assoc D] at hs'
  rw [Nat.mul_left_comm D 2] at larger
  omega

end Sum301.ReverseShift
