import Repaint
/-!
# Polynomial-logarithmic frequency bounds on OEIS A303462

Formalizes the frequency bounds of @Ho2ru (A303462 board note 2663052):
* `B N r`: maximum count of any length-`r` decimal word lying wholly inside individual
  terms among the first `N` (with `B N 0 = cut N`),
* `A N r`: maximum count of any length-`r` decimal word in `D[0, cut N)`, allowing crossings
  (with `A N 0 = cut N`),
* `Z N r`: count of `r` consecutive zeros (always internal, with `Z N 0 = cut N`).

Main results (with explicit absolute constants, zero `sorry`, pure `ℕ` core plus `ℝ` forms):
* `internal_freq_bound` / `B_le_rpow`: `B N r ≤ C * (r + 1)^16 * cut N * 10^(-2r/3)`,
* `stream_freq_bound` / `A_le_rpow`:   `A N r ≤ C * (r + 1)^16 * (cut N * 10^(-r/3) + 1)`,
* `zero_run_bound` / `Z_le_rpow`:      `Z N r ≤ C * (r + 1)^24 * cut N * 10^(-r)`.

Also exposes reusable helpers `free_pattern_bound`, `sigOf`, `chargedOf`, `sig_card_ge`,
and `row_count_le` for `SharpLength.lean` and `ParityCounts.lean`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-! ## Definitions and basic properties -/

/-- Occurrences of `u` wholly inside individual terms `p < N` (equals `cut N` for `r = 0`). -/
def internalCount (N : ℕ) {r : ℕ} (u : Fin r → Fin 10) : ℕ :=
  if r = 0 then cut N
  else ∑ p ∈ Finset.range N,
    ((Finset.range (W p).length).filter fun j =>
      j + r ≤ (W p).length ∧ ∀ t : Fin r, (W p).getD (j + t.val) 0 = (u t).val).card

/-- Occurrences of `u` in `D[0, cut N)`, allowing term-boundary crossings (`cut N` for `r = 0`). -/
def streamCount (N : ℕ) {r : ℕ} (u : Fin r → Fin 10) : ℕ :=
  if r = 0 then cut N
  else ((Finset.range (cut N)).filter fun y =>
    y + r ≤ cut N ∧ ∀ t : Fin r, D (y + t.val) = (u t).val).card

/-- Maximum internal count over all length-`r` decimal words. -/
def B (N r : ℕ) : ℕ :=
  Finset.univ.sup fun u : Fin r → Fin 10 => internalCount N u

/-- Maximum unrestricted count in `D[0, cut N)` over all length-`r` decimal words. -/
def A (N r : ℕ) : ℕ :=
  Finset.univ.sup fun u : Fin r → Fin 10 => streamCount N u

/-- Count of `r` consecutive zeros inside terms (equivalently in `D[0, cut N)`). -/
def Z (N r : ℕ) : ℕ :=
  internalCount N (fun _ : Fin r => ⟨0, by decide⟩)

theorem internalCount_le_cut (N : ℕ) {r : ℕ} (u : Fin r → Fin 10) :
    internalCount N u ≤ cut N := by
  unfold internalCount
  split
  · exact le_rfl
  · calc
      ∑ p ∈ Finset.range N,
          ((Finset.range (W p).length).filter fun j =>
            j + r ≤ (W p).length ∧ ∀ t : Fin r, (W p).getD (j + t.val) 0 = (u t).val).card
        ≤ ∑ p ∈ Finset.range N, (Finset.range (W p).length).card :=
          Finset.sum_le_sum fun p _ => Finset.card_filter_le _ _
      _ = ∑ p ∈ Finset.range N, (W p).length := by simp
      _ = cut N := by
          induction N with
          | zero => simp [cut0]
          | succ k ih => rw [Finset.sum_range_succ, ih, add]

theorem streamCount_le_cut (N : ℕ) {r : ℕ} (u : Fin r → Fin 10) :
    streamCount N u ≤ cut N := by
  unfold streamCount
  split
  · exact le_rfl
  · exact (Finset.card_filter_le _ _).trans (by simp)

theorem B_le_cut (N r : ℕ) : B N r ≤ cut N :=
  Finset.sup_le fun u _ => internalCount_le_cut N u

theorem A_le_cut (N r : ℕ) : A N r ≤ cut N :=
  Finset.sup_le fun u _ => streamCount_le_cut N u

theorem Z_le_cut (N r : ℕ) : Z N r ≤ cut N :=
  internalCount_le_cut N _

theorem internalCount_le_B (N : ℕ) {r : ℕ} (u : Fin r → Fin 10) :
    internalCount N u ≤ B N r :=
  Finset.le_sup (f := fun v : Fin r → Fin 10 => internalCount N v) (Finset.mem_univ u)

theorem streamCount_le_A (N : ℕ) {r : ℕ} (u : Fin r → Fin 10) :
    streamCount N u ≤ A N r :=
  Finset.le_sup (f := fun v : Fin r → Fin 10 => streamCount N v) (Finset.mem_univ u)

theorem Z_le_B (N r : ℕ) : Z N r ≤ B N r :=
  internalCount_le_B N _

theorem cut_eq_sum_lengths (N : ℕ) : cut N = ∑ p ∈ Finset.range N, (W p).length := by
  induction N with
  | zero => simp [cut0]
  | succ k ih => rw [Finset.sum_range_succ, ← ih, add]

theorem internalCount_le_streamCount (N : ℕ) {r : ℕ} (u : Fin r → Fin 10) :
    internalCount N u ≤ streamCount N u := by
  unfold internalCount streamCount
  split
  · exact le_rfl
  rename_i hr
  let pairs := (Finset.range N).sigma fun p =>
    (Finset.range (W p).length).filter fun j =>
      j + r ≤ (W p).length ∧ ∀ t : Fin r, (W p).getD (j + t.val) 0 = (u t).val
  have hcard : pairs.card =
      ∑ p ∈ Finset.range N,
        ((Finset.range (W p).length).filter fun j =>
          j + r ≤ (W p).length ∧ ∀ t : Fin r, (W p).getD (j + t.val) 0 = (u t).val).card := by
    rw [Finset.card_sigma]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun x => cut x.1 + x.2)
  · intro x hx
    have hp : x.1 < N := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1
    have hmem := Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2
    have hroom : x.2 + r ≤ (W x.1).length := hmem.2.1
    have hcut_le : cut (x.1 + 1) ≤ cut N := mono.monotone hp
    rw [add] at hcut_le
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
      by dsimp only; omega, ?_⟩
    intro t
    dsimp only
    rw [Nat.add_assoc, digit x.1 (x.2 + t.val) (by omega)]
    exact hmem.2.2 t
  · intro x hx y hy heq
    dsimp only at heq
    have hxlen : x.2 < (W x.1).length :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1
    have hylen : y.2 < (W y.1).length :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).1
    have hpeq : x.1 = y.1 := by
      rcases lt_trichotomy x.1 y.1 with h | h | h
      · have := mono.monotone (show x.1 + 1 ≤ y.1 by omega); rw [add] at this; omega
      · exact h
      · have := mono.monotone (show y.1 + 1 ≤ x.1 by omega); rw [add] at this; omega
    exact Sigma.ext hpeq (heq_of_eq (by rw [hpeq] at heq; omega))

theorem B_le_A (N r : ℕ) : B N r ≤ A N r :=
  Finset.sup_le fun u _ => (internalCount_le_streamCount N u).trans (streamCount_le_A N u)

/-- Every run of `r` zeros in `D[0, cut N)` lies wholly inside a single term,
since every term starts with a nonzero digit. -/
theorem Z_eq_streamCount_zero (N r : ℕ) :
    Z N r = streamCount N (fun _ : Fin r => ⟨0, by decide⟩) := by
  apply le_antisymm (internalCount_le_streamCount N _)
  change streamCount N (fun _ : Fin r => ⟨0, by decide⟩) ≤
    internalCount N (fun _ : Fin r => ⟨0, by decide⟩)
  unfold internalCount streamCount
  split
  · exact le_rfl
  rename_i hr
  let zeros := (Finset.range (cut N)).filter fun y =>
    y + r ≤ cut N ∧ ∀ t : Fin r, D (y + t.val) = 0
  let pairs := (Finset.range N).sigma fun p =>
    (Finset.range (W p).length).filter fun j =>
      j + r ≤ (W p).length ∧ ∀ t : Fin r, (W p).getD (j + t.val) 0 = 0
  have hcard : pairs.card =
      ∑ p ∈ Finset.range N,
        ((Finset.range (W p).length).filter fun j =>
          j + r ≤ (W p).length ∧ ∀ t : Fin r, (W p).getD (j + t.val) 0 = 0).card := by
    rw [Finset.card_sigma]
  rw [← hcard]
  have hloc (y : ℕ) (hy : y ∈ zeros) :
      ∃ p < N, cut p ≤ y ∧ y + r ≤ cut (p + 1) := by
    obtain ⟨p, hlo, hhi⟩ := locate y
    have hy_mem := Finset.mem_filter.mp hy
    have hltN : p < N := by
      by_contra! hge
      have := mono.monotone hge
      have := Finset.mem_range.mp hy_mem.1
      omega
    refine ⟨p, hltN, hlo, ?_⟩
    by_contra! hcross
    have hpos : cut (p + 1) - y < r := by omega
    have h0 := hy_mem.2.2 ⟨cut (p + 1) - y, hpos⟩
    simp only [Nat.add_sub_of_le hhi.le] at h0
    have hnz : D (cut (p + 1)) ≠ 0 := by
      have hd := digit (p + 1) 0 (headsize (step (p + 1)).1.1)
      simp only [Nat.add_zero] at hd
      rw [hd]
      exact lead (step (p + 1)).1.1
    exact hnz h0
  let pick (y : ℕ) : Σ _p : ℕ, ℕ :=
    if h : y ∈ zeros then
      let p := Classical.choose (hloc y h)
      ⟨p, y - cut p⟩
    else ⟨0, 0⟩
  apply Finset.card_le_card_of_injOn pick
  · intro y hy
    have hy' : y ∈ zeros := Finset.mem_coe.mp hy
    have hspec := Classical.choose_spec (hloc y hy')
    dsimp only [pick]; rw [dif_pos hy']
    have hpN : Classical.choose (hloc y hy') < N := hspec.1
    have hlo : cut (Classical.choose (hloc y hy')) ≤ y := hspec.2.1
    have hhi : y + r ≤ cut (Classical.choose (hloc y hy') + 1) := hspec.2.2
    rw [add] at hhi
    have hy_mem := Finset.mem_filter.mp hy'
    refine Finset.mem_sigma.mpr ?_
    dsimp only
    refine ⟨Finset.mem_range.mpr hpN,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩⟩
    intro t
    have hd := digit (Classical.choose (hloc y hy')) (y - cut (Classical.choose (hloc y hy')) + t.val) (by omega)
    rw [← hd, show cut (Classical.choose (hloc y hy')) + (y - cut (Classical.choose (hloc y hy')) + t.val) = y + t.val by omega]
    exact hy_mem.2.2 t
  · intro y₁ hy₁ y₂ hy₂ heq
    have hy1 : y₁ ∈ zeros := Finset.mem_coe.mp hy₁
    have hy2 : y₂ ∈ zeros := Finset.mem_coe.mp hy₂
    have h1 := Classical.choose_spec (hloc y₁ hy1)
    have h2 := Classical.choose_spec (hloc y₂ hy2)
    dsimp only [pick] at heq
    rw [dif_pos hy1, dif_pos hy2] at heq
    have hp : Classical.choose (hloc y₁ hy1) = Classical.choose (hloc y₂ hy2) :=
      congrArg Sigma.fst heq
    have ho : y₁ - cut (Classical.choose (hloc y₁ hy1)) =
        y₂ - cut (Classical.choose (hloc y₂ hy2)) :=
      eq_of_heq (Sigma.mk.inj heq).2
    rw [hp] at ho h1
    omega

/-- Standalone copy of the `2 * log10 p + 5` length bound from `Repaint.crop`
(kept `private` to avoid any name clash with `LongPrefix.length_le_two_log10`). -/
private theorem len_le_two_log10 {p : ℕ} (_hp : 0 < p) :
    (W p).length ≤ 2 * Nat.log 10 p + 5 := by
  by_cases hsmall : (W p).length < 4
  · omega
  let v := ((W p).length - 2) / 2
  have vpos : 0 < v := by dsimp [v]; omega
  have hroom : 0 + 2 * v + 2 ≤ (W p).length := by dsimp [v]; omega
  have hex : ∀ f : Fin (v - 1) → Fin 10, ∃ i < p, Painted p 0 v i f :=
    fun f => crop vpos hroom f
  let pick (f : Fin (v - 1) → Fin 10) : ℕ := Classical.choose (hex f)
  have pick_spec (f : Fin (v - 1) → Fin 10) : pick f < p ∧ Painted p 0 v (pick f) f :=
    Classical.choose_spec (hex f)
  have hcard : (Finset.univ : Finset (Fin (v - 1) → Fin 10)).card ≤ (Finset.range p).card := by
    apply Finset.card_le_card_of_injOn pick
    · intro f _
      exact Finset.mem_range.mpr (pick_spec f).1
    · intro f _ g _ heq
      have hf := (pick_spec f).2
      have hg := (pick_spec g).2
      rw [heq] at hf
      funext j
      apply Fin.ext
      rw [← hf.free j, ← hg.free j]
  have hpow : 10 ^ (v - 1) ≤ p := by
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Finset.card_range] using hcard
  have hlog : v - 1 ≤ Nat.log 10 p := Nat.le_log_of_pow_le (by decide) hpow
  dsimp [v] at hlog
  omega

theorem pow_half_le_cut_of_B_pos {N r : ℕ} (hpos : 0 < B N r) :
    10 ^ (r / 2) ≤ 100 * cut N := by
  by_cases hr0 : r = 0
  · subst hr0
    by_cases hN : N = 0
    · subst hN; simp [B, internalCount, cut0] at hpos
    · have : 1 ≤ cut N := (show 1 ≤ N by omega).trans (longer_tape N)
      omega
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ
    (fun v : Fin r → Fin 10 => internalCount N v) Finset.univ_nonempty
  have hupos : 0 < internalCount N u :=
    lt_of_lt_of_le hpos (Finset.sup_le fun v hv => hu v hv)
  unfold internalCount at hupos
  rw [if_neg hr0] at hupos
  obtain ⟨p, hpN, hpc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hupos.ne'
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpc)
  have hlen : r ≤ (W p).length := by
    have := (Finset.mem_filter.mp hj).2.1
    omega
  have hp_lt : p < N := Finset.mem_range.mp hpN
  have hN_le : N ≤ cut N := longer_tape N
  by_cases hp0 : p = 0
  · subst hp0
    have h0 := cap 0
    rw [cut0] at h0
    have : r / 2 = 0 := by omega
    rw [this, pow_zero]
    omega
  · have hlb := len_le_two_log10 (by omega : 0 < p)
    have hhalf : r / 2 ≤ Nat.log 10 p + 2 := by omega
    calc
      10 ^ (r / 2) ≤ 10 ^ (Nat.log 10 p + 2) := Nat.pow_le_pow_right (by decide) hhalf
      _ = 100 * 10 ^ Nat.log 10 p := by rw [pow_add]; ring
      _ ≤ 100 * p := Nat.mul_le_mul_left 100 (Nat.pow_log_le_self 10 hp0)
      _ ≤ 100 * cut N := Nat.mul_le_mul_left 100 (by omega)

/-! ## Shortened row signatures and envelope bounds -/

/-- Shortened automatic-endpoint signature `(r', par, forcedDigits)` of a term,
with `forcedDigits` stored as a `List ℕ` of length `r'` (0 on free positions). -/
abbrev ShortSig := ℕ × Fin 2 × List ℕ

/-- The shortened forced signature of term `p` at length `keepLen p`. -/
def sigOf (p : ℕ) : ShortSig :=
  let r' := keepLen p
  let par : Fin 2 := ⟨cut p % 2, Nat.mod_lt _ (by decide)⟩
  (r', par, (List.range r').map fun j => if (cut p + j) % 2 = 0 then (W p).getD j 0 else 0)

/-- The set of terms `i < N` matching signature `s` (of exact length `s.1` and matching
all positions `j < s.1` with `(s.2.1 + j) % 2 = 0`). -/
def chargedOf (N : ℕ) (s : ShortSig) : Finset ℕ :=
  (Finset.range N).filter fun i =>
    (W i).length = s.1 ∧
    ∀ j < s.1, (s.2.1.val + j) % 2 = 0 → (W i).getD j 0 = s.2.2.getD j 0

/-- The signature of term `i` seen with forced parity `par`. -/
def sigAtPar (i : ℕ) (par : Fin 2) : ShortSig :=
  ((W i).length, par,
    (List.range (W i).length).map fun j => if (par.val + j) % 2 = 0 then (W i).getD j 0 else 0)

theorem sigOf_len_eq (p : ℕ) : (sigOf p).1 = keepLen p := rfl
theorem sigOf_par_val (p : ℕ) : (sigOf p).2.1.val = cut p % 2 := rfl

theorem sigOf_forced_getD {p j : ℕ} (hj : j < keepLen p) (he : (cut p + j) % 2 = 0) :
    (sigOf p).2.2.getD j 0 = (W p).getD j 0 := by
  unfold sigOf
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range, if_pos he]

theorem sigOf_free_odd_of_ge2 {p : ℕ} (h : 2 ≤ (W p).length) :
    ((sigOf p).2.1.val + (sigOf p).1) % 2 = 1 := by
  unfold sigOf keepLen cutBack
  dsimp only
  omega

theorem sigOf_wellformed {p : ℕ} (_h : 2 ≤ (W p).length) :
    (sigOf p).2.2.length = (sigOf p).1 ∧
    ∀ j < (sigOf p).1, ((sigOf p).2.1.val + j) % 2 ≠ 0 → (sigOf p).2.2.getD j 0 = 0 := by
  unfold sigOf
  dsimp only
  refine ⟨by simp, fun j hj hne => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range,
    if_neg (by omega)]

/-- If `i ∈ chargedOf N s` and `s` is well-formed, then `s = sigAtPar i s.2.1`. -/
theorem eq_sigAtPar_of_mem_charged {N i : ℕ} {s : ShortSig}
    (hwf : s.2.2.length = s.1 ∧ ∀ j < s.1, (s.2.1.val + j) % 2 ≠ 0 → s.2.2.getD j 0 = 0)
    (hi : i ∈ chargedOf N s) : s = sigAtPar i s.2.1 := by
  have hm := (Finset.mem_filter.mp hi).2
  rcases s with ⟨r', par, vals⟩
  dsimp only at hm hwf
  unfold sigAtPar
  refine Prod.ext hm.1.symm (Prod.ext rfl ?_)
  apply List.ext_getElem (by simp [hwf.1, hm.1])
  intro j hj1 hj2
  rw [← List.getD_eq_getElem _ 0 hj1, ← List.getD_eq_getElem _ 0 hj2]
  have hjr : j < r' := by
    have : (r', par, vals).2.2.length = r' := hwf.1
    omega
  rw [List.getD_eq_getElem _ _ hj2, List.getElem_map, List.getElem_range]
  by_cases he : (par.val + j) % 2 = 0
  · rw [if_pos he, ← hm.2 j hjr he]
  · rw [if_neg he, hwf.2 j hjr he]

/-- Helper: build an explicit bijection between free indices `< t` with `(par + j) % 2 = 1`
and `Fin ((t + par) / 2)`. -/
def freePos (par k : ℕ) : ℕ := 2 * k + (1 - par % 2)

theorem freePos_lt {t par k : ℕ} (hk : k < (t + par % 2) / 2) : freePos par k < t := by
  unfold freePos; omega

theorem freePos_parity (par k : ℕ) : (par + freePos par k) % 2 = 1 := by
  unfold freePos; omega

theorem freePos_injective (par : ℕ) : Function.Injective (freePos par) := by
  intro a b h; unfold freePos at h; omega

theorem eq_freePos_of_odd {par j : ℕ} (ho : (par + j) % 2 = 1) :
    freePos par (j / 2) = j := by
  unfold freePos; omega

theorem div_two_lt_free_count {t par j : ℕ} (hj : j < t) (ho : (par + j) % 2 = 1) :
    j / 2 < (t + par % 2) / 2 := by
  omega

/-- Lower bound on `chargedOf N (sigOf p)`: every legal free completion of the shortened
automatic-endpoint prefix of `p` occurs strictly earlier than `p < N`. -/
theorem sig_card_ge {N p : ℕ} (hpN : p < N)
    (hge : 4 ≤ (W p).length ∨ ((W p).length = 3 ∧ cut p % 2 = 1)) :
    9 * 10 ^ (((keepLen p + cut p % 2) / 2) - 1) ≤ (chargedOf N (sigOf p)).card := by
  let r' := keepLen p
  let par := cut p % 2
  let f' := (r' + par) / 2
  have hge3 : 3 ≤ (W p).length := by rcases hge with h | ⟨h, _⟩ <;> omega
  have hr'_pos : 1 ≤ r' := by
    change 1 ≤ (W p).length - (1 + (cut p + (W p).length) % 2); omega
  have hr'_lt : r' < (W p).length := by
    change (W p).length - (1 + (cut p + (W p).length) % 2) < (W p).length; omega
  have hodd : (cut p + r') % 2 = 1 := by
    have : r' = (W p).length - (1 + (cut p + (W p).length) % 2) := rfl; omega
  have hf'_pos : 1 ≤ f' := by
    change 1 ≤ (r' + par) / 2
    have hr'_def : r' = (W p).length - (1 + (cut p + (W p).length) % 2) := rfl
    have hpar_def : par = cut p % 2 := rfl
    rcases hge with h4 | ⟨h3, hpar1⟩ <;> omega
  -- Uniform embedding of `Fin 9 × (Fin (f' - 1) → Fin 10)` gives `9 * 10^(f' - 1)` completions.
  let assign9 (d : Fin 9) (g : Fin (f' - 1) → Fin 10) (j : ℕ) : ℕ :=
    if (cut p + j) % 2 = 0 then (W p).getD j 0
    else if j / 2 = 0 then d.val + 1
    else if h : j / 2 - 1 < f' - 1 then (g ⟨j / 2 - 1, h⟩).val
    else 1
  have ex9 (z : Fin 9 × (Fin (f' - 1) → Fin 10)) : ∃ i ∈ chargedOf N (sigOf p),
      (W i).getD (freePos par 0) 0 = z.1.val + 1 ∧
      ∀ q : Fin (f' - 1), (W i).getD (freePos par (q.val + 1)) 0 = (z.2 q).val := by
    have hsup : Supports 0 (assign9 z.1 z.2) := by
      constructor
      · intro j
        dsimp only [assign9]
        split
        · exact word_bound _ _
        split
        · omega
        split
        · exact Fin.isLt _
        · decide
      · intro _
        dsimp only [assign9]
        split
        · exact lead (step p).1.1
        · simp
    obtain ⟨x, hx, lx, wx⟩ := large_word (assign9 z.1 z.2) hsup (r' - 1)
    rw [Nat.sub_add_cancel hr'_pos] at lx wx
    have hfits : Fits (stream p) x := by
      apply compatible (lx.trans_lt hr'_lt)
      · rw [lx]
        intro j hj he
        rw [wx j hj]; dsimp only [assign9]; rw [if_pos he]
      · rw [lx]
        intro he
        omega
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (earlier hx hfits (shorter (lx.trans_lt hr'_lt)))
    have ip : i < p := by rwa [terms_length] at hi
    have aw : W i = word x := by
      have eq := terms_getD_eq_a (n := i + 1) (N := p) (by omega) (by omega)
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
      rw [W, ← eq]
    have hpar_mod : par % 2 = par := Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    refine ⟨i, ?_, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ip.trans hpN), ?_, ?_⟩
      · rw [aw, lx]; rfl
      · intro j hj hf
        have hfe : (cut p + j) % 2 = 0 := by
          change (cut p % 2 + j) % 2 = 0 at hf; omega
        rw [aw, wx j hj]; dsimp only [assign9]; rw [if_pos hfe, sigOf_forced_getD hj hfe]
    · have hp0_lt : freePos par 0 < r' := freePos_lt (by rw [hpar_mod]; omega)
      have hp0_odd : (cut p + freePos par 0) % 2 ≠ 0 := by
        have := freePos_parity par 0
        change (cut p % 2 + freePos par 0) % 2 = 1 at this; omega
      have hdiv0 : freePos par 0 / 2 = 0 := by unfold freePos; omega
      rw [aw, wx _ hp0_lt]; dsimp only [assign9]; rw [if_neg hp0_odd, if_pos hdiv0]
    · intro q
      have hpos_lt : freePos par (q.val + 1) < r' := freePos_lt (by rw [hpar_mod]; omega)
      have hpos_odd : (cut p + freePos par (q.val + 1)) % 2 ≠ 0 := by
        have := freePos_parity par (q.val + 1)
        change (cut p % 2 + freePos par (q.val + 1)) % 2 = 1 at this; omega
      have hdiv_ne0 : freePos par (q.val + 1) / 2 ≠ 0 := by unfold freePos; omega
      have hdiv : freePos par (q.val + 1) / 2 - 1 = q.val := by unfold freePos; omega
      rw [aw, wx _ hpos_lt]; dsimp only [assign9]; rw [if_neg hpos_odd, if_neg hdiv_ne0]
      simp only [hdiv, dif_pos q.isLt]
  let pick (z : Fin 9 × (Fin (f' - 1) → Fin 10)) : ℕ := Classical.choose (ex9 z)
  have hspec (z : Fin 9 × (Fin (f' - 1) → Fin 10)) :
      pick z ∈ chargedOf N (sigOf p) ∧
      (W (pick z)).getD (freePos par 0) 0 = z.1.val + 1 ∧
      ∀ q : Fin (f' - 1), (W (pick z)).getD (freePos par (q.val + 1)) 0 = (z.2 q).val :=
    Classical.choose_spec (ex9 z)
  have hcard : (Finset.univ : Finset (Fin 9 × (Fin (f' - 1) → Fin 10))).card ≤
      (chargedOf N (sigOf p)).card := by
    apply Finset.card_le_card_of_injOn pick
    · intro z _
      exact (hspec z).1
    · intro z₁ _ z₂ _ heq
      have h1 := hspec z₁
      have h2 := hspec z₂
      rw [heq] at h1
      apply Prod.ext
      · apply Fin.ext
        have := h1.2.1.symm.trans h2.2.1
        omega
      · funext q
        apply Fin.ext
        exact (h1.2.2 q).symm.trans (h2.2.2 q)
  simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] using hcard

/-- General upper bound on terms `p < N` sharing a shortened signature `s`, a fixed
length `t` (with `t = s.1 + 1` or `t = s.1 + 2`), and fixed values on a set `K` of
free positions `< t`. -/
theorem row_count_le_single {N : ℕ} {s : ShortSig} {t : ℕ}
    (ht : t = s.1 + 1 ∨ t = s.1 + 2)
    (hodd : (s.2.1.val + s.1) % 2 = 1)
    (K : Finset ℕ)
    (hK_lt : ∀ j ∈ K, j < t)
    (hK_free : ∀ j ∈ K, (s.2.1.val + j) % 2 = 1)
    (val : ℕ → ℕ) :
    ((Finset.range N).filter fun p =>
      sigOf p = s ∧ (W p).length = t ∧ ∀ j ∈ K, (W p).getD j 0 = val j).card ≤
      (if t = s.1 + 2 then 10 else 1) * 10 ^ ((s.1 + s.2.1.val) / 2 + 1 - K.card) := by
  let par := s.2.1.val
  let f := (t + par) / 2
  have hf_eq : f = (s.1 + par) / 2 + 1 := by
    change (t + par) / 2 = (s.1 + par) / 2 + 1
    rcases ht with rfl | rfl <;> omega
  let allFree : Finset ℕ := (Finset.range t).filter fun j => (par + j) % 2 = 1
  have hallFree_card : allFree.card = f := by
    have hbij := Finset.card_le_card_of_injOn (fun j => j / 2)
      (s := allFree) (t := Finset.range f)
      (fun j hj => by
        have hm := Finset.mem_filter.mp hj
        have hlt := Finset.mem_range.mp hm.1
        exact Finset.mem_range.mpr (by dsimp only; omega))
      (fun j₁ hj₁ j₂ hj₂ heq => by
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        dsimp only at heq; omega)
    have hbij' := Finset.card_le_card_of_injOn (freePos par)
      (s := Finset.range f) (t := allFree)
      (fun k hk => by
        have hkf := Finset.mem_range.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by unfold freePos; omega),
          freePos_parity par k⟩)
      (fun _ _ _ _ heq => freePos_injective par heq)
    simp only [Finset.card_range] at hbij hbij'
    omega
  have hK_sub : K ⊆ allFree := fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hK_lt j hj), hK_free j hj⟩
  let rem := allFree \ K
  have hrem_card : rem.card = f - K.card := by
    rw [Finset.card_sdiff_of_subset hK_sub, hallFree_card]
  let P := (Finset.range N).filter fun p =>
    sigOf p = s ∧ (W p).length = t ∧ ∀ j ∈ K, (W p).getD j 0 = val j
  have hcard : P.card ≤ (Finset.univ : Finset (Fin (if t = s.1 + 2 then 10 else 1) × (↥rem → Fin 10))).card := by
    apply Finset.card_le_card_of_injOn
      (fun p =>
        (⟨if t = s.1 + 2 then (W p).getD (s.1 + 1) 0 else 0, by
            split
            · exact word_bound _ _
            · decide⟩,
         fun j : ↥rem => ⟨(W p).getD j.val 0, word_bound _ _⟩))
    · intro p _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hlast_eq : t = s.1 + 2 → (W p₁).getD (s.1 + 1) 0 = (W p₂).getD (s.1 + 1) 0 := by
        intro ht2
        have e := congrArg Fin.val (Prod.mk.inj heq).1
        dsimp only at e; rwa [if_pos ht2, if_pos ht2] at e
      apply same_word_index
      apply List.ext_getElem (h1.2.1.trans h2.2.1.symm)
      intro j hj1 hj2
      rw [← List.getD_eq_getElem _ 0 hj1, ← List.getD_eq_getElem _ 0 hj2]
      have hjt : j < t := h1.2.1 ▸ hj1
      by_cases hforced : (par + j) % 2 = 0
      · by_cases htail : j < s.1
        · have hpar1 : cut p₁ % 2 = par := congrArg (fun z : ShortSig => z.2.1.val) h1.1
          have hpar2 : cut p₂ % 2 = par := congrArg (fun z : ShortSig => z.2.1.val) h2.1
          have hs1 : keepLen p₁ = s.1 := congrArg Prod.fst h1.1
          have hs2 : keepLen p₂ = s.1 := congrArg Prod.fst h2.1
          have hjlt1 : j < keepLen p₁ := by omega
          have hjlt2 : j < keepLen p₂ := by omega
          have e1 := sigOf_forced_getD hjlt1 (by omega : (cut p₁ + j) % 2 = 0)
          have e2 := sigOf_forced_getD hjlt2 (by omega : (cut p₂ + j) % 2 = 0)
          rw [h1.1] at e1; rw [h2.1] at e2
          exact e1.symm.trans e2
        · have ht2 : t = s.1 + 2 := by
            rcases ht with rfl | rfl
            · have : j = s.1 := by omega
              subst this; change (s.2.1.val + s.1) % 2 = 0 at hforced; omega
            · rfl
          have hj_last : j = s.1 + 1 := by
            by_cases hje : j = s.1
            · subst hje; change (s.2.1.val + s.1) % 2 = 0 at hforced; omega
            · omega
          rw [hj_last]; exact hlast_eq ht2
      · by_cases hK : j ∈ K
        · exact (h1.2.2 j hK).trans (h2.2.2 j hK).symm
        · have hjrem : j ∈ rem :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjt, by omega⟩, hK⟩
          exact congrArg Fin.val (congrFun (Prod.mk.inj heq).2 ⟨j, hjrem⟩)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
    Fintype.card_fin, hrem_card, hf_eq] at hcard
  exact hcard

/-- Combining the two possible lengths `s.1 + 1` and `s.1 + 2` with `sig_card_ge`. -/
theorem row_count_le {N : ℕ} {s : ShortSig} {k : ℕ}
    (hs_mem : ∃ p < N, 3 ≤ (W p).length ∧ sigOf p = s)
    (K : Finset ℕ) (hK_card : k ≤ K.card)
    (hK_lt : ∀ j ∈ K, j < s.1 + 2)
    (hK_free : ∀ j ∈ K, (s.2.1.val + j) % 2 = 1)
    (val : ℕ → ℕ) :
    9 * ((Finset.range N).filter fun p =>
      sigOf p = s ∧ ∀ j ∈ K, (W p).getD j 0 = val j).card * 10 ^ k ≤
      1100 * (chargedOf N s).card := by
  obtain ⟨p₀, hp₀N, hp₀len, hp₀sig⟩ := hs_mem
  have hodd : (s.2.1.val + s.1) % 2 = 1 := by
    rw [← hp₀sig]; exact sigOf_free_odd_of_ge2 (by omega)
  let P := (Finset.range N).filter fun p =>
    sigOf p = s ∧ ∀ j ∈ K, (W p).getD j 0 = val j
  let P1 := (Finset.range N).filter fun p =>
    sigOf p = s ∧ (W p).length = s.1 + 1 ∧ ∀ j ∈ K, (W p).getD j 0 = val j
  let P2 := (Finset.range N).filter fun p =>
    sigOf p = s ∧ (W p).length = s.1 + 2 ∧ ∀ j ∈ K, (W p).getD j 0 = val j
  have hsub : P ⊆ P1 ∪ P2 := by
    intro p hp
    have hm := Finset.mem_filter.mp hp
    have hkl : keepLen p = s.1 := congrArg Prod.fst hm.2.1
    have hs1_pos : 1 ≤ s.1 := by
      have h0 : keepLen p₀ = s.1 := congrArg Prod.fst hp₀sig
      unfold keepLen cutBack at h0; omega
    have hcb : (W p).length = s.1 + 1 ∨ (W p).length = s.1 + 2 := by
      unfold keepLen cutBack at hkl; omega
    rcases hcb with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm.1, hm.2.1, h1, hm.2.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm.1, hm.2.1, h2, hm.2.2⟩)
  have hb2 : P2.card ≤ 10 * 10 ^ ((s.1 + s.2.1.val) / 2 + 1 - K.card) := by
    simpa only [↓reduceIte] using row_count_le_single (.inr rfl) hodd K hK_lt hK_free val
  have hb1 : P1.card ≤ 10 ^ ((s.1 + s.2.1.val) / 2 + 1 - K.card) := by
    by_cases hfits : ∀ j ∈ K, j < s.1 + 1
    · simpa only [show s.1 + 1 ≠ s.1 + 2 by omega, ↓reduceIte, one_mul] using
        row_count_le_single (.inl rfl) hodd K hfits hK_free val
    · push Not at hfits
      obtain ⟨j, hjK, hjge⟩ := hfits
      have hemp : P1 = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro p hp
        have hm := Finset.mem_filter.mp hp
        have h1 : j < s.1 + 2 := hK_lt j hjK
        have hj_eq : j = s.1 + 1 := by omega
        have hpar_eq : (s.2.1.val + j) % 2 = 1 := hK_free j hjK
        omega
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  have hP_le : P.card ≤ 11 * 10 ^ ((s.1 + s.2.1.val) / 2 + 1 - K.card) := by
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le P1 P2)
    omega
  have hk_le : k ≤ (s.1 + s.2.1.val) / 2 + 1 := by
    have hbij := Finset.card_le_card_of_injOn (fun j => j / 2)
      (s := K) (t := Finset.range ((s.1 + s.2.1.val) / 2 + 1))
      (fun j hj => by
        have h1 := hK_lt j hj
        have h2 := hK_free j hj
        exact Finset.mem_range.mpr (by dsimp only; omega))
      (fun j₁ hj₁ j₂ hj₂ heq => by
        have h1 := hK_free j₁ hj₁
        have h2 := hK_free j₂ hj₂
        dsimp only at heq; omega)
    simp only [Finset.card_range] at hbij
    omega
  have h99 : 9 * P.card * 10 ^ k ≤ 99 * 10 ^ ((s.1 + s.2.1.val) / 2 + 1) := by
    calc
      9 * P.card * 10 ^ k
        ≤ 9 * (11 * 10 ^ ((s.1 + s.2.1.val) / 2 + 1 - K.card)) * 10 ^ k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 hP_le)
      _ ≤ 99 * (10 ^ ((s.1 + s.2.1.val) / 2 + 1 - k) * 10 ^ k) := by
          rw [show 9 * (11 * 10 ^ ((s.1 + s.2.1.val) / 2 + 1 - K.card)) * 10 ^ k =
            99 * (10 ^ ((s.1 + s.2.1.val) / 2 + 1 - K.card) * 10 ^ k) by ring]
          exact Nat.mul_le_mul_left 99 (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right (by decide) (by omega)))
      _ = 99 * 10 ^ ((s.1 + s.2.1.val) / 2 + 1) := by
          rw [← pow_add, Nat.sub_add_cancel hk_le]
  by_cases hge : 4 ≤ (W p₀).length ∨ ((W p₀).length = 3 ∧ cut p₀ % 2 = 1)
  · have hch : 9 * 10 ^ ((s.1 + s.2.1.val) / 2 - 1) ≤ (chargedOf N s).card := by
      rw [← hp₀sig]; exact sig_card_ge hp₀N hge
    have hf'_pos : 1 ≤ (s.1 + s.2.1.val) / 2 := by
      rw [← hp₀sig]
      change 1 ≤ ((W p₀).length - (1 + (cut p₀ + (W p₀).length) % 2) + cut p₀ % 2) / 2
      rcases hge with h4 | ⟨h3, hpar1⟩ <;> omega
    calc
      9 * P.card * 10 ^ k
        ≤ 99 * 10 ^ ((s.1 + s.2.1.val) / 2 + 1) := h99
      _ = 1100 * (9 * 10 ^ ((s.1 + s.2.1.val) / 2 - 1)) := by
          have : (s.1 + s.2.1.val) / 2 + 1 = ((s.1 + s.2.1.val) / 2 - 1) + 2 := by omega
          rw [this, pow_add]; ring
      _ ≤ 1100 * (chargedOf N s).card := Nat.mul_le_mul_left 1100 hch
  · have hlen3 : (W p₀).length = 3 := by omega
    have hpar0 : cut p₀ % 2 = 0 := by omega
    have hs1 : s.1 = 1 := by
      rw [← hp₀sig]; change (W p₀).length - (1 + (cut p₀ + (W p₀).length) % 2) = 1; omega
    have hs2 : s.2.1.val = 0 := by
      rw [← hp₀sig]; change cut p₀ % 2 = 0; exact hpar0
    have hch1 : 1 ≤ (chargedOf N s).card := by
      let x := (W p₀).getD 0 0
      have hxpos : 0 < x := by
        have := lead (step p₀).1.1
        change (W p₀).getD 0 0 ≠ 0 at this; omega
      have hxlt : x < 10 := word_bound (a (p₀ + 1)) 0
      have hwx : word x = [x] := by
        unfold word
        rw [Nat.digits_of_lt 10 x hxpos.ne' hxlt]
        rfl
      have hlx : (word x).length = 1 := by rw [hwx]; rfl
      have hfits : Fits (stream p₀) x := by
        apply compatible (by omega : (word x).length < (W p₀).length)
        · intro j hj _
          have hj0 : j = 0 := by omega
          subst hj0
          rw [hwx]; rfl
        · intro he; omega
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp
        (earlier hxpos hfits (shorter (by omega : (word x).length < (W p₀).length)))
      have hi_lt : i < p₀ := by rw [terms_length] at hi; exact hi
      have hwi : W i = word x := by
        have eq := terms_getD_eq_a (n := i + 1) (N := p₀) (by omega) (by omega)
        rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
        simp only [W, eq]
      have hmem : i ∈ chargedOf N s := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hi_lt.trans hp₀N), ?_, ?_⟩
        · rw [hwi, hlx, hs1]
        · intro j hj _
          have hj0 : j = 0 := by omega
          subst hj0
          rw [← hp₀sig, sigOf_forced_getD (by unfold keepLen cutBack; omega) (by omega)]
          rw [hwi, hwx]; rfl
      exact Finset.card_pos.mpr ⟨i, hmem⟩
    have hdiv0 : (s.1 + s.2.1.val) / 2 = 0 := by omega
    rw [hdiv0] at h99
    change 9 * P.card * 10 ^ k ≤ 1100 * (chargedOf N s).card
    omega

/-! ## Opposite-parity free-lane pattern bound -/

/-- Count of pairs `(i, a)` with `i < N`, `a + 2*(h-1) < (W i).length`, `(cut i + a) % 2 = 1`,
and `(W i)[a + 2*q] = v q` for all `q < h`. -/
def freePatternCount (N : ℕ) {h : ℕ} (v : Fin h → Fin 10) : ℕ :=
  ((Finset.range N).sigma fun i =>
    (Finset.range (W i).length).filter fun a =>
      a + 2 * (h - 1) < (W i).length ∧
      (cut i + a) % 2 = 1 ∧
      ∀ q : Fin h, (W i).getD (a + 2 * q.val) 0 = (v q).val).card

/-- Bound on strided free-lane matches of any length-`h` pattern across the first `N` terms:
`freePatternCount N v * 10^h ≤ 1100 * cut N`. -/
theorem free_pattern_bound {N h : ℕ} (hpos : 0 < h) (v : Fin h → Fin 10) :
    freePatternCount N v * 10 ^ h ≤ 1100 * cut N := by
  let allPairs := (Finset.range N).sigma fun i =>
    (Finset.range (W i).length).filter fun a =>
      a + 2 * (h - 1) < (W i).length ∧
      (cut i + a) % 2 = 1 ∧
      ∀ q : Fin h, (W i).getD (a + 2 * q.val) 0 = (v q).val
  let small := allPairs.filter fun x => (W x.1).length < 4
  let large := allPairs.filter fun x => 4 ≤ (W x.1).length
  have hsplit : allPairs.card = small.card + large.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := allPairs) (p := fun x => (W x.1).length < 4)
    simp only [not_lt] at this
    exact this.symm
  -- Small terms have length ≤ 3, forcing h ≤ 2.
  have hsmall_bd : small.card * 10 ^ h ≤ 300 * cut N := by
    by_cases hle2 : h ≤ 2
    · have hcard : small.card ≤ 3 * N := by
        calc
          small.card
            ≤ ((Finset.range N) ×ˢ (Finset.range 3)).card := by
              apply Finset.card_le_card_of_injOn (fun x => (x.1, x.2))
              · intro x hx
                have hxa := Finset.mem_filter.mp hx
                have hxm := Finset.mem_sigma.mp hxa.1
                have ha_lt := Finset.mem_range.mp (Finset.mem_filter.mp hxm.2).1
                have hlt4 := hxa.2
                exact Finset.mem_product.mpr ⟨hxm.1, Finset.mem_range.mpr (by dsimp only; omega)⟩
              · intro x _ y _ heq
                have := Prod.mk.inj heq
                exact Sigma.ext this.1 (heq_of_eq this.2)
          _ = 3 * N := by simp [Finset.card_product, mul_comm]
      have hpow : 10 ^ h ≤ 100 := by
        have := Nat.pow_le_pow_right (by decide : 0 < 10) hle2
        norm_num at this; exact this
      have hN := longer_tape N
      calc
        small.card * 10 ^ h ≤ (3 * N) * 100 := Nat.mul_le_mul hcard hpow
        _ = 300 * N := by ring
        _ ≤ 300 * cut N := Nat.mul_le_mul_left 300 hN
    · have hemp : small = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        have hxa := Finset.mem_filter.mp hx
        have hrm := (Finset.mem_filter.mp (Finset.mem_sigma.mp hxa.1).2).2.1
        have := hxa.2
        omega
      rw [hemp, Finset.card_empty, zero_mul]
      exact Nat.zero_le _
  -- Large terms (length ≥ 4) charge to their shortened signatures.
  have hlarge_bd : 9 * large.card * 10 ^ h ≤ 6600 * cut N := by
    let sigs := ((Finset.range N).filter fun p => 4 ≤ (W p).length).image sigOf
    let idx := sigs.sigma fun s =>
      (Finset.range (s.1 + 2)).filter fun a =>
        a + 2 * (h - 1) < s.1 + 2 ∧ (s.2.1.val + a) % 2 = 1
    let fiber (sa : Σ _s : ShortSig, ℕ) :=
      large.filter fun x => sigOf x.1 = sa.1 ∧ x.2 = sa.2
    have hcov : large.card ≤ ∑ sa ∈ idx, (fiber sa).card := by
      have hsub : large ⊆ idx.biUnion fiber := by
        intro x hx
        have hxa := Finset.mem_filter.mp hx
        have hxm := Finset.mem_sigma.mp hxa.1
        have hxf := (Finset.mem_filter.mp hxm.2).2
        have hkl : keepLen x.1 = (sigOf x.1).1 := rfl
        have hle2 : (W x.1).length ≤ keepLen x.1 + 2 := by unfold keepLen cutBack; omega
        have hsa : (⟨sigOf x.1, x.2⟩ : Σ _s : ShortSig, ℕ) ∈ idx :=
          Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨x.1,
            Finset.mem_filter.mpr ⟨hxm.1, hxa.2⟩, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [sigOf]; omega),
              by dsimp only [sigOf]; omega,
              by dsimp only [sigOf]; have := hxf.2.1; omega⟩⟩
        exact Finset.mem_biUnion.mpr ⟨⟨sigOf x.1, x.2⟩, hsa,
          Finset.mem_filter.mpr ⟨hx, rfl, rfl⟩⟩
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hfib (sa : Σ _s : ShortSig, ℕ) (hsa : sa ∈ idx) :
        9 * (fiber sa).card * 10 ^ h ≤ 1100 * (chargedOf N sa.1).card := by
      have hs_mem_img := (Finset.mem_sigma.mp hsa).1
      obtain ⟨p₀, hp₀f, hp₀eq⟩ := Finset.mem_image.mp hs_mem_img
      have hp₀ := Finset.mem_filter.mp hp₀f
      have hs_mem : ∃ p < N, 3 ≤ (W p).length ∧ sigOf p = sa.1 :=
        ⟨p₀, Finset.mem_range.mp hp₀.1, by omega, hp₀eq⟩
      have ha_prop := (Finset.mem_filter.mp (Finset.mem_sigma.mp hsa).2).2
      let K : Finset ℕ := (Finset.univ : Finset (Fin h)).image fun q => sa.2 + 2 * q.val
      have hK_card : K.card = h := by
        rw [Finset.card_image_of_injective _ (fun q₁ q₂ e => Fin.ext (by omega))]
        simp
      have hK_lt : ∀ j ∈ K, j < sa.1.1 + 2 := by
        intro j hj
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hj
        have := q.isLt; omega
      have hK_free : ∀ j ∈ K, (sa.1.2.1.val + j) % 2 = 1 := by
        intro j hj
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hj
        omega
      let val (j : ℕ) := if hj : (j - sa.2) / 2 < h then (v ⟨(j - sa.2) / 2, hj⟩).val else 0
      have hle_row : (fiber sa).card ≤
          ((Finset.range N).filter fun p =>
            sigOf p = sa.1 ∧ ∀ j ∈ K, (W p).getD j 0 = val j).card := by
        apply Finset.card_le_card_of_injOn (fun x => x.1)
        · intro x hx
          have hxf := Finset.mem_filter.mp hx
          have hxa := Finset.mem_filter.mp hxf.1
          have hxm := Finset.mem_sigma.mp hxa.1
          have hxv := (Finset.mem_filter.mp hxm.2).2.2.2
          refine Finset.mem_filter.mpr ⟨hxm.1, hxf.2.1, ?_⟩
          intro j hj
          obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hj
          have hd : (sa.2 + 2 * q.val - sa.2) / 2 = q.val := by omega
          have heq := hxv q
          rw [hxf.2.2] at heq
          simpa only [val, hd, dif_pos q.isLt] using heq
        · intro x hx y hy heq
          have h1 := (Finset.mem_filter.mp hx).2.2
          have h2 := (Finset.mem_filter.mp hy).2.2
          exact Sigma.ext heq (heq_of_eq (h1.trans h2.symm))
      calc
        9 * (fiber sa).card * 10 ^ h
          ≤ 9 * ((Finset.range N).filter fun p =>
              sigOf p = sa.1 ∧ ∀ j ∈ K, (W p).getD j 0 = val j).card * 10 ^ h :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 hle_row)
        _ ≤ 1100 * (chargedOf N sa.1).card :=
            row_count_le hs_mem K hK_card.ge hK_lt hK_free val
    have hsum_step : 9 * large.card * 10 ^ h ≤
        1100 * ∑ s ∈ sigs, (s.1 + 2) * (chargedOf N s).card := by
      calc
        9 * large.card * 10 ^ h
          ≤ 9 * (∑ sa ∈ idx, (fiber sa).card) * 10 ^ h :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 hcov)
        _ = ∑ sa ∈ idx, 9 * (fiber sa).card * 10 ^ h := by
            rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ ∑ sa ∈ idx, 1100 * (chargedOf N sa.1).card := Finset.sum_le_sum hfib
        _ = 1100 * ∑ s ∈ sigs,
              ((Finset.range (s.1 + 2)).filter fun a =>
                a + 2 * (h - 1) < s.1 + 2 ∧ (s.2.1.val + a) % 2 = 1).card *
              (chargedOf N s).card := by
            rw [Finset.sum_sigma, Finset.mul_sum]
            congr 1; ext s
            simp only [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ 1100 * ∑ s ∈ sigs, (s.1 + 2) * (chargedOf N s).card := by
            apply Nat.mul_le_mul_left 1100
            apply Finset.sum_le_sum
            intro s _
            exact Nat.mul_le_mul_right _
              ((Finset.card_filter_le _ _).trans (by simp))
    -- Each (i, par) determines at most one signature s ∈ sigs with i ∈ chargedOf N s.
    have hcharge_sum : ∑ s ∈ sigs, (s.1 + 2) * (chargedOf N s).card ≤ 6 * cut N := by
      have hswap : ∑ s ∈ sigs, (s.1 + 2) * (chargedOf N s).card =
          ∑ s ∈ sigs, ∑ i ∈ chargedOf N s, ((W i).length + 2) := by
        apply Finset.sum_congr rfl
        intro s _
        have : ∑ i ∈ chargedOf N s, ((W i).length + 2) =
            ∑ _i ∈ chargedOf N s, (s.1 + 2) :=
          Finset.sum_congr rfl fun i hi => by
            rw [(Finset.mem_filter.mp hi).2.1]
        rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hswap]
      have hle_par : ∑ s ∈ sigs, ∑ i ∈ chargedOf N s, ((W i).length + 2) ≤
          ∑ p ∈ (Finset.univ : Finset (Fin 2)), ∑ i ∈ Finset.range N, ((W i).length + 2) := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := sigs) (p := fun s => s.2.1 = 0)]
        rw [Fin.sum_univ_two]
        have hpart (par : Fin 2) :
            ∑ s ∈ sigs.filter (fun s => s.2.1 = par), ∑ i ∈ chargedOf N s, ((W i).length + 2) ≤
            ∑ i ∈ Finset.range N, ((W i).length + 2) := by
          let U := (sigs.filter (fun s => s.2.1 = par)).biUnion (chargedOf N)
          have hpw : ((sigs.filter (fun s => s.2.1 = par)) : Set ShortSig).PairwiseDisjoint
              (chargedOf N) := by
            intro s₁ hs₁ s₂ hs₂ hne
            change Disjoint (chargedOf N s₁) (chargedOf N s₂)
            rw [Finset.disjoint_left]
            intro i hi₁ hi₂
            have hm1 := Finset.mem_filter.mp hs₁
            have hm2 := Finset.mem_filter.mp hs₂
            obtain ⟨p₁, hp₁f, hp₁e⟩ := Finset.mem_image.mp hm1.1
            obtain ⟨p₂, hp₂f, hp₂e⟩ := Finset.mem_image.mp hm2.1
            have hw1 := sigOf_wellformed (show 2 ≤ (W p₁).length by
              have := (Finset.mem_filter.mp hp₁f).2; omega)
            have hw2 := sigOf_wellformed (show 2 ≤ (W p₂).length by
              have := (Finset.mem_filter.mp hp₂f).2; omega)
            rw [hp₁e] at hw1; rw [hp₂e] at hw2
            have e1 := eq_sigAtPar_of_mem_charged hw1 hi₁
            have e2 := eq_sigAtPar_of_mem_charged hw2 hi₂
            rw [hm1.2] at e1; rw [hm2.2] at e2
            exact hne (e1.trans e2.symm)
          rw [← Finset.sum_biUnion hpw]
          apply Finset.sum_le_sum_of_subset
          intro i hi
          obtain ⟨s, _, his⟩ := Finset.mem_biUnion.mp hi
          exact (Finset.mem_filter.mp his).1
        have h1 := hpart 0
        have h2 := hpart 1
        have heq_not : sigs.filter (fun s => ¬s.2.1 = 0) = sigs.filter (fun s => s.2.1 = 1) := by
          ext s; simp only [Finset.mem_filter]; constructor
          · intro ⟨hs, hn⟩; exact ⟨hs, Fin.ext (by have := s.2.1.isLt; omega)⟩
          · intro ⟨hs, h1⟩; exact ⟨hs, by rw [h1]; decide⟩
        rw [heq_not]
        exact Nat.add_le_add h1 h2
      have hrhs : ∑ _p ∈ (Finset.univ : Finset (Fin 2)),
          ∑ i ∈ Finset.range N, ((W i).length + 2) = 2 * (cut N + 2 * N) := by
        rw [Fin.sum_univ_two, Finset.sum_add_distrib, ← cut_eq_sum_lengths]
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring
      have hN : N ≤ cut N := longer_tape N
      have h1 : ∑ s ∈ sigs, (s.1 + 2) * (chargedOf N s).card ≤
          ∑ _p ∈ (Finset.univ : Finset (Fin 2)), ∑ i ∈ Finset.range N, ((W i).length + 2) :=
        hswap ▸ hle_par
      omega
    exact hsum_step.trans (by omega)
  change allPairs.card * 10 ^ h ≤ 1100 * cut N
  rw [hsplit, add_mul]
  have h1 : 9 * (large.card * 10 ^ h) ≤ 6600 * cut N := by linarith
  have h2 : large.card * 10 ^ h ≤ 800 * cut N := by omega
  omega

/-! ## One-step recurrences for `internalCount`, `B`, and `Z` -/

/-- The even-offset length-`h` subword of `u : Fin r → Fin 10` (for `r ≥ 4`, `h = r / 2 - 1`). -/
def evenSub {r : ℕ} (_hr : 4 ≤ r) (u : Fin r → Fin 10) : Fin (r / 2 - 1) → Fin 10 :=
  fun q => u ⟨2 * q.val, by have := q.isLt; omega⟩

/-- The odd-offset length-`h` subword of `u : Fin r → Fin 10` (for `r ≥ 4`, `h = r / 2 - 1`). -/
def oddSub {r : ℕ} (_hr : 4 ≤ r) (u : Fin r → Fin 10) : Fin (r / 2 - 1) → Fin 10 :=
  fun q => u ⟨2 * q.val + 1, by have := q.isLt; omega⟩

/-- Core one-step recurrence for any length-`r` decimal word `u` (`r ≥ 4`). -/
theorem internal_step_word {N r : ℕ} (hr : 4 ≤ r) (u : Fin r → Fin 10) :
    internalCount N u * 10 ^ (r / 2 + (r / 2 - 1)) ≤
      270000 * ((streamCount N (evenSub hr u) + streamCount N (oddSub hr u)) *
        10 ^ (r / 2 - 1) + cut N) := by
  let h := r / 2 - 1
  have hpos : 0 < h := by dsimp [h]; omega
  let ue := evenSub hr u
  let uo := oddSub hr u
  let occ := (Finset.range N).sigma fun p =>
    (Finset.range (W p).length).filter fun j =>
      j + r ≤ (W p).length ∧ ∀ t : Fin r, (W p).getD (j + t.val) 0 = (u t).val
  have hocc_card : occ.card = internalCount N u := by
    unfold internalCount
    rw [if_neg (by omega : r ≠ 0), Finset.card_sigma]
  let sigs := ((Finset.range N).filter fun p => 4 ≤ (W p).length).image sigOf
  -- Valid `(s, j)` pairs: `j + r ≤ s.1 + 2` and the first `h` forced positions match `ue` or `uo`.
  let validSJ := sigs.sigma fun s =>
    (Finset.range (s.1 + 2)).filter fun j =>
      j + r ≤ s.1 + 2 ∧
      let b := (s.2.1.val + j) % 2
      let a := j + b
      ∀ q : Fin h, s.2.2.getD (a + 2 * q.val) 0 = (if b = 0 then ue q else uo q).val
  let fiber (sj : Σ _s : ShortSig, ℕ) :=
    occ.filter fun x => sigOf x.1 = sj.1 ∧ x.2 = sj.2
  have hcov : occ.card ≤ ∑ sj ∈ validSJ, (fiber sj).card := by
    have hsub : occ ⊆ validSJ.biUnion fiber := by
      intro x hx
      have hxm := Finset.mem_sigma.mp hx
      have hxf := (Finset.mem_filter.mp hxm.2).2
      have hlen4 : 4 ≤ (W x.1).length := by omega
      have hkl : keepLen x.1 = (sigOf x.1).1 := rfl
      have hle2 : (W x.1).length ≤ keepLen x.1 + 2 := by unfold keepLen cutBack; omega
      have hcb_odd : (cut x.1 + keepLen x.1) % 2 = 1 := by unfold keepLen cutBack; omega
      have hmatch : ∀ q : Fin h,
          (sigOf x.1).2.2.getD (x.2 + (cut x.1 % 2 + x.2) % 2 + 2 * q.val) 0 =
          (if (cut x.1 % 2 + x.2) % 2 = 0 then ue q else uo q).val := by
        intro q
        let b := (cut x.1 % 2 + x.2) % 2
        let pos := x.2 + b + 2 * q.val
        have hpos_even : (cut x.1 + pos) % 2 = 0 := by dsimp [pos, b]; omega
        have hpos_lt_r : b + 2 * q.val < r := by
          have := q.isLt; dsimp [b, h] at *; omega
        have hpos_lt_keep : pos < keepLen x.1 := by
          have h1 : pos < x.2 + r := by dsimp [pos]; omega
          by_cases hlt : pos < keepLen x.1
          · exact hlt
          · have hqmax : q.val = h - 1 := by
              have := q.isLt; dsimp [pos, b, h] at *; omega
            have : pos = keepLen x.1 := by
              dsimp [pos, b, h] at *; omega
            omega
        rw [sigOf_forced_getD hpos_lt_keep hpos_even]
        have hu_eq := hxf.2 ⟨b + 2 * q.val, hpos_lt_r⟩
        rw [show x.2 + (b + 2 * q.val) = pos by dsimp [pos]; omega] at hu_eq
        rw [hu_eq]
        by_cases hb : b = 0
        · simp only [hb, ue, evenSub, zero_add]
          rw [if_pos (by exact hb)]
        · have hb1 : b = 1 := by dsimp [b]; omega
          simp only [uo, oddSub, hb1, show 1 + 2 * q.val = 2 * q.val + 1 by omega]
          rw [if_neg (by exact hb)]
      have hsj : (⟨sigOf x.1, x.2⟩ : Σ _s : ShortSig, ℕ) ∈ validSJ :=
        Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨x.1,
          Finset.mem_filter.mpr ⟨hxm.1, hlen4⟩, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [sigOf]; omega),
            by dsimp only [sigOf]; omega, hmatch⟩⟩
      exact Finset.mem_biUnion.mpr ⟨⟨sigOf x.1, x.2⟩, hsj,
        Finset.mem_filter.mpr ⟨hx, rfl, rfl⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  -- Bound each fiber `(s, j)` by `row_count_le` using `r / 2` free positions in `[j, j + r)`.
  have hfib (sj : Σ _s : ShortSig, ℕ) (hsj : sj ∈ validSJ) :
      9 * (fiber sj).card * 10 ^ (r / 2) ≤ 1100 * (chargedOf N sj.1).card := by
    obtain ⟨p₀, hp₀f, hp₀eq⟩ := Finset.mem_image.mp (Finset.mem_sigma.mp hsj).1
    have hp₀ := Finset.mem_filter.mp hp₀f
    have hs_mem : ∃ p < N, 3 ≤ (W p).length ∧ sigOf p = sj.1 :=
      ⟨p₀, Finset.mem_range.mp hp₀.1, by omega, hp₀eq⟩
    have hj_room : sj.2 + r ≤ sj.1.1 + 2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hsj).2).2.1
    let c := (sj.1.2.1.val + sj.2 + 1) % 2
    let K : Finset ℕ := (Finset.univ : Finset (Fin (r / 2))).image fun q => sj.2 + c + 2 * q.val
    have hK_card : K.card = r / 2 := by
      rw [Finset.card_image_of_injective _ (fun q₁ q₂ e => Fin.ext (by omega))]
      simp
    have hK_lt : ∀ m ∈ K, m < sj.1.1 + 2 := by
      intro m hm
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hm
      have := q.isLt; dsimp [c] at *; omega
    have hK_free : ∀ m ∈ K, (sj.1.2.1.val + m) % 2 = 1 := by
      intro m hm
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hm
      dsimp [c]; omega
    let val (m : ℕ) := if hm : m - sj.2 < r then (u ⟨m - sj.2, hm⟩).val else 0
    have hle_row : (fiber sj).card ≤
        ((Finset.range N).filter fun p =>
          sigOf p = sj.1 ∧ ∀ m ∈ K, (W p).getD m 0 = val m).card := by
      apply Finset.card_le_card_of_injOn (fun x => x.1)
      · intro x hx
        have hxf := Finset.mem_filter.mp hx
        have hxm := Finset.mem_sigma.mp hxf.1
        have hxv := (Finset.mem_filter.mp hxm.2).2.2
        refine Finset.mem_filter.mpr ⟨hxm.1, hxf.2.1, ?_⟩
        intro m hm
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hm
        have hlt_r : c + 2 * q.val < r := by have := q.isLt; dsimp [c]; omega
        have heq := hxv ⟨c + 2 * q.val, hlt_r⟩
        rw [hxf.2.2] at heq
        rw [show sj.2 + c + 2 * q.val = sj.2 + (c + 2 * q.val) by omega]
        simpa only [val, Nat.add_sub_cancel_left, dif_pos hlt_r] using heq
      · intro x hx y hy heq
        have h1 := (Finset.mem_filter.mp hx).2.2
        have h2 := (Finset.mem_filter.mp hy).2.2
        exact Sigma.ext heq (heq_of_eq (h1.trans h2.symm))
    calc
      9 * (fiber sj).card * 10 ^ (r / 2)
        ≤ 9 * ((Finset.range N).filter fun p =>
            sigOf p = sj.1 ∧ ∀ m ∈ K, (W p).getD m 0 = val m).card * 10 ^ (r / 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 hle_row)
      _ ≤ 1100 * (chargedOf N sj.1).card :=
          row_count_le hs_mem K hK_card.ge hK_lt hK_free val
  -- Swap sums into charged terms `i ∈ chargedOf N sj.1`, split by actual parity of `i`.
  let triples := validSJ.sigma fun sj => chargedOf N sj.1
  let samePar := triples.filter fun z => cut z.2 % 2 = z.1.1.2.1.val
  let oppPar := triples.filter fun z => cut z.2 % 2 ≠ z.1.1.2.1.val
  have htriple_sum : ∑ sj ∈ validSJ, (chargedOf N sj.1).card = triples.card := by
    rw [Finset.card_sigma]
  have htriple_split : triples.card = samePar.card + oppPar.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := triples) (p := fun z => cut z.2 % 2 = z.1.1.2.1.val)
    exact this.symm
  -- Helper: well-formedness of `sj.1` for `sj ∈ validSJ`.
  have hwf_of_mem {sj : Σ _s : ShortSig, ℕ} (hsj : sj ∈ validSJ) :
      sj.1.2.2.length = sj.1.1 ∧
      ∀ m < sj.1.1, (sj.1.2.1.val + m) % 2 ≠ 0 → sj.1.2.2.getD m 0 = 0 := by
    obtain ⟨p₀, hp₀f, hp₀e⟩ := Finset.mem_image.mp (Finset.mem_sigma.mp hsj).1
    have hp₀ := Finset.mem_filter.mp hp₀f
    have hw := sigOf_wellformed (show 2 ≤ (W p₀).length by omega)
    rwa [hp₀e] at hw
  -- Helper: `a + 2 * (h - 1) < sj.1.1` for `sj ∈ validSJ`.
  have ha_bound {sj : Σ _s : ShortSig, ℕ} (hsj : sj ∈ validSJ) :
      sj.2 + (sj.1.2.1.val + sj.2) % 2 + 2 * (h - 1) < sj.1.1 := by
    have hj_room := (Finset.mem_filter.mp (Finset.mem_sigma.mp hsj).2).2.1
    obtain ⟨p₀, hp₀f, hp₀e⟩ := Finset.mem_image.mp (Finset.mem_sigma.mp hsj).1
    have hlen4 := (Finset.mem_filter.mp hp₀f).2
    have hodd : (sj.1.2.1.val + sj.1.1) % 2 = 1 := by
      rw [← hp₀e]; exact sigOf_free_odd_of_ge2 (by omega)
    let b := (sj.1.2.1.val + sj.2) % 2
    let last := sj.2 + b + 2 * (h - 1)
    have hle1 : last < sj.1.1 + 2 := by dsimp [last, b, h]; omega
    have hlast_even : (sj.1.2.1.val + last) % 2 = 0 := by dsimp [last, b]; omega
    by_cases hlt : last < sj.1.1
    · exact hlt
    · have : last = sj.1.1 := by omega
      omega
  -- Same-parity bound: injects into `streamCount N ue + streamCount N uo`.
  have hsame_bd : samePar.card ≤ streamCount N ue + streamCount N uo := by
    let occE := (Finset.range (cut N)).filter fun y =>
      y + h ≤ cut N ∧ ∀ q : Fin h, D (y + q.val) = (ue q).val
    let occO := (Finset.range (cut N)).filter fun y =>
      y + h ≤ cut N ∧ ∀ q : Fin h, D (y + q.val) = (uo q).val
    have hE_eq : occE.card = streamCount N ue := by
      unfold streamCount; rw [if_neg hpos.ne']
    have hO_eq : occO.card = streamCount N uo := by
      unfold streamCount; rw [if_neg hpos.ne']
    let same0 := samePar.filter fun z => (z.1.1.2.1.val + z.1.2) % 2 = 0
    let same1 := samePar.filter fun z => (z.1.1.2.1.val + z.1.2) % 2 ≠ 0
    have hs_split : samePar.card = same0.card + same1.card :=
      (Finset.card_filter_add_card_filter_not (s := samePar)
        (p := fun z => (z.1.1.2.1.val + z.1.2) % 2 = 0)).symm
    have hpart (isZero : Bool) :
        (samePar.filter fun z => ((z.1.1.2.1.val + z.1.2) % 2 == 0) = isZero).card ≤
        (if isZero then occE else occO).card := by
      apply Finset.card_le_card_of_injOn
        (fun z => (cut z.2 + (z.1.2 + (z.1.1.2.1.val + z.1.2) % 2)) / 2)
      · intro z hz
        have hzf := Finset.mem_filter.mp hz
        have hzs := Finset.mem_filter.mp hzf.1
        have hzt := Finset.mem_sigma.mp hzs.1
        have hsj := hzt.1
        have hich := Finset.mem_filter.mp hzt.2
        have hpar_eq : cut z.2 % 2 = z.1.1.2.1.val := hzs.2
        have hab := ha_bound hsj
        have hi_lt : z.2 < N := Finset.mem_range.mp hich.1
        have hi_len : (W z.2).length = z.1.1.1 := hich.2.1
        let b := (z.1.1.2.1.val + z.1.2) % 2
        let a := z.1.2 + b
        let y := (cut z.2 + a) / 2
        have h2y : 2 * y = cut z.2 + a := by dsimp [y, a, b]; omega
        have hcut_le : cut (z.2 + 1) ≤ cut N := mono.monotone hi_lt
        rw [add, hi_len] at hcut_le
        have h2end : 2 * (y + (h - 1)) < cut N := by omega
        have hy_lt : y < cut N := by omega
        have hy_room : y + h ≤ cut N := by omega
        have hdigits (q : Fin h) : D (y + q.val) = (if b = 0 then ue q else uo q).val := by
          have hq := q.isLt
          have hpos_lt : a + 2 * q.val < (W z.2).length := by dsimp [a, b]; omega
          have hev : (z.1.1.2.1.val + (a + 2 * q.val)) % 2 = 0 := by dsimp [a, b]; omega
          have hm := (Finset.mem_filter.mp (Finset.mem_sigma.mp hsj).2).2.2 q
          rw [← copied (y + q.val),
            show 2 * (y + q.val) = cut z.2 + (a + 2 * q.val) by omega,
            digit z.2 (a + 2 * q.val) hpos_lt,
            hich.2.2 (a + 2 * q.val) (by omega) hev]
          exact hm
        cases isZero
        · have hb1 : b ≠ 0 := by
            have := hzf.2; dsimp [b]; simp only [beq_eq_false_iff_ne] at this; exact this
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt, hy_room, fun q => ?_⟩
          simpa only [hb1, ↓reduceIte] using hdigits q
        · have hb0 : b = 0 := by
            have := hzf.2; dsimp [b]; simp only [beq_iff_eq] at this; exact this
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt, hy_room, fun q => ?_⟩
          simpa only [hb0, ↓reduceIte] using hdigits q
      · intro z₁ hz₁ z₂ hz₂ heq
        have h1f := Finset.mem_filter.mp hz₁
        have h2f := Finset.mem_filter.mp hz₂
        have h1s := Finset.mem_filter.mp h1f.1
        have h2s := Finset.mem_filter.mp h2f.1
        have h1t := Finset.mem_sigma.mp h1s.1
        have h2t := Finset.mem_sigma.mp h2s.1
        have h1c := (Finset.mem_filter.mp h1t.2).2
        have h2c := (Finset.mem_filter.mp h2t.2).2
        have ha1 := ha_bound h1t.1
        have ha2 := ha_bound h2t.1
        let b₁ := (z₁.1.1.2.1.val + z₁.1.2) % 2
        let b₂ := (z₂.1.1.2.1.val + z₂.1.2) % 2
        have hb_eq : b₁ = b₂ := by
          have e1 := h1f.2; have e2 := h2f.2
          dsimp [b₁, b₂]
          cases isZero <;> simp_all
        have h2y1 : cut z₁.2 + (z₁.1.2 + b₁) = 2 * ((cut z₁.2 + (z₁.1.2 + b₁)) / 2) := by
          have := h1s.2; dsimp [b₁]; omega
        have h2y2 : cut z₂.2 + (z₂.1.2 + b₂) = 2 * ((cut z₂.2 + (z₂.1.2 + b₂)) / 2) := by
          have := h2s.2; dsimp [b₂]; omega
        have hsum_eq : cut z₁.2 + (z₁.1.2 + b₁) = cut z₂.2 + (z₂.1.2 + b₂) := by
          dsimp only at heq
          change (cut z₁.2 + (z₁.1.2 + b₁)) / 2 = (cut z₂.2 + (z₂.1.2 + b₂)) / 2 at heq
          omega
        have hi_eq : z₁.2 = z₂.2 := by
          rcases lt_trichotomy z₁.2 z₂.2 with h | h | h
          · have := mono.monotone (show z₁.2 + 1 ≤ z₂.2 by omega)
            rw [add, h1c.1] at this; omega
          · exact h
          · have := mono.monotone (show z₂.2 + 1 ≤ z₁.2 by omega)
            rw [add, h2c.1] at this; omega
        have hj_eq : z₁.1.2 = z₂.1.2 := by rw [hi_eq] at hsum_eq; omega
        have hpar_eq : z₁.1.1.2.1 = z₂.1.1.2.1 := Fin.ext (by rw [← h1s.2, ← h2s.2, hi_eq])
        have hs1 := eq_sigAtPar_of_mem_charged (hwf_of_mem h1t.1) h1t.2
        have hs2 := eq_sigAtPar_of_mem_charged (hwf_of_mem h2t.1) h2t.2
        have hs_eq : z₁.1.1 = z₂.1.1 := by rw [hs1, hs2, hi_eq, hpar_eq]
        exact Sigma.ext (Sigma.ext hs_eq (heq_of_eq hj_eq)) (heq_of_eq hi_eq)
    have h0 := hpart true
    have h1 := hpart false
    have hs0 : samePar.filter (fun z => ((z.1.1.2.1.val + z.1.2) % 2 == 0) = true) = same0 := by
      ext z; simp [same0]
    have hs1 : samePar.filter (fun z => ((z.1.1.2.1.val + z.1.2) % 2 == 0) = false) = same1 := by
      ext z; simp [same1]
    rw [hs0, if_pos rfl, hE_eq] at h0
    rw [hs1, if_neg (by decide), hO_eq] at h1
    omega
  -- Opposite-parity bound: injects into `freePatternCount N ue + freePatternCount N uo`.
  have hopp_bd : oppPar.card ≤ freePatternCount N ue + freePatternCount N uo := by
    let fpE := (Finset.range N).sigma fun i =>
      (Finset.range (W i).length).filter fun a =>
        a + 2 * (h - 1) < (W i).length ∧ (cut i + a) % 2 = 1 ∧
        ∀ q : Fin h, (W i).getD (a + 2 * q.val) 0 = (ue q).val
    let fpO := (Finset.range N).sigma fun i =>
      (Finset.range (W i).length).filter fun a =>
        a + 2 * (h - 1) < (W i).length ∧ (cut i + a) % 2 = 1 ∧
        ∀ q : Fin h, (W i).getD (a + 2 * q.val) 0 = (uo q).val
    let opp0 := oppPar.filter fun z => (z.1.1.2.1.val + z.1.2) % 2 = 0
    let opp1 := oppPar.filter fun z => (z.1.1.2.1.val + z.1.2) % 2 ≠ 0
    have ho_split : oppPar.card = opp0.card + opp1.card :=
      (Finset.card_filter_add_card_filter_not (s := oppPar)
        (p := fun z => (z.1.1.2.1.val + z.1.2) % 2 = 0)).symm
    have hpart (isZero : Bool) :
        (oppPar.filter fun z => ((z.1.1.2.1.val + z.1.2) % 2 == 0) = isZero).card ≤
        (if isZero then fpE else fpO).card := by
      apply Finset.card_le_card_of_injOn
        (fun z => (⟨z.2, z.1.2 + (z.1.1.2.1.val + z.1.2) % 2⟩ : Σ _i : ℕ, ℕ))
      · intro z hz
        have hzf := Finset.mem_filter.mp hz
        have hzo := Finset.mem_filter.mp hzf.1
        have hzt := Finset.mem_sigma.mp hzo.1
        have hsj := hzt.1
        have hich := Finset.mem_filter.mp hzt.2
        have hpar_ne : cut z.2 % 2 ≠ z.1.1.2.1.val := hzo.2
        have hab := ha_bound hsj
        have hi_len : (W z.2).length = z.1.1.1 := hich.2.1
        let b := (z.1.1.2.1.val + z.1.2) % 2
        let a := z.1.2 + b
        have hodd_i : (cut z.2 + a) % 2 = 1 := by
          have := z.1.1.2.1.isLt; dsimp [a, b]; omega
        have hdigits (q : Fin h) :
            (W z.2).getD (a + 2 * q.val) 0 = (if b = 0 then ue q else uo q).val := by
          have hq := q.isLt
          have hev : (z.1.1.2.1.val + (a + 2 * q.val)) % 2 = 0 := by dsimp [a, b]; omega
          have hm := (Finset.mem_filter.mp (Finset.mem_sigma.mp hsj).2).2.2 q
          rw [hich.2.2 (a + 2 * q.val) (by omega) hev]
          exact hm
        cases isZero
        · have hb1 : b ≠ 0 := by
            have := hzf.2; dsimp [b]; simp only [beq_eq_false_iff_ne] at this; exact this
          refine Finset.mem_sigma.mpr ⟨hich.1, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by dsimp only; omega), by dsimp only; omega, hodd_i, fun q => ?_⟩⟩
          simpa only [hb1, ↓reduceIte] using hdigits q
        · have hb0 : b = 0 := by
            have := hzf.2; dsimp [b]; simp only [beq_iff_eq] at this; exact this
          refine Finset.mem_sigma.mpr ⟨hich.1, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by dsimp only; omega), by dsimp only; omega, hodd_i, fun q => ?_⟩⟩
          simpa only [hb0, ↓reduceIte] using hdigits q
      · intro z₁ hz₁ z₂ hz₂ heq
        have h1f := Finset.mem_filter.mp hz₁
        have h2f := Finset.mem_filter.mp hz₂
        have h1o := Finset.mem_filter.mp h1f.1
        have h2o := Finset.mem_filter.mp h2f.1
        have h1t := Finset.mem_sigma.mp h1o.1
        have h2t := Finset.mem_sigma.mp h2o.1
        have hi_eq : z₁.2 = z₂.2 := congrArg Sigma.fst heq
        have ha_eq : z₁.1.2 + (z₁.1.1.2.1.val + z₁.1.2) % 2 =
            z₂.1.2 + (z₂.1.1.2.1.val + z₂.1.2) % 2 :=
          eq_of_heq (Sigma.mk.inj heq).2
        have hb_eq : (z₁.1.1.2.1.val + z₁.1.2) % 2 = (z₂.1.1.2.1.val + z₂.1.2) % 2 := by
          have e1 := h1f.2; have e2 := h2f.2
          cases isZero <;> simp_all
        have hj_eq : z₁.1.2 = z₂.1.2 := by omega
        have hpar_eq : z₁.1.1.2.1 = z₂.1.1.2.1 := Fin.ext (by
          have a := h1o.2; have b := h2o.2
          have c := z₁.1.1.2.1.isLt; have d := z₂.1.1.2.1.isLt
          rw [hi_eq] at a; omega)
        have hs1 := eq_sigAtPar_of_mem_charged (hwf_of_mem h1t.1) h1t.2
        have hs2 := eq_sigAtPar_of_mem_charged (hwf_of_mem h2t.1) h2t.2
        have hs_eq : z₁.1.1 = z₂.1.1 := by rw [hs1, hs2, hi_eq, hpar_eq]
        exact Sigma.ext (Sigma.ext hs_eq (heq_of_eq hj_eq)) (heq_of_eq hi_eq)
    have h0 := hpart true
    have h1 := hpart false
    have ho0 : oppPar.filter (fun z => ((z.1.1.2.1.val + z.1.2) % 2 == 0) = true) = opp0 := by
      ext z; simp [opp0]
    have ho1 : oppPar.filter (fun z => ((z.1.1.2.1.val + z.1.2) % 2 == 0) = false) = opp1 := by
      ext z; simp [opp1]
    rw [ho0, if_pos rfl] at h0
    rw [ho1, if_neg (by decide)] at h1
    change oppPar.card ≤ fpE.card + fpO.card
    omega
  -- Combine everything and multiply by `10^h`.
  have hfpE := free_pattern_bound (N := N) hpos ue
  have hfpO := free_pattern_bound (N := N) hpos uo
  have h9 : 9 * internalCount N u * 10 ^ (r / 2 + h) ≤
      1100 * ((streamCount N ue + streamCount N uo) * 10 ^ h + 2200 * cut N) := by
    rw [← hocc_card, pow_add]
    calc
      9 * occ.card * (10 ^ (r / 2) * 10 ^ h)
        = (9 * occ.card * 10 ^ (r / 2)) * 10 ^ h := by ring
      _ ≤ (9 * (∑ sj ∈ validSJ, (fiber sj).card) * 10 ^ (r / 2)) * 10 ^ h :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 hcov))
      _ = (∑ sj ∈ validSJ, 9 * (fiber sj).card * 10 ^ (r / 2)) * 10 ^ h := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ (∑ sj ∈ validSJ, 1100 * (chargedOf N sj.1).card) * 10 ^ h :=
          Nat.mul_le_mul_right _ (Finset.sum_le_sum hfib)
      _ = 1100 * (triples.card * 10 ^ h) := by
          rw [← Finset.mul_sum, htriple_sum]; ring
      _ = 1100 * (samePar.card * 10 ^ h + oppPar.card * 10 ^ h) := by
          rw [htriple_split, add_mul]
      _ ≤ 1100 * ((streamCount N ue + streamCount N uo) * 10 ^ h +
            (freePatternCount N ue * 10 ^ h + freePatternCount N uo * 10 ^ h)) := by
          apply Nat.mul_le_mul_left 1100
          apply Nat.add_le_add (Nat.mul_le_mul_right _ hsame_bd)
          rw [← add_mul]
          exact Nat.mul_le_mul_right _ hopp_bd
      _ ≤ 1100 * ((streamCount N ue + streamCount N uo) * 10 ^ h + 2200 * cut N) := by
          apply Nat.mul_le_mul_left 1100
          omega
  dsimp only [h, ue, uo] at h9
  have h9' : 9 * (internalCount N u * 10 ^ (r / 2 + (r / 2 - 1))) ≤
      9 * (270000 * ((streamCount N (evenSub hr u) + streamCount N (oddSub hr u)) * 10 ^ (r / 2 - 1) + cut N)) := by
    have : 9 * (internalCount N u * 10 ^ (r / 2 + (r / 2 - 1))) =
        9 * internalCount N u * 10 ^ (r / 2 + (r / 2 - 1)) := by ring
    omega
  exact Nat.le_of_mul_le_mul_left h9' (by decide)

theorem B_recurrence {N r : ℕ} (hr : 4 ≤ r) :
    B N r * 10 ^ (r / 2 + (r / 2 - 1)) ≤
      540000 * (A N (r / 2 - 1) * 10 ^ (r / 2 - 1) + cut N) := by
  have hle : ∀ u : Fin r → Fin 10,
      internalCount N u * 10 ^ (r / 2 + (r / 2 - 1)) ≤
        540000 * (A N (r / 2 - 1) * 10 ^ (r / 2 - 1) + cut N) := by
    intro u
    have hs := internal_step_word (N := N) hr u
    have h1 := streamCount_le_A N (evenSub hr u)
    have h2 := streamCount_le_A N (oddSub hr u)
    calc
      internalCount N u * 10 ^ (r / 2 + (r / 2 - 1))
        ≤ 270000 * ((A N (r / 2 - 1) + A N (r / 2 - 1)) * 10 ^ (r / 2 - 1) + cut N) :=
          hs.trans (Nat.mul_le_mul_left 270000 (Nat.add_le_add_right
            (Nat.mul_le_mul_right _ (Nat.add_le_add h1 h2)) _))
      _ ≤ 540000 * (A N (r / 2 - 1) * 10 ^ (r / 2 - 1) + cut N) := by ring_nf; omega
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ
    (fun v : Fin r → Fin 10 => internalCount N v) Finset.univ_nonempty
  have hB : B N r = internalCount N u :=
    le_antisymm (Finset.sup_le fun v hv => hu v hv) (internalCount_le_B N u)
  rw [hB]
  exact hle u

theorem Z_recurrence {N r : ℕ} (hr : 4 ≤ r) :
    Z N r * 10 ^ (r / 2 + (r / 2 - 1)) ≤
      540000 * (Z N (r / 2 - 1) * 10 ^ (r / 2 - 1) + cut N) := by
  have hs := internal_step_word (N := N) hr (fun _ : Fin r => ⟨0, by decide⟩)
  have he : evenSub hr (fun _ : Fin r => ⟨0, by decide⟩) = (fun _ => ⟨0, by decide⟩) := rfl
  have ho : oddSub hr (fun _ : Fin r => ⟨0, by decide⟩) = (fun _ => ⟨0, by decide⟩) := rfl
  rw [he, ho, ← Z_eq_streamCount_zero] at hs
  change internalCount N (fun _ : Fin r => ⟨0, by decide⟩) * 10 ^ (r / 2 + (r / 2 - 1)) ≤ _
  calc
    internalCount N (fun _ : Fin r => ⟨0, by decide⟩) * 10 ^ (r / 2 + (r / 2 - 1))
      ≤ 270000 * ((Z N (r / 2 - 1) + Z N (r / 2 - 1)) * 10 ^ (r / 2 - 1) + cut N) := hs
    _ ≤ 540000 * (Z N (r / 2 - 1) * 10 ^ (r / 2 - 1) + cut N) := by ring_nf; omega

/-! ## Two-cut bound relating `A` and `B` -/

theorem A_le_two_B_add_sq {N r : ℕ} (hr : 1 ≤ r) :
    A N r ≤ 2 * B N (r / 2) + r ^ 2 := by
  by_cases hr1 : r = 1
  · subst hr1
    have h1 : A N 1 ≤ cut N := A_le_cut N 1
    have h0 : B N 0 = cut N := by unfold B internalCount; simp
    change A N 1 ≤ 2 * B N 0 + 1
    omega
  have hle : ∀ u : Fin r → Fin 10, streamCount N u ≤ 2 * B N (r / 2) + r ^ 2 := by
    intro u
    unfold streamCount
    rw [if_neg (by omega : r ≠ 0)]
    let occ := (Finset.range (cut N)).filter fun y =>
      y + r ≤ cut N ∧ ∀ t : Fin r, D (y + t.val) = (u t).val
    let pref : Fin (r / 2) → Fin 10 := fun t => u ⟨t.val, by have := t.isLt; omega⟩
    let suff : Fin (r / 2) → Fin 10 := fun t => u ⟨r - r / 2 + t.val, by have := t.isLt; omega⟩
    let leftClean := occ.filter fun y => ¬∃ i, y < cut i ∧ cut i < y + r / 2
    let rightClean := occ.filter fun y => ¬∃ i, y + r - r / 2 < cut i ∧ cut i < y + r
    let twoCut := occ.filter fun y =>
      (∃ i, y < cut i ∧ cut i < y + r / 2) ∧
      (∃ i, y + r - r / 2 < cut i ∧ cut i < y + r)
    have hcov : occ ⊆ leftClean ∪ rightClean ∪ twoCut := by
      intro y hy
      by_cases hl : ∃ i, y < cut i ∧ cut i < y + r / 2
      · by_cases hrt : ∃ i, y + r - r / 2 < cut i ∧ cut i < y + r
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hl, hrt⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hrt⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, hl⟩))
    have hleft_bd : leftClean.card ≤ B N (r / 2) := by
      -- Directly map into internalCount N pref.
      have h2 : leftClean.card ≤ internalCount N pref := by
        unfold internalCount
        rw [if_neg (by omega : r / 2 ≠ 0), ← Finset.card_sigma]
        have hloc (y : ℕ) (hy : y ∈ leftClean) :
            ∃ p < N, cut p ≤ y ∧ y + r / 2 ≤ cut (p + 1) := by
          obtain ⟨p, hlo, hhi⟩ := locate y
          have hmf := Finset.mem_filter.mp hy
          have hmo := Finset.mem_filter.mp hmf.1
          have hpN : p < N := by
            by_contra! hge
            have := mono.monotone hge
            have := Finset.mem_range.mp hmo.1; omega
          refine ⟨p, hpN, hlo, ?_⟩
          by_contra! hcross
          exact hmf.2 ⟨p + 1, hhi, hcross⟩
        apply Finset.card_le_card_of_injOn (fun y =>
          if h : y ∈ leftClean then
            ⟨Classical.choose (hloc y h), y - cut (Classical.choose (hloc y h))⟩
          else ⟨0, 0⟩)
        · intro y hy
          have hy' : y ∈ leftClean := Finset.mem_coe.mp hy
          have hsp := Classical.choose_spec (hloc y hy')
          have hmo := Finset.mem_filter.mp (Finset.mem_filter.mp hy').1
          dsimp only; rw [dif_pos hy']
          have hhi := hsp.2.2; rw [add] at hhi
          refine Finset.mem_sigma.mpr ?_
          dsimp only
          refine ⟨Finset.mem_range.mpr hsp.1,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hsp.2.1; omega),
              by have := hsp.2.1; omega, ?_⟩⟩
          intro t
          rw [← digit _ _ (by have := hsp.2.1; have := t.isLt; omega),
            show cut _ + (y - cut _ + t.val) = y + t.val by have := hsp.2.1; omega]
          exact hmo.2.2 ⟨t.val, by have := t.isLt; omega⟩
        · intro y₁ hy₁ y₂ hy₂ heq
          have hy1 : y₁ ∈ leftClean := Finset.mem_coe.mp hy₁
          have hy2 : y₂ ∈ leftClean := Finset.mem_coe.mp hy₂
          have h1s := Classical.choose_spec (hloc y₁ hy1)
          have h2s := Classical.choose_spec (hloc y₂ hy2)
          dsimp only at heq
          rw [dif_pos hy1, dif_pos hy2] at heq
          have hp : Classical.choose (hloc y₁ hy1) = Classical.choose (hloc y₂ hy2) :=
            congrArg Sigma.fst heq
          have ho : y₁ - cut (Classical.choose (hloc y₁ hy1)) =
              y₂ - cut (Classical.choose (hloc y₂ hy2)) :=
            eq_of_heq (Sigma.mk.inj heq).2
          rw [hp] at ho h1s; omega
      exact h2.trans (internalCount_le_B N pref)
    have hright_bd : rightClean.card ≤ B N (r / 2) := by
      have h2 : rightClean.card ≤ internalCount N suff := by
        unfold internalCount
        rw [if_neg (by omega : r / 2 ≠ 0), ← Finset.card_sigma]
        have hloc (y : ℕ) (hy : y ∈ rightClean) :
            ∃ p < N, cut p ≤ y + r - r / 2 ∧ y + r ≤ cut (p + 1) := by
          obtain ⟨p, hlo, hhi⟩ := locate (y + r - r / 2)
          have hmf := Finset.mem_filter.mp hy
          have hmo := Finset.mem_filter.mp hmf.1
          have hpN : p < N := by
            by_contra! hge
            have := mono.monotone hge
            have := hmo.2.1; omega
          refine ⟨p, hpN, hlo, ?_⟩
          by_contra! hcross
          exact hmf.2 ⟨p + 1, hhi, hcross⟩
        apply Finset.card_le_card_of_injOn (fun y =>
          if h : y ∈ rightClean then
            ⟨Classical.choose (hloc y h), y + r - r / 2 - cut (Classical.choose (hloc y h))⟩
          else ⟨0, 0⟩)
        · intro y hy
          have hy' : y ∈ rightClean := Finset.mem_coe.mp hy
          have hsp := Classical.choose_spec (hloc y hy')
          have hmo := Finset.mem_filter.mp (Finset.mem_filter.mp hy').1
          dsimp only; rw [dif_pos hy']
          have hhi := hsp.2.2; rw [add] at hhi
          refine Finset.mem_sigma.mpr ?_
          dsimp only
          refine ⟨Finset.mem_range.mpr hsp.1,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hsp.2.1; omega),
              by have := hsp.2.1; omega, ?_⟩⟩
          intro t
          rw [← digit _ _ (by have := hsp.2.1; have := t.isLt; omega),
            show cut _ + (y + r - r / 2 - cut _ + t.val) = y + (r - r / 2 + t.val) by
              have := hsp.2.1; omega]
          exact hmo.2.2 ⟨r - r / 2 + t.val, by have := t.isLt; omega⟩
        · intro y₁ hy₁ y₂ hy₂ heq
          have hy1 : y₁ ∈ rightClean := Finset.mem_coe.mp hy₁
          have hy2 : y₂ ∈ rightClean := Finset.mem_coe.mp hy₂
          have h1s := Classical.choose_spec (hloc y₁ hy1)
          have h2s := Classical.choose_spec (hloc y₂ hy2)
          dsimp only at heq
          rw [dif_pos hy1, dif_pos hy2] at heq
          have hp : Classical.choose (hloc y₁ hy1) = Classical.choose (hloc y₂ hy2) :=
            congrArg Sigma.fst heq
          have ho : y₁ + r - r / 2 - cut (Classical.choose (hloc y₁ hy1)) =
              y₂ + r - r / 2 - cut (Classical.choose (hloc y₂ hy2)) :=
            eq_of_heq (Sigma.mk.inj heq).2
          rw [hp] at ho h1s; omega
      exact h2.trans (internalCount_le_B N suff)
    -- Every `y ∈ twoCut` contains a complete term `W i` inside `(y, y + r)`, uniquely determined
    -- by its endpoint offsets `(cut i - y, cut (i + 1) - y) ∈ range r × range r`.
    have htwo_bd : twoCut.card ≤ r ^ 2 := by
      have hex_term (y : ℕ) (hy : y ∈ twoCut) :
          ∃ i, y < cut i ∧ cut (i + 1) < y + r := by
        have hmt := Finset.mem_filter.mp hy
        obtain ⟨i₁, hi₁l, hi₁r⟩ := hmt.2.1
        obtain ⟨i₂, hi₂l, hi₂r⟩ := hmt.2.2
        have hlt : i₁ < i₂ := mono.lt_iff_lt.mp (by omega)
        have hle : cut (i₁ + 1) ≤ cut i₂ := mono.monotone (show i₁ + 1 ≤ i₂ by omega)
        exact ⟨i₁, hi₁l, lt_of_le_of_lt hle hi₂r⟩
      let pickI (y : ℕ) : ℕ := if h : y ∈ twoCut then Classical.choose (hex_term y h) else 0
      have hcard : twoCut.card ≤ ((Finset.range r) ×ˢ (Finset.range r)).card := by
        apply Finset.card_le_card_of_injOn (fun y => (cut (pickI y) - y, cut (pickI y + 1) - y))
        · intro y hy
          have hy' : y ∈ twoCut := Finset.mem_coe.mp hy
          have hsp := Classical.choose_spec (hex_term y hy')
          dsimp only
          have hpi : pickI y = Classical.choose (hex_term y hy') := dif_pos hy'
          have hadd := add (Classical.choose (hex_term y hy'))
          rw [hpi]
          exact Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
        · intro y₁ hy₁ y₂ hy₂ heq
          have hy1 : y₁ ∈ twoCut := Finset.mem_coe.mp hy₁
          have hy2 : y₂ ∈ twoCut := Finset.mem_coe.mp hy₂
          have h1o := (Finset.mem_filter.mp (Finset.mem_filter.mp hy1).1).2.2
          have h2o := (Finset.mem_filter.mp (Finset.mem_filter.mp hy2).1).2.2
          have h1s := Classical.choose_spec (hex_term y₁ hy1)
          have h2s := Classical.choose_spec (hex_term y₂ hy2)
          dsimp only at heq
          rw [show pickI y₁ = Classical.choose (hex_term y₁ hy1) from dif_pos hy1,
            show pickI y₂ = Classical.choose (hex_term y₂ hy2) from dif_pos hy2] at heq
          have hα : cut (Classical.choose (hex_term y₁ hy₁)) - y₁ =
              cut (Classical.choose (hex_term y₂ hy₂)) - y₂ := (Prod.mk.inj heq).1
          have hβ : cut (Classical.choose (hex_term y₁ hy₁) + 1) - y₁ =
              cut (Classical.choose (hex_term y₂ hy₂) + 1) - y₂ := (Prod.mk.inj heq).2
          let i₁ := Classical.choose (hex_term y₁ hy₁)
          let i₂ := Classical.choose (hex_term y₂ hy₂)
          change y₁ < cut i₁ ∧ cut (i₁ + 1) < y₁ + r at h1s
          change y₂ < cut i₂ ∧ cut (i₂ + 1) < y₂ + r at h2s
          change cut i₁ - y₁ = cut i₂ - y₂ at hα
          change cut (i₁ + 1) - y₁ = cut (i₂ + 1) - y₂ at hβ
          have hlen_eq : (W i₁).length = (W i₂).length := by
            have e1 := add i₁; have e2 := add i₂; omega
          have hw_eq : W i₁ = W i₂ := by
            apply List.ext_getElem hlen_eq
            intro j hj1 hj2
            rw [← List.getD_eq_getElem _ 0 hj1, ← List.getD_eq_getElem _ 0 hj2,
              ← digit i₁ j hj1, ← digit i₂ j hj2]
            have h1 := h1o ⟨cut i₁ - y₁ + j, by have := add i₁; omega⟩
            have h2 := h2o ⟨cut i₂ - y₂ + j, by have := add i₂; omega⟩
            dsimp only at h1 h2
            rw [show y₁ + (cut i₁ - y₁ + j) = cut i₁ + j by omega] at h1
            rw [show y₂ + (cut i₂ - y₂ + j) = cut i₂ + j by omega] at h2
            have hidx : cut i₁ - y₁ + j = cut i₂ - y₂ + j := by omega
            have hu : u ⟨cut i₁ - y₁ + j, by have := add i₁; omega⟩ =
                u ⟨cut i₂ - y₂ + j, by have := add i₂; omega⟩ := by
              congr 1; exact Fin.ext hidx
            rw [h1, h2, hu]
          have hi_eq : i₁ = i₂ := same_word_index hw_eq
          have hα' : cut i₁ - y₁ = cut i₂ - y₂ := hα
          rw [hi_eq] at hα' h1s
          omega
      simpa [Finset.card_product, sq] using hcard
    calc
      occ.card ≤ (leftClean ∪ rightClean ∪ twoCut).card := Finset.card_le_card hcov
      _ ≤ (leftClean ∪ rightClean).card + twoCut.card := Finset.card_union_le _ _
      _ ≤ leftClean.card + rightClean.card + twoCut.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ B N (r / 2) + B N (r / 2) + r ^ 2 :=
          Nat.add_le_add (Nat.add_le_add hleft_bd hright_bd) htwo_bd
      _ = 2 * B N (r / 2) + r ^ 2 := by ring
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ
    (fun v : Fin r → Fin 10 => streamCount N v) Finset.univ_nonempty
  have hA : A N r = streamCount N u :=
    le_antisymm (Finset.sup_le fun v hv => hu v hv) (streamCount_le_A N u)
  rw [hA]
  exact hle u

/-! ## Iterated polynomial-logarithmic frequency bounds (pure `ℕ` and `ℝ`) -/

private theorem sq_le_hundred_pow_third (r : ℕ) : r ^ 2 ≤ 100 * 10 ^ (r / 3) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hsmall : r < 6
    · interval_cases r <;> decide
    · have hih := ih (r - 3) (by omega)
      have hdiv : r / 3 = (r - 3) / 3 + 1 := by omega
      rw [hdiv, pow_succ]
      have hsq : r ^ 2 ≤ 10 * (r - 3) ^ 2 := by
        have h3 : 3 ≤ r := by omega
        have he : r = (r - 3) + 3 := by omega
        set m := r - 3
        have hm : 3 ≤ m := by omega
        rw [he]; nlinarith
      calc
        r ^ 2 ≤ 10 * (r - 3) ^ 2 := hsq
        _ ≤ 10 * (100 * 10 ^ ((r - 3) / 3)) := Nat.mul_le_mul_left 10 hih
        _ = 100 * (10 ^ ((r - 3) / 3) * 10) := by ring

/-- Explicit zero-run frequency bound: `Z N r ≤ 108000000 * (r + 1)^27 * cut N * 10^(-r)`. -/
theorem zero_run_bound (N r : ℕ) :
    Z N r * 10 ^ r ≤ 108000000 * (r + 1) ^ 27 * cut N := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr4 : r < 4
    · have hz := Z_le_cut N r
      have hp : 10 ^ r ≤ 1000 := by
        have := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : r ≤ 3)
        norm_num at this; exact this
      have hrp : 1 ≤ (r + 1) ^ 27 := Nat.one_le_pow _ _ (by omega)
      calc
        Z N r * 10 ^ r ≤ cut N * 1000 := Nat.mul_le_mul hz hp
        _ = 1000 * cut N := mul_comm _ _
        _ ≤ 108000000 * (r + 1) ^ 27 * cut N := Nat.mul_le_mul_right _ (by omega)
    · let h := r / 2 - 1
      have hlt : h < r := by dsimp [h]; omega
      have hexp : r ≤ r / 2 + h + 2 := by dsimp [h]; omega
      have hrec := Z_recurrence (N := N) (r := r) (by omega)
      have hih := ih h hlt
      have hstep : Z N r * 10 ^ r ≤ 54000000 * (Z N h * 10 ^ h + cut N) := by
        calc
          Z N r * 10 ^ r ≤ Z N r * 10 ^ (r / 2 + h + 2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp)
          _ = 100 * (Z N r * 10 ^ (r / 2 + h)) := by rw [pow_add]; ring
          _ ≤ 100 * (540000 * (Z N h * 10 ^ h + cut N)) := Nat.mul_le_mul_left 100 hrec
          _ = 54000000 * (Z N h * 10 ^ h + cut N) := by ring
      have hhalf : 2 * (h + 1) ≤ r + 1 := by dsimp [h]; omega
      have hpow2 : 2 ^ 27 * (h + 1) ^ 27 ≤ (r + 1) ^ 27 := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left hhalf 27
      have hrp : 1 ≤ (r + 1) ^ 27 := Nat.one_le_pow _ _ (by omega)
      calc
        Z N r * 10 ^ r
          ≤ 54000000 * (108000000 * (h + 1) ^ 27 * cut N + cut N) :=
            hstep.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hih _))
        _ = (54000000 * 108000000 * (h + 1) ^ 27 + 54000000) * cut N := by ring
        _ ≤ 108000000 * (r + 1) ^ 27 * cut N := by
            apply Nat.mul_le_mul_right
            have h27 : (2 : ℕ) ^ 27 = 134217728 := by norm_num
            omega

/-- Explicit internal-word frequency bound:
`B N r ≤ 10^12 * (r + 1)^18 * cut N * 10^(-⌊2r/3⌋)`. -/
theorem internal_freq_bound (N r : ℕ) :
    B N r * 10 ^ (2 * r / 3) ≤ 10 ^ 12 * (r + 1) ^ 18 * cut N := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr12 : r < 12
    · have hb := B_le_cut N r
      have hp : 10 ^ (2 * r / 3) ≤ 10 ^ 7 :=
        Nat.pow_le_pow_right (by decide : 0 < 10) (by omega)
      have hrp : 1 ≤ (r + 1) ^ 18 := Nat.one_le_pow _ _ (by omega)
      calc
        B N r * 10 ^ (2 * r / 3) ≤ cut N * 10 ^ 7 := Nat.mul_le_mul hb hp
        _ = 10 ^ 7 * cut N := mul_comm _ _
        _ ≤ 10 ^ 12 * (r + 1) ^ 18 * cut N :=
            Nat.mul_le_mul_right _ ((by norm_num : (10 : ℕ) ^ 7 ≤ 10 ^ 12).trans
              (Nat.le_mul_of_pos_right _ hrp))
    by_cases hzero : B N r = 0
    · rw [hzero, zero_mul]; exact Nat.zero_le _
    have hpos : 0 < B N r := Nat.pos_of_ne_zero hzero
    let h := r / 2 - 1
    let q := h / 2
    have hlt : q < r := by dsimp [q, h]; omega
    have hrec := B_recurrence (N := N) (r := r) (by omega)
    have hA := A_le_two_B_add_sq (N := N) (r := h) (by dsimp [h]; omega)
    have hstep1 : B N r * 10 ^ (r / 2 + h) ≤
        540000 * (2 * B N q * 10 ^ h + h ^ 2 * 10 ^ h + cut N) := by
      calc
        B N r * 10 ^ (r / 2 + h)
          ≤ 540000 * ((2 * B N q + h ^ 2) * 10 ^ h + cut N) :=
            hrec.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
              (Nat.mul_le_mul_right _ hA) _))
        _ = 540000 * (2 * B N q * 10 ^ h + h ^ 2 * 10 ^ h + cut N) := by ring
    have hexp_q : 2 * r / 3 ≤ r / 2 + 2 * q / 3 + 2 := by dsimp [q, h]; omega
    have hexp_h2 : 2 * r / 3 ≤ r / 2 + r / 6 + 1 := by omega
    have hexp_third : r / 3 + r / 6 ≤ r / 2 := by omega
    have hexp_cut : 2 * r / 3 ≤ r / 2 + h := by dsimp [h]; omega
    have hterm1 : 2 * B N q * 10 ^ h * 10 ^ (2 * r / 3) ≤
        200 * (B N q * 10 ^ (2 * q / 3)) * 10 ^ (r / 2 + h) := by
      calc
        2 * B N q * 10 ^ h * 10 ^ (2 * r / 3)
          ≤ 2 * B N q * 10 ^ h * 10 ^ (r / 2 + 2 * q / 3 + 2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp_q)
        _ = 200 * (B N q * 10 ^ (2 * q / 3)) * 10 ^ (r / 2 + h) := by
            rw [pow_add, pow_add, pow_add]; ring
    have hpow_half := pow_half_le_cut_of_B_pos hpos
    have hsq := sq_le_hundred_pow_third r
    have hterm2 : h ^ 2 * 10 ^ h * 10 ^ (2 * r / 3) ≤
        100000 * cut N * 10 ^ (r / 2 + h) := by
      have hh_le : h ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by dsimp [h]; omega) 2
      have hmid : h ^ 2 * 10 ^ (2 * r / 3) ≤ 100000 * cut N * 10 ^ (r / 2) := by
        calc
          h ^ 2 * 10 ^ (2 * r / 3)
            ≤ (100 * 10 ^ (r / 3)) * 10 ^ (r / 2 + r / 6 + 1) :=
              Nat.mul_le_mul (hh_le.trans hsq) (Nat.pow_le_pow_right (by decide) hexp_h2)
          _ = 1000 * (10 ^ (r / 3 + r / 6)) * 10 ^ (r / 2) := by
              rw [pow_add, pow_add, pow_add]; ring
          _ ≤ 1000 * 10 ^ (r / 2) * 10 ^ (r / 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000
                (Nat.pow_le_pow_right (by decide) hexp_third))
          _ ≤ 1000 * (100 * cut N) * 10 ^ (r / 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 hpow_half)
          _ = 100000 * cut N * 10 ^ (r / 2) := by ring
      calc
        h ^ 2 * 10 ^ h * 10 ^ (2 * r / 3)
          = (h ^ 2 * 10 ^ (2 * r / 3)) * 10 ^ h := by ring
        _ ≤ (100000 * cut N * 10 ^ (r / 2)) * 10 ^ h := Nat.mul_le_mul_right _ hmid
        _ = 100000 * cut N * 10 ^ (r / 2 + h) := by rw [pow_add]; ring
    have hterm3 : cut N * 10 ^ (2 * r / 3) ≤ cut N * 10 ^ (r / 2 + h) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp_cut)
    have hcancel : B N r * 10 ^ (2 * r / 3) ≤
        108000000 * (B N q * 10 ^ (2 * q / 3)) + 54000540000 * cut N := by
      have hmul : (B N r * 10 ^ (2 * r / 3)) * 10 ^ (r / 2 + h) ≤
          (108000000 * (B N q * 10 ^ (2 * q / 3)) + 54000540000 * cut N) * 10 ^ (r / 2 + h) := by
        calc
          (B N r * 10 ^ (2 * r / 3)) * 10 ^ (r / 2 + h)
            = (B N r * 10 ^ (r / 2 + h)) * 10 ^ (2 * r / 3) := by ring
          _ ≤ 540000 * (2 * B N q * 10 ^ h * 10 ^ (2 * r / 3) +
                h ^ 2 * 10 ^ h * 10 ^ (2 * r / 3) +
                cut N * 10 ^ (2 * r / 3)) := by
              have := Nat.mul_le_mul_right (10 ^ (2 * r / 3)) hstep1
              linarith
          _ ≤ 540000 * (200 * (B N q * 10 ^ (2 * q / 3)) * 10 ^ (r / 2 + h) +
                100000 * cut N * 10 ^ (r / 2 + h) +
                cut N * 10 ^ (r / 2 + h)) :=
              Nat.mul_le_mul_left 540000 (Nat.add_le_add (Nat.add_le_add hterm1 hterm2) hterm3)
          _ = (108000000 * (B N q * 10 ^ (2 * q / 3)) + 54000540000 * cut N) *
                10 ^ (r / 2 + h) := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by positivity)
    have hih := ih q hlt
    have hthird : 3 * (q + 1) ≤ r + 1 := by dsimp [q, h]; omega
    have hpow3 : 3 ^ 18 * (q + 1) ^ 18 ≤ (r + 1) ^ 18 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hthird 18
    have hrp : 1 ≤ (r + 1) ^ 18 := Nat.one_le_pow _ _ (by omega)
    calc
      B N r * 10 ^ (2 * r / 3)
        ≤ 108000000 * (10 ^ 12 * (q + 1) ^ 18 * cut N) + 54000540000 * cut N :=
          hcancel.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hih) _)
      _ = (108000000 * 10 ^ 12 * (q + 1) ^ 18 + 54000540000) * cut N := by ring
      _ ≤ 10 ^ 12 * (r + 1) ^ 18 * cut N := by
          apply Nat.mul_le_mul_right
          have h318 : (3 : ℕ) ^ 18 = 387420489 := by norm_num
          omega

/-- Explicit unrestricted stream-word frequency bound:
`A N r ≤ 2 * 10^13 * (r + 1)^18 * (cut N * 10^(-⌊r/3⌋) + 1)`. -/
theorem stream_freq_bound (N r : ℕ) :
    A N r * 10 ^ (r / 3) ≤ 2 * 10 ^ 13 * (r + 1) ^ 18 * (cut N + 10 ^ (r / 3)) := by
  by_cases hr0 : r = 0
  · subst hr0
    have := A_le_cut N 0
    norm_num; omega
  have hA := A_le_two_B_add_sq (N := N) (r := r) (by omega)
  have hB := internal_freq_bound N (r / 2)
  have hexp : r / 3 ≤ 2 * (r / 2) / 3 + 1 := by omega
  have hpow_le : (r / 2 + 1) ^ 18 ≤ (r + 1) ^ 18 := Nat.pow_le_pow_left (by omega) 18
  have hr2 : r ^ 2 ≤ (r + 1) ^ 18 :=
    (Nat.pow_le_pow_left (by omega : r ≤ r + 1) 2).trans
      (Nat.pow_le_pow_right (by omega : 0 < r + 1) (by omega))
  calc
    A N r * 10 ^ (r / 3)
      ≤ 2 * B N (r / 2) * 10 ^ (r / 3) + r ^ 2 * 10 ^ (r / 3) := by
        rw [← add_mul]; exact Nat.mul_le_mul_right _ hA
    _ ≤ 2 * B N (r / 2) * 10 ^ (2 * (r / 2) / 3 + 1) + (r + 1) ^ 18 * 10 ^ (r / 3) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp))
          (Nat.mul_le_mul_right _ hr2)
    _ = 20 * (B N (r / 2) * 10 ^ (2 * (r / 2) / 3)) + (r + 1) ^ 18 * 10 ^ (r / 3) := by
        rw [pow_succ]; ring
    _ ≤ 20 * (10 ^ 12 * (r / 2 + 1) ^ 18 * cut N) + (r + 1) ^ 18 * 10 ^ (r / 3) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 20 hB) _
    _ ≤ 2 * 10 ^ 13 * (r + 1) ^ 18 * cut N + 2 * 10 ^ 13 * (r + 1) ^ 18 * 10 ^ (r / 3) := by
        apply Nat.add_le_add
        · calc 20 * (10 ^ 12 * (r / 2 + 1) ^ 18 * cut N)
              = 2 * 10 ^ 13 * (r / 2 + 1) ^ 18 * cut N := by ring
            _ ≤ 2 * 10 ^ 13 * (r + 1) ^ 18 * cut N :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_le)
        · exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
    _ = 2 * 10 ^ 13 * (r + 1) ^ 18 * (cut N + 10 ^ (r / 3)) := by ring

/-! ## Real-valued `rpow` formulations matching @Ho2ru note 2663052 -/

private theorem rpow_ten_div_le (a b : ℕ) (hb : 0 < b) :
    (10 : ℝ) ^ ((a : ℝ) / (b : ℝ)) ≤ 10 * ((10 ^ (a / b) : ℕ) : ℝ) := by
  have h1 : (a : ℝ) / (b : ℝ) ≤ (a / b : ℕ) + 1 := by
    have hlt : a < b * (a / b + 1) := by
      have := Nat.div_add_mod a b
      have := Nat.mod_lt a hb
      nlinarith
    have hlt' : (a : ℝ) < (b : ℝ) * ((a / b : ℕ) + 1) := by exact_mod_cast hlt
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    exact ((div_lt_iff₀ hbpos).mpr (by linarith)).le
  calc
    (10 : ℝ) ^ ((a : ℝ) / (b : ℝ))
      ≤ (10 : ℝ) ^ (((a / b : ℕ) : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = (10 : ℝ) ^ ((a / b : ℕ) : ℝ) * (10 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_add (by norm_num) _ _
    _ = 10 * ((10 ^ (a / b) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, Real.rpow_one, Nat.cast_pow, Nat.cast_ofNat]; ring

theorem B_le_rpow :
    ∃ C : ℕ, 0 < C ∧ ∀ N r : ℕ,
      (B N r : ℝ) ≤ C * ((r : ℝ) + 1) ^ C * (cut N : ℝ) * (10 : ℝ) ^ (-(2 * (r : ℝ)) / 3) := by
  refine ⟨10 ^ 13, by positivity, fun N r => ?_⟩
  have hnat : (B N r : ℝ) * ((10 ^ (2 * r / 3) : ℕ) : ℝ) ≤
      (10 ^ 12 : ℝ) * ((r : ℝ) + 1) ^ 18 * (cut N : ℝ) := by
    exact_mod_cast internal_freq_bound N r
  have hpos : (0 : ℝ) < (10 : ℝ) ^ ((2 * (r : ℝ)) / 3) := by positivity
  have hrp : (10 : ℝ) ^ ((2 * (r : ℝ)) / 3) ≤ 10 * ((10 ^ (2 * r / 3) : ℕ) : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using rpow_ten_div_le (2 * r) 3 (by decide)
  have hmul : (B N r : ℝ) * (10 : ℝ) ^ ((2 * (r : ℝ)) / 3) ≤
      ((10 ^ 13 : ℕ) : ℝ) * ((r : ℝ) + 1) ^ (10 ^ 13 : ℕ) * (cut N : ℝ) := by
    have hr18 : ((r : ℝ) + 1) ^ 18 ≤ ((r : ℝ) + 1) ^ (10 ^ 13 : ℕ) :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by norm_num)
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc
      (B N r : ℝ) * (10 : ℝ) ^ ((2 * (r : ℝ)) / 3)
        ≤ (B N r : ℝ) * (10 * ((10 ^ (2 * r / 3) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hrp (Nat.cast_nonneg _)
      _ = 10 * ((B N r : ℝ) * ((10 ^ (2 * r / 3) : ℕ) : ℝ)) := by ring
      _ ≤ 10 * ((10 ^ 12 : ℝ) * ((r : ℝ) + 1) ^ 18 * (cut N : ℝ)) := by linarith
      _ = (10 ^ 13 : ℝ) * ((r : ℝ) + 1) ^ 18 * (cut N : ℝ) := by ring
      _ ≤ (10 ^ 13 : ℝ) * ((r : ℝ) + 1) ^ (10 ^ 13 : ℕ) * (cut N : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hr18 (by positivity)) (Nat.cast_nonneg _)
  have hinv : (10 : ℝ) ^ (-(2 * (r : ℝ)) / 3) = ((10 : ℝ) ^ ((2 * (r : ℝ)) / 3))⁻¹ := by
    rw [show -(2 * (r : ℝ)) / 3 = -((2 * (r : ℝ)) / 3) by ring, Real.rpow_neg (by norm_num)]
  rw [hinv]
  exact (le_mul_inv_iff₀ hpos).mpr hmul

theorem A_le_rpow :
    ∃ C : ℕ, 0 < C ∧ ∀ N r : ℕ,
      (A N r : ℝ) ≤ C * ((r : ℝ) + 1) ^ C * ((cut N : ℝ) * (10 : ℝ) ^ (-(r : ℝ) / 3) + 1) := by
  refine ⟨2 * 10 ^ 14, by positivity, fun N r => ?_⟩
  have hnat : (A N r : ℝ) * ((10 ^ (r / 3) : ℕ) : ℝ) ≤
      (2 * 10 ^ 13 : ℝ) * ((r : ℝ) + 1) ^ 18 * ((cut N : ℝ) + ((10 ^ (r / 3) : ℕ) : ℝ)) := by
    exact_mod_cast stream_freq_bound N r
  have hpos : (0 : ℝ) < (10 : ℝ) ^ ((r : ℝ) / 3) := by positivity
  have hrp_up : (10 : ℝ) ^ ((r : ℝ) / 3) ≤ 10 * ((10 ^ (r / 3) : ℕ) : ℝ) := by
    simpa [Nat.cast_ofNat] using rpow_ten_div_le r 3 (by decide)
  have hrp_lo : ((10 ^ (r / 3) : ℕ) : ℝ) ≤ (10 : ℝ) ^ ((r : ℝ) / 3) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hle : r / 3 * 3 ≤ r := Nat.div_mul_le_self r 3
    have hle' : ((r / 3 : ℕ) : ℝ) * 3 ≤ (r : ℝ) := by exact_mod_cast hle
    linarith
  have hmul : (A N r : ℝ) * (10 : ℝ) ^ ((r : ℝ) / 3) ≤
      ((2 * 10 ^ 14 : ℕ) : ℝ) * ((r : ℝ) + 1) ^ (2 * 10 ^ 14 : ℕ) *
        ((cut N : ℝ) + (10 : ℝ) ^ ((r : ℝ) / 3)) := by
    have hr18 : ((r : ℝ) + 1) ^ 18 ≤ ((r : ℝ) + 1) ^ (2 * 10 ^ 14 : ℕ) :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by norm_num)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      (A N r : ℝ) * (10 : ℝ) ^ ((r : ℝ) / 3)
        ≤ (A N r : ℝ) * (10 * ((10 ^ (r / 3) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hrp_up (Nat.cast_nonneg _)
      _ = 10 * ((A N r : ℝ) * ((10 ^ (r / 3) : ℕ) : ℝ)) := by ring
      _ ≤ 10 * ((2 * 10 ^ 13 : ℝ) * ((r : ℝ) + 1) ^ 18 *
            ((cut N : ℝ) + ((10 ^ (r / 3) : ℕ) : ℝ))) := by linarith
      _ = (2 * 10 ^ 14 : ℝ) * ((r : ℝ) + 1) ^ 18 *
            ((cut N : ℝ) + ((10 ^ (r / 3) : ℕ) : ℝ)) := by ring
      _ ≤ (2 * 10 ^ 14 : ℝ) * ((r : ℝ) + 1) ^ 18 *
            ((cut N : ℝ) + (10 : ℝ) ^ ((r : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (2 * 10 ^ 14 : ℝ) * ((r : ℝ) + 1) ^ (2 * 10 ^ 14 : ℕ) *
            ((cut N : ℝ) + (10 : ℝ) ^ ((r : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hr18 (by positivity)) (by positivity)
  have hinv : (10 : ℝ) ^ (-(r : ℝ) / 3) = ((10 : ℝ) ^ ((r : ℝ) / 3))⁻¹ := by
    rw [show -(r : ℝ) / 3 = -((r : ℝ) / 3) by ring, Real.rpow_neg (by norm_num)]
  rw [hinv]
  have hrhs_eq : (cut N : ℝ) * ((10 : ℝ) ^ ((r : ℝ) / 3))⁻¹ + 1 =
      ((cut N : ℝ) + (10 : ℝ) ^ ((r : ℝ) / 3)) * ((10 : ℝ) ^ ((r : ℝ) / 3))⁻¹ := by
    field_simp
  rw [hrhs_eq, ← mul_assoc]
  exact (le_mul_inv_iff₀ hpos).mpr hmul

theorem Z_le_rpow :
    ∃ C : ℕ, 0 < C ∧ ∀ N r : ℕ,
      (Z N r : ℝ) ≤ C * ((r : ℝ) + 1) ^ C * (cut N : ℝ) * (10 : ℝ) ^ (-(r : ℝ)) := by
  refine ⟨108000000, by norm_num, fun N r => ?_⟩
  have hnat : (Z N r : ℝ) * ((10 ^ r : ℕ) : ℝ) ≤
      (108000000 : ℝ) * ((r : ℝ) + 1) ^ 27 * (cut N : ℝ) := by
    exact_mod_cast zero_run_bound N r
  have hpos : (0 : ℝ) < (10 : ℝ) ^ (r : ℝ) := by positivity
  have hinv : (10 : ℝ) ^ (-(r : ℝ)) = ((10 : ℝ) ^ (r : ℝ))⁻¹ := Real.rpow_neg (by norm_num) _
  rw [hinv]
  apply (le_mul_inv_iff₀ hpos).mpr
  rw [Real.rpow_natCast]
  have hr27 : ((r : ℝ) + 1) ^ 27 ≤ ((r : ℝ) + 1) ^ (108000000 : ℕ) :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by norm_num)
  have hnat' : (Z N r : ℝ) * (10 : ℝ) ^ r ≤
      (108000000 : ℝ) * ((r : ℝ) + 1) ^ 27 * (cut N : ℝ) := by
    simpa [Nat.cast_pow, Nat.cast_ofNat] using hnat
  push_cast
  exact hnat'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr27 (by norm_num)) (Nat.cast_nonneg _))

end
end Suffix303
#print axioms Suffix303.free_pattern_bound
#print axioms Suffix303.Z_eq_streamCount_zero
#print axioms Suffix303.B_recurrence
#print axioms Suffix303.Z_recurrence
#print axioms Suffix303.A_le_two_B_add_sq
#print axioms Suffix303.zero_run_bound
#print axioms Suffix303.internal_freq_bound
#print axioms Suffix303.stream_freq_bound
#print axioms Suffix303.B_le_rpow
#print axioms Suffix303.A_le_rpow
#print axioms Suffix303.Z_le_rpow
