import QueueBounds
import UnboundedSig

/-!
# Unconditional polynomial length, zero-run, trailing-zero, and queue-length ceilings for A301743
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-29).
Does not modify any previously verified module.

Proves a universal base-10 arithmetic law for maximum contiguous zero-runs under
addition and applies it to collapse the unconditional upper bounds on OEIS A301743
from exponential Fibonacci growth (`QueueBounds.lean`) down to explicit low-degree
polynomials:
1. **Universal zero-run carry law (`maxZeroRun_add_le`)**: for ALL positive
   integers `x, y > 0`,
   `maxZeroRun (D (x + y)) ≤ max (maxZeroRun (D x)) (maxZeroRun (D y)) + carries x y`,
   where `carries x y` is Kummer's exact base-10 carry count.
2. **Exact carry-sum telescoping on A301743 (`sum_zeroRun_step`,
   `sum_zeroRun_le_carries`, `term_zeroRun_le_quad`, `term_v10_le_quad`)**:
   the running maximum zero-run across adjacent sums satisfies
   `S_Z (n + 1) ≤ S_Z n + carries (a n) (a (n + 1))`, yielding the unconditional
   quadratic ceilings `2 * maxZeroRun (D (a n)) ≤ n * (n + 1) + 4` and
   `2 * v10 (a n) ≤ n * (n + 1) + 4`.
3. **Unconditional cubic decimal-length ceiling (`term_len_le_cubic`,
   `term_lt_pow_cubic`, `digitStr_len_le_quartic`, `queue_len_le_quartic`)**:
   combining `nz (a n) ≤ n + 1` with the quadratic zero-run bound proves
   `2 * (D (a n)).length ≤ (n + 1) * (n * (n + 1) + 6)` (i.e. `|D (a n)| = O(n³)`),
   `a n < 10 ^ ((n + 1) * (n * (n + 1) + 6))`, and polynomial `O(n⁴)` bounds on
   both `(digitStr a n).length` and `(D r).length`.
-/

namespace Sum301.PolyLength
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.Lookahead
open Sum301.QueueCarry Sum301.NonzeroFlow Sum301.QueueBounds Sum301.UnboundedSig
open Sum301.Transport
open scoped Classical

/-- Maximum length of a contiguous run of `0` digits in a list `l`. -/
noncomputable def maxZeroRun (l : List ℕ) : ℕ :=
  ((Finset.range (l.length + 1)).filter (fun t => List.replicate t 0 <:+: l)).sup id

theorem le_maxZeroRun_of_infix {l : List ℕ} {t : ℕ} (h : List.replicate t 0 <:+: l) :
    t ≤ maxZeroRun l := by
  have hlen : t ≤ l.length := by
    simpa [List.length_replicate] using h.length_le
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)

theorem maxZeroRun_le_iff {l : List ℕ} {K : ℕ} :
    maxZeroRun l ≤ K ↔ ∀ t, List.replicate t 0 <:+: l → t ≤ K := by
  constructor
  · intro hK t ht
    exact (le_maxZeroRun_of_infix ht).trans hK
  · intro hall
    unfold maxZeroRun
    rw [Finset.sup_le_iff]
    intro t ht
    exact hall t (Finset.mem_filter.mp ht).2

theorem maxZeroRun_mono {l1 l2 : List ℕ} (h : l1 <:+: l2) :
    maxZeroRun l1 ≤ maxZeroRun l2 :=
  maxZeroRun_le_iff.mpr (fun _ ht => le_maxZeroRun_of_infix (ht.trans h))

theorem maxZeroRun_nil : maxZeroRun [] = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [maxZeroRun_le_iff]
  intro t ht
  have := ht.length_le
  simp at this
  omega

/-- No contiguous run of zeroes can cross into a suffix whose leading digit is nonzero. -/
theorem maxZeroRun_append_of_head_ne_zero {u v : List ℕ}
    (hv : ∀ d s, v = d :: s → d ≠ 0) :
    maxZeroRun (u ++ v) ≤ max (maxZeroRun u) (maxZeroRun v) := by
  rw [maxZeroRun_le_iff]
  intro t ⟨a, b, hab⟩
  by_cases h1 : a.length + t ≤ u.length
  · have htake : (u ++ v).take u.length = u := by simp
    have hu : u = a ++ List.replicate t 0 ++ (b.take (u.length - (a.length + t))) := by
      have h := congrArg (List.take u.length) hab
      rw [htake, List.append_assoc, List.take_append,
        List.take_of_length_le (by omega : a.length ≤ u.length),
        List.take_append,
        List.take_of_length_le (by simp; omega : (List.replicate t 0).length ≤ u.length - a.length)] at h
      simpa [List.length_replicate, List.append_assoc, Nat.sub_sub] using h.symm
    exact (le_maxZeroRun_of_infix ⟨a, _, hu.symm⟩).trans (le_max_left _ _)
  · by_cases h2 : u.length ≤ a.length
    · have hdrop : (u ++ v).drop u.length = v := by simp
      have hv_eq : v = a.drop u.length ++ List.replicate t 0 ++ b := by
        have h := congrArg (List.drop u.length) hab
        rw [hdrop, List.append_assoc, List.drop_append_of_le_length h2] at h
        simpa [List.append_assoc] using h.symm
      exact (le_maxZeroRun_of_infix ⟨a.drop u.length, b, hv_eq.symm⟩).trans (le_max_right _ _)
    · -- Impossible: `u.length` falls strictly inside `List.replicate t 0`, forcing `v[0] = 0`.
      have hu_lt : u.length < (u ++ v).length := by
        have hlen := congrArg List.length hab
        simp only [List.length_append, List.length_replicate] at hlen
        rw [List.length_append]
        omega
      have hv_ne : v ≠ [] := by
        intro hnil
        rw [hnil, List.append_nil] at hu_lt
        omega
      cases hv_c : v with
      | nil => exact (hv_ne hv_c).elim
      | cons d s =>
        have hdv : (u ++ v)[u.length]'hu_lt = d := by
          simp [hv_c]
        have hidx_lt : u.length < (a ++ List.replicate t 0 ++ b).length := by
          rwa [hab]
        have hidx_in : u.length < (a ++ List.replicate t 0).length := by
          simp only [List.length_append, List.length_replicate]; omega
        have hzero : (a ++ List.replicate t 0 ++ b)[u.length]'hidx_lt = 0 := by
          rw [List.getElem_append_left hidx_in,
            List.getElem_append_right (by omega : a.length ≤ u.length),
            List.getElem_replicate]
        have heq : (u ++ v)[u.length]'hu_lt = (a ++ List.replicate t 0 ++ b)[u.length]'hidx_lt := by
          congr 1; exact hab.symm
        exact (hv d s hv_c (hdv.symm.trans (heq.trans hzero))).elim

private theorem after_zeros_poly (l : List ℕ) :
    (∀ d ∈ l, d = 0) ∨ ∃ z e u, l = z ++ e :: u ∧ (∀ c ∈ z, c = 0) ∧ e ≠ 0 := by
  induction l with
  | nil => left; simp
  | cons d t ih =>
    by_cases hd : d = 0
    · rcases ih with hz | ⟨z, e, u, ht, hzero, he⟩
      · left; intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
        · exact hd
        · exact hz c hc'
      · right; refine ⟨0 :: z, e, u, by rw [hd, ht]; rfl, ?_, he⟩
        intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
        · rfl
        · exact hzero c hc'
    · right; exact ⟨[], d, t, rfl, by simp, hd⟩

private theorem list_eq_rep_zero {l : List ℕ} (h : ∀ c ∈ l, c = 0) :
    l = List.replicate l.length 0 := by
  induction l with
  | nil => simp
  | cons d t ih =>
    have hd : d = 0 := h d (List.mem_cons_self ..)
    have ht := ih (fun c hc => h c (List.mem_cons_of_mem d hc))
    rw [hd, List.length_cons, List.replicate_succ]
    exact congrArg (0 :: ·) ht

/-- Any list starting with a nonzero element has length at most
`(# nonzero elements) * (maxZeroRun + 1)`. -/
theorem length_le_nz_mul_maxZeroRun_succ (l : List ℕ)
    (hhead : ∀ d s, l = d :: s → d ≠ 0) :
    l.length ≤ (l.filter (· ≠ 0)).length * (maxZeroRun l + 1) := by
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases l with
    | nil => simp at hn; omega
    | cons d rest =>
      have hd : d ≠ 0 := hhead d rest rfl
      rcases after_zeros_poly rest with hall0 | ⟨z, e, u, hrest, hz0, he⟩
      · have hrep : rest = List.replicate rest.length 0 := list_eq_rep_zero hall0
        have hzr : rest.length ≤ maxZeroRun (d :: rest) :=
          le_maxZeroRun_of_infix ⟨[d], [], by rw [← hrep]; simp⟩
        have hfilt : ((d :: rest).filter (· ≠ 0)).length = 1 := by
          rw [List.filter_cons, if_pos (decide_eq_true hd)]
          have hempty : rest.filter (· ≠ 0) = [] := by
            rw [List.filter_eq_nil_iff]
            intro c hc
            simp [hall0 c hc]
          rw [hempty]; rfl
        rw [hfilt, one_mul, ← hn, List.length_cons]
        omega
      · subst hrest
        have hrep : z = List.replicate z.length 0 := list_eq_rep_zero hz0
        have hzr : z.length ≤ maxZeroRun (d :: (z ++ e :: u)) :=
          le_maxZeroRun_of_infix ⟨[d], e :: u, by rw [← hrep]; simp⟩
        have hlt : (e :: u).length < n := by
          rw [← hn]; simp
        have hrec := ih (e :: u).length hlt (e :: u)
          (fun d' s' h' => (List.cons.inj h').1 ▸ he) rfl
        have hmono : maxZeroRun (e :: u) ≤ maxZeroRun (d :: (z ++ e :: u)) :=
          maxZeroRun_mono ⟨d :: z, [], by simp⟩
        have hrec' : (e :: u).length ≤
            ((e :: u).filter (· ≠ 0)).length * (maxZeroRun (d :: (z ++ e :: u)) + 1) :=
          hrec.trans (Nat.mul_le_mul_left _ (by omega))
        have hfilt_z : z.filter (· ≠ 0) = [] := by
          rw [List.filter_eq_nil_iff]; intro c hc; simp [hz0 c hc]
        have hfilt : ((d :: (z ++ e :: u)).filter (· ≠ 0)).length =
            1 + ((e :: u).filter (· ≠ 0)).length := by
          rw [List.filter_cons, if_pos (decide_eq_true hd), List.filter_append, hfilt_z,
            List.nil_append, List.length_cons]
          omega
        rw [hfilt, Nat.add_mul, one_mul, ← hn, List.length_cons, List.length_append]
        omega

theorem v10_le_maxZeroRun {x : ℕ} (hx : 0 < x) :
    v10 x ≤ maxZeroRun (D x) := by
  have h := digits_eq_sigPart_append_zeros hx
  exact le_maxZeroRun_of_infix ⟨D (sigPart x), [], by simp [h]⟩

/-! ### Exact Kummer carry-count representation and the universal zero-run addition law -/

/-- Incoming base-10 carry into decimal position `k` (`0` or `1`) in `x + y`. -/
def carryAt (x y k : ℕ) : ℕ := (x % 10 ^ k + y % 10 ^ k) / 10 ^ k

theorem carryAt_zero (x y : ℕ) : carryAt x y 0 = 0 := by simp [carryAt, Nat.mod_one]

theorem carryAt_le_one (x y k : ℕ) : carryAt x y k ≤ 1 := by
  have hb : 0 < 10 ^ k := by positivity
  have hx := Nat.mod_lt x hb
  have hy := Nat.mod_lt y hb
  have hlt : carryAt x y k < 2 := (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
  omega

theorem carryAt_eq_zero_of_lt {x y k : ℕ} (h : x + y < 10 ^ k) :
    carryAt x y k = 0 := by
  unfold carryAt
  apply Nat.div_eq_of_lt
  have hx := Nat.mod_le x (10 ^ k)
  have hy := Nat.mod_le y (10 ^ k)
  omega

theorem digit_add_carryAt (x y k : ℕ) :
    digit x k + digit y k + carryAt x y k =
      digit (x + y) k + 10 * carryAt x y (k + 1) := by
  let b := 10 ^ k
  have hb : 0 < b := by unfold b; positivity
  have hx_split : x % (10 * b) = x % b + b * digit x k := by
    have h := Nat.mod_add_div (x % (10 * b)) b
    rw [Nat.mod_mod_of_dvd x (dvd_mul_left b 10), Nat.mod_mul_left_div_self] at h
    simpa [digit, b, Nat.mul_comm] using h.symm
  have hy_split : y % (10 * b) = y % b + b * digit y k := by
    have h := Nat.mod_add_div (y % (10 * b)) b
    rw [Nat.mod_mod_of_dvd y (dvd_mul_left b 10), Nat.mod_mul_left_div_self] at h
    simpa [digit, b, Nat.mul_comm] using h.symm
  have hdiv_sum : (x % (10 * b) + y % (10 * b)) / b =
      carryAt x y k + digit x k + digit y k := by
    have heq : x % (10 * b) + y % (10 * b) =
        (x % b + y % b) + b * (digit x k + digit y k) := by
      rw [hx_split, hy_split]; ring
    rw [heq, Nat.add_mul_div_left _ _ hb]
    change carryAt x y k + (digit x k + digit y k) = carryAt x y k + digit x k + digit y k
    omega
  have hc_next : carryAt x y (k + 1) = (digit x k + digit y k + carryAt x y k) / 10 := by
    change (x % 10 ^ (k + 1) + y % 10 ^ (k + 1)) / 10 ^ (k + 1) = _
    rw [pow_succ', show 10 ^ k = b from rfl, Nat.mul_comm 10 b, ← Nat.div_div_eq_div_mul,
      Nat.mul_comm b 10, hdiv_sum]
    congr 1; omega
  have hxy_div : (x + y) / b = carryAt x y k + (x / b + y / b) := by
    have g : x + y = (x % b + y % b) + b * (x / b + y / b) := by
      rw [Nat.mul_add]
      have hx := Nat.mod_add_div x b
      have hy := Nat.mod_add_div y b
      omega
    rw [g, Nat.add_mul_div_left _ _ hb]
    rfl
  have hd_xy : digit (x + y) k = (digit x k + digit y k + carryAt x y k) % 10 := by
    change ((x + y) / b) % 10 = (x / b % 10 + y / b % 10 + carryAt x y k) % 10
    rw [hxy_div, Nat.add_comm (carryAt x y k), Nat.add_mod (x / b + y / b),
      Nat.add_mod (x / b) (y / b), ← Nat.add_mod]
  rw [hc_next, hd_xy, Nat.mod_add_div]

theorem sum_digits_eq_digitSum {z M : ℕ} (h : z < 10 ^ M) :
    ∑ k ∈ Finset.range M, digit z k = digitSum z := by
  induction M generalizing z with
  | zero =>
    have hz : z = 0 := by simp at h; omega
    subst hz; simp [digitSum_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ']
    have h0 : digit z 0 = z % 10 := by simp [digit]
    have hshift : ∀ k, digit z (k + 1) = digit (z / 10) k := by
      intro k
      simp [digit, pow_succ', Nat.div_div_eq_div_mul]
    have hq : z / 10 < 10 ^ M := by
      rw [pow_succ'] at h
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by rw [Nat.mul_comm]; exact h)
    simp_rw [hshift]
    rw [ih hq, h0, digitSum_div_add_mod z]

/-- Exact Kummer carry sum: `∑ k < M, carryAt x y (k + 1) = carries x y` whenever `x + y < 10^M`. -/
theorem sum_carryAt_eq_carries {x y M : ℕ} (h : x + y < 10 ^ M) :
    ∑ k ∈ Finset.range M, carryAt x y (k + 1) = carries x y := by
  have hsum := Finset.sum_congr (s₁ := Finset.range M) (s₂ := Finset.range M) rfl
    (fun k _ => digit_add_carryAt x y k)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum,
    sum_digits_eq_digitSum (lt_of_le_of_lt (Nat.le_add_right x y) h),
    sum_digits_eq_digitSum (lt_of_le_of_lt (Nat.le_add_left y x) h),
    sum_digits_eq_digitSum h] at hsum
  have hshift : ∑ k ∈ Finset.range M, carryAt x y k =
      ∑ k ∈ Finset.range M, carryAt x y (k + 1) := by
    cases M with
    | zero => simp
    | succ M =>
      rw [Finset.sum_range_succ', carryAt_zero, Nat.add_zero,
        Finset.sum_range_succ (fun k => carryAt x y (k + 1)) M,
        carryAt_eq_zero_of_lt h, Nat.add_zero]
  have hk := kummer_carries x y
  omega

private theorem digit_eq_getElem_digits {z k : ℕ} (hk : k < (Nat.digits 10 z).length) :
    digit z k = (Nat.digits 10 z)[k]'hk := by
  induction k generalizing z with
  | zero =>
    have hz : 0 < z := by
      by_contra! h0
      have hz0 : z = 0 := Nat.eq_zero_of_le_zero h0
      subst hz0; simp at hk
    simp only [Nat.digits_def' (by decide : 1 < 10) hz, digit, pow_zero, Nat.div_one,
      List.getElem_cons_zero]
  | succ k ih =>
    have hz : 0 < z := by
      by_contra! h0
      have hz0 : z = 0 := Nat.eq_zero_of_le_zero h0
      subst hz0; simp at hk
    have hdef := Nat.digits_def' (by decide : 1 < 10) hz
    have hlt' : k < (Nat.digits 10 (z / 10)).length := by
      rw [hdef, List.length_cons] at hk; omega
    have hshift : digit z (k + 1) = digit (z / 10) k := by
      simp [digit, pow_succ', Nat.div_div_eq_div_mul]
    rw [hshift, ih hlt']
    simp only [hdef, List.getElem_cons_succ]

private theorem digit_eq_getElem_D {z k : ℕ} (hk : k < (D z).length) :
    digit z k = (D z)[(D z).length - 1 - k]'(by omega) := by
  have hk' : k < (Nat.digits 10 z).length := by simpa [D] using hk
  rw [digit_eq_getElem_digits hk']
  unfold D
  rw [List.getElem_reverse]
  congr 1
  simp [List.length_reverse]
  omega

private theorem leading_digit_ne_zero {z : ℕ} (hz : 0 < z) :
    digit z ((D z).length - 1) ≠ 0 := by
  obtain ⟨d, u, hd, hnz⟩ := starts hz
  have hlen : 0 < (D z).length := by rw [hd, List.length_cons]; omega
  rw [digit_eq_getElem_D (by omega : (D z).length - 1 < (D z).length)]
  simp [hd, hnz]

private theorem maxZeroRun_add_le_aux {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hlen : (D y).length ≤ (D x).length) :
    maxZeroRun (D (x + y)) ≤ maxZeroRun (D x) + carries x y := by
  rw [maxZeroRun_le_iff]
  intro t ⟨u, v, huv⟩
  by_cases ht0 : t = 0
  · subst ht0; omega
  have hu_ne : u ≠ [] := by
    intro hnil
    subst hnil
    obtain ⟨d, s, hd, hnz⟩ := starts (show 0 < x + y by omega)
    rw [← huv, List.nil_append] at hd
    cases t with
    | zero => exact ht0 rfl
    | succ t' =>
      rw [List.replicate_succ, List.cons_append] at hd
      exact hnz (List.cons.inj hd).1.symm
  have hu_pos : 1 ≤ u.length := List.length_pos_iff.mpr hu_ne
  let M := (D (x + y)).length
  have hM_len : M = u.length + t + v.length := by
    have := congrArg List.length huv
    simp only [List.length_append, List.length_replicate] at this
    change (D (x + y)).length = _
    omega
  have hxy_lt : x + y < 10 ^ M := by
    simpa only [M, D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) (x + y)).mp le_rfl
  let p := v.length
  have hpt_lt : p + t < M := by omega
  -- Every position `k ∈ [p, p + t)` has `digit (x + y) k = 0`.
  have hzero_xy : ∀ k, p ≤ k → k < p + t → digit (x + y) k = 0 := by
    intro k hlo hhi
    rw [digit_eq_getElem_D (by omega : k < (D (x + y)).length)]
    have hidx_eq : (D (x + y)).length - 1 - k = u.length + (p + t - 1 - k) := by
      change M - 1 - k = _; omega
    have hidx_lt : u.length + (p + t - 1 - k) < (u ++ List.replicate t 0 ++ v).length := by
      simp [List.length_append, List.length_replicate]; omega
    have hget : (D (x + y))[(D (x + y)).length - 1 - k]'(by omega) =
        (u ++ List.replicate t 0 ++ v)[u.length + (p + t - 1 - k)]'hidx_lt := by
      congr 1; exact huv.symm
    rw [hget, List.getElem_append_left (by simp [List.length_replicate]; omega),
      List.getElem_append_right (by omega : u.length ≤ u.length + (p + t - 1 - k)),
      List.getElem_replicate]
  let I := Finset.Ico p (p + t)
  let I0 := I.filter (fun k => carryAt x y (k + 1) = 0)
  let I1 := I.filter (fun k => carryAt x y (k + 1) ≠ 0)
  have hI_part : I0.card + I1.card = t := by
    have hdisj : Disjoint I0 I1 := by
      rw [Finset.disjoint_left]; intro k h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : I0 ∪ I1 = I := by
      ext k; simp only [Finset.mem_union, I0, I1, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hc : carryAt x y (k + 1) = 0 <;>
          [exact Or.inl ⟨h, hc⟩; exact Or.inr ⟨h, hc⟩]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp [I]
  have hI1_le : I1.card ≤ carries x y := by
    rw [← sum_carryAt_eq_carries hxy_lt]
    have hsub : I1 ⊆ Finset.range M := by
      intro k hk
      have hmem := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
      exact Finset.mem_range.mpr (by omega)
    calc
      I1.card = ∑ _k ∈ I1, 1 := by simp
      _ ≤ ∑ k ∈ I1, carryAt x y (k + 1) := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        have hnz := (Finset.mem_filter.mp hk).2
        omega
      _ ≤ ∑ k ∈ Finset.range M, carryAt x y (k + 1) :=
        Finset.sum_le_sum_of_subset hsub
  by_cases hI0_empty : I0 = ∅
  · rw [hI0_empty, Finset.card_empty, Nat.zero_add] at hI_part
    omega
  · have hI0_ne : I0.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI0_empty
    let kmax := I0.max' hI0_ne
    have hkmax_mem := Finset.mem_filter.mp (Finset.max'_mem I0 hI0_ne)
    have hkmax_Ico := Finset.mem_Ico.mp hkmax_mem.1
    have hkmax_c : carryAt x y (kmax + 1) = 0 := hkmax_mem.2
    -- Downward propagation: every `k ∈ [p, kmax]` has `carryAt x y (k+1) = 0` and `digit x k = 0`.
    have hdown : ∀ j : ℕ, j ≤ kmax - p →
        carryAt x y (kmax - j + 1) = 0 ∧ digit x (kmax - j) = 0 := by
      intro j
      induction j with
      | zero =>
        intro _
        have hstep := digit_add_carryAt x y kmax
        have hz := hzero_xy kmax hkmax_Ico.1 hkmax_Ico.2
        simp only [Nat.sub_zero]
        exact ⟨hkmax_c, by omega⟩
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hstep_prev := digit_add_carryAt x y (kmax - j)
        have hz_prev := hzero_xy (kmax - j) (by omega) (by omega)
        have hc_prev : carryAt x y (kmax - j) = 0 := by omega
        have heq_sub : kmax - (j + 1) + 1 = kmax - j := by omega
        rw [heq_sub]
        have hstep := digit_add_carryAt x y (kmax - (j + 1))
        have hz := hzero_xy (kmax - (j + 1)) (by omega) (by omega)
        rw [heq_sub] at hstep
        exact ⟨hc_prev, by omega⟩
    let s := kmax + 1 - p
    have hI0_le_s : I0.card ≤ s := by
      have hsub : I0 ⊆ Finset.Ico p (kmax + 1) := by
        intro k hk
        have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
        have h2 := Finset.le_max' I0 k hk
        exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
      exact (Finset.card_le_card hsub).trans (by simp [s])
    have hs_pos : 1 ≤ s := by omega
    have hzero_x : ∀ k, p ≤ k → k < p + s → digit x k = 0 := by
      intro k hlo hhi
      have h := (hdown (kmax - k) (by omega)).2
      rwa [show kmax - (kmax - k) = k by omega] at h
    -- Show `p + s ≤ (D x).length`: since `M ≤ (D x).length + 1`, `kmax ≤ (D x).length - 1`,
    -- and `digit x ((D x).length - 1) ≠ 0` rules out equality.
    have hM_le : M ≤ (D x).length + 1 := by
      have h := len_add_le_max_succ x y
      have hmax : max (D x).length (D y).length = (D x).length := max_eq_left hlen
      change (D (x + y)).length ≤ (D x).length + 1
      omega
    have hkmax_lt_Dx : kmax < (D x).length := by
      have hle_last : kmax ≤ (D x).length - 1 := by omega
      have hne_last : kmax ≠ (D x).length - 1 := by
        intro heq
        have hz0 := hzero_x kmax (by omega) (by omega)
        rw [heq] at hz0
        exact leading_digit_ne_zero hx hz0
      have hDx_pos : 1 ≤ (D x).length := by
        obtain ⟨d, u', hd, _⟩ := starts hx
        rw [hd, List.length_cons]; omega
      omega
    have hps_le : p + s ≤ (D x).length := by omega
    -- Extract `List.replicate s 0 <:+: D x`.
    let a0 := (D x).length - (p + s)
    let mid := ((D x).drop a0).take s
    have hmid_len : mid.length = s := by
      simp [mid, List.length_take, List.length_drop]; omega
    have hmid_zero : ∀ c ∈ mid, c = 0 := by
      intro c hc
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
      have hidx_s : idx < s := by omega
      have hpos_lt : a0 + idx < (D x).length := by omega
      have hget : mid[idx]'hidx = (D x)[a0 + idx]'hpos_lt := by
        simp [mid, List.getElem_take, List.getElem_drop]
      rw [hget]
      let k := (D x).length - 1 - (a0 + idx)
      have hk_range : p ≤ k ∧ k < p + s := by omega
      have hk_lt : k < (D x).length := by omega
      have hd := digit_eq_getElem_D (z := x) hk_lt
      have hidx_eq : (D x).length - 1 - k = a0 + idx := by omega
      have h0 := hzero_x k hk_range.1 hk_range.2
      rw [hd] at h0
      simpa [hidx_eq] using h0
    have hmid_rep : mid = List.replicate s 0 := by
      have h := list_eq_rep_zero hmid_zero
      rwa [hmid_len] at h
    have hinf_x : List.replicate s 0 <:+: D x := by
      refine ⟨(D x).take a0, ((D x).drop a0).drop s, ?_⟩
      rw [← hmid_rep, List.append_assoc, List.take_append_drop, List.take_append_drop]
    have hs_le : s ≤ maxZeroRun (D x) := le_maxZeroRun_of_infix hinf_x
    omega

/-- **Universal base-10 zero-run carry law**: for ALL positive integers `x, y > 0`,
`maxZeroRun (D (x + y)) ≤ max (maxZeroRun (D x)) (maxZeroRun (D y)) + carries x y`. -/
theorem maxZeroRun_add_le {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    maxZeroRun (D (x + y)) ≤ max (maxZeroRun (D x)) (maxZeroRun (D y)) + carries x y := by
  rcases le_total (D y).length (D x).length with hle | hle
  · exact (maxZeroRun_add_le_aux hx hy hle).trans
      (Nat.add_le_add_right (le_max_left _ _) _)
  · have h := maxZeroRun_add_le_aux hy hx hle
    have hc : carries y x = carries x y := by
      unfold carries; rw [Nat.add_comm x y, Nat.add_comm (digitSum y)]
    rw [Nat.add_comm y x, hc] at h
    exact h.trans (Nat.add_le_add_right (le_max_right _ _) _)

/-! ### Unconditional polynomial ceilings on OEIS A301743 -/

/-- Running maximum zero-run over the first `n` adjacent sums `a i + a (i + 1)`. -/
noncomputable def sumZeroRun (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.range n).sup (fun i => maxZeroRun (D (a i + a (i + 1))))

theorem maxZeroRun_digitStr_le {g : ℕ → ℕ} (hpos : ∀ i, 0 < g i) (n : ℕ) :
    maxZeroRun (digitStr g n) ≤ (Finset.range n).sup (fun i => maxZeroRun (D (g i))) := by
  induction n with
  | zero => simp [digitStr, maxZeroRun_nil]
  | succ n ih =>
    rw [step g n, Finset.range_add_one, Finset.sup_insert]
    have hhead : ∀ d s, D (g n) = d :: s → d ≠ 0 := by
      intro d s hd
      obtain ⟨d0, u0, hd0, hnz⟩ := starts (hpos n)
      rw [hd0] at hd
      exact (List.cons.inj hd).1 ▸ hnz
    refine (maxZeroRun_append_of_head_ne_zero hhead).trans ?_
    rw [max_comm]
    exact max_le_max le_rfl ih

theorem term_zeroRun_le_sumZeroRun {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n : ℕ} (hn : 11 ≤ n) :
    maxZeroRun (D (a (n + 1))) ≤ sumZeroRun a n := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  obtain ⟨r, hlag, _, ⟨_, _, u, hu, _⟩, _⟩ := (actual_queue ha).1.2 n hn
  have hinf : D (a (n + 1)) <:+: digitStr (sums a) n :=
    ⟨digitStr a (n + 1), u, by
      have h1 : digitStr (sums a) n = digitStr a (n + 1) ++ D r := hlag
      have h2 : D r = D (a (n + 1)) ++ u := hu
      rw [h1, h2, List.append_assoc]⟩
  have hpos_sum : ∀ i, 0 < sums a i := fun i => Nat.add_pos_left (hv.1 i) _
  exact (maxZeroRun_mono hinf).trans (maxZeroRun_digitStr_le hpos_sum n)

private theorem maxZeroRun_le_two_of_no_rep3 {l : List ℕ}
    (h : ¬ List.replicate 3 0 <:+: l) : maxZeroRun l ≤ 2 := by
  rw [maxZeroRun_le_iff]
  intro t ⟨a, b, hab⟩
  by_contra! ht3
  apply h
  refine ⟨a, List.replicate (t - 3) 0 ++ b, ?_⟩
  rw [← List.append_assoc, List.append_assoc a, ← List.replicate_add,
    Nat.add_sub_of_le (by omega : 3 ≤ t)]
  exact hab

theorem seed_zeroRun_le_two {a : ℕ → ℕ} (ha : IsLexEarliest a) {i : ℕ} (hi : i ≤ 11) :
    maxZeroRun (D (a i)) ≤ 2 := by
  have hseed := (actual_queue ha).1.1 i hi
  rw [hseed]
  interval_cases i <;> exact maxZeroRun_le_two_of_no_rep3 (by decide)

theorem sumZeroRun_at_11_le_two {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    sumZeroRun a 11 ≤ 2 := by
  unfold sumZeroRun
  rw [Finset.sup_le_iff]
  intro i hi
  have hi11 : i < 11 := Finset.mem_range.mp hi
  have hseed := (actual_queue ha).1.1
  rw [hseed i (by omega), hseed (i + 1) (by omega)]
  interval_cases i <;> exact maxZeroRun_le_two_of_no_rep3 (by decide)

/-- Exact single-step carry telescoping for `sumZeroRun` on A301743:
for every `n ≥ 11`, `sumZeroRun a (n + 1) ≤ max (sumZeroRun a n) 2 + carries (a n) (a (n + 1))`. -/
theorem sumZeroRun_step {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ} (hn : 11 ≤ n) :
    sumZeroRun a (n + 1) ≤ max (sumZeroRun a n) 2 + carries (a n) (a (n + 1)) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  unfold sumZeroRun
  rw [Finset.range_add_one, Finset.sup_insert, max_le_iff]
  refine ⟨?_, (le_max_left _ _).trans (Nat.le_add_right _ _)⟩
  have hadd := maxZeroRun_add_le (hv.1 n) (hv.1 (n + 1))
  have han : maxZeroRun (D (a n)) ≤ max (sumZeroRun a n) 2 := by
    by_cases h11 : n = 11
    · subst h11; exact (seed_zeroRun_le_two ha le_rfl).trans (le_max_right _ _)
    · have hprev := term_zeroRun_le_sumZeroRun ha (n := n - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hprev
      have hmono : sumZeroRun a (n - 1) ≤ sumZeroRun a n :=
        Finset.sup_mono (Finset.range_mono (by omega))
      exact (hprev.trans hmono).trans (le_max_left _ _)
  have han1 : maxZeroRun (D (a (n + 1))) ≤ max (sumZeroRun a n) 2 :=
    (term_zeroRun_le_sumZeroRun ha hn).trans (le_max_left _ _)
  have hmax : max (maxZeroRun (D (a n))) (maxZeroRun (D (a (n + 1)))) ≤ max (sumZeroRun a n) 2 :=
    max_le han han1
  exact hadd.trans (Nat.add_le_add_right hmax _)

/-- Exact cumulative-carry ceiling on `sumZeroRun a n` for every `n ≥ 11`. -/
theorem sumZeroRun_le_carries {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ} (hn : 11 ≤ n) :
    sumZeroRun a n ≤ 2 + ∑ i ∈ Finset.Ico 11 n, carries (a i) (a (i + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simpa using sumZeroRun_at_11_le_two ha
  | succ k hk ih =>
    have hstep := sumZeroRun_step ha hk
    have hmax : max (sumZeroRun a k) 2 ≤ 2 + ∑ i ∈ Finset.Ico 11 k, carries (a i) (a (i + 1)) :=
      max_le ih (Nat.le_add_right 2 _)
    rw [Finset.sum_Ico_succ_top hk]
    omega

/-- Unconditional quadratic ceiling on the maximum contiguous zero-run in `D (a n)`
for EVERY `n : ℕ`: `2 * maxZeroRun (D (a n)) ≤ n * (n + 1) + 4`. -/
theorem term_zeroRun_le_quad {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    2 * maxZeroRun (D (a n)) ≤ n * (n + 1) + 4 := by
  by_cases hn : n ≤ 11
  · have h := seed_zeroRun_le_two ha hn
    omega
  · have h1 := term_zeroRun_le_sumZeroRun ha (n := n - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h1
    have h2 := sumZeroRun_le_carries ha (n := n - 1) (by omega)
    have hsub : ∑ i ∈ Finset.Ico 11 (n - 1), carries (a i) (a (i + 1)) ≤
        ∑ i ∈ Finset.range (n - 1), carries (a i) (a (i + 1)) := by
      rw [← Finset.sum_range_add_sum_Ico _ (show 11 ≤ n - 1 by omega)]
      omega
    have hq := queue_carries_le_quad ha (n := n - 1) (by omega)
    have hpoly : (n - 1 - 1) * (n - 1 + 2) ≤ n * (n + 1) := by
      have : n - 1 - 1 ≤ n := by omega
      have : n - 1 + 2 = n + 1 := by omega
      nlinarith
    omega

/-- Unconditional quadratic ceiling on the trailing-zero valuation `v10 (a n)`
for EVERY `n : ℕ`: `2 * v10 (a n) ≤ n * (n + 1) + 4`. -/
theorem term_v10_le_quad {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    2 * v10 (a n) ≤ n * (n + 1) + 4 := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have h1 := v10_le_maxZeroRun (hv.1 n)
  have h2 := term_zeroRun_le_quad ha n
  omega

/-- **Unconditional cubic decimal-length ceiling for OEIS A301743**:
for EVERY `n : ℕ`, `2 * (D (a n)).length ≤ (n + 1) * (n * (n + 1) + 6)`. -/
theorem term_len_le_cubic {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    2 * (D (a n)).length ≤ (n + 1) * (n * (n + 1) + 6) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have hhead : ∀ d s, D (a n) = d :: s → d ≠ 0 := by
    intro d s hd
    obtain ⟨d0, u0, hd0, hnz⟩ := starts (hv.1 n)
    rw [hd0] at hd
    exact (List.cons.inj hd).1 ▸ hnz
  have hlen := length_le_nz_mul_maxZeroRun_succ (D (a n)) hhead
  rw [← nz_eq_D] at hlen
  have hnz := greedy_nz_le_index_all ha n
  have hzr := term_zeroRun_le_quad ha n
  calc
    2 * (D (a n)).length ≤ 2 * (nz (a n) * (maxZeroRun (D (a n)) + 1)) :=
      Nat.mul_le_mul_left 2 hlen
    _ = nz (a n) * (2 * maxZeroRun (D (a n)) + 2) := by ring
    _ ≤ (n + 1) * (n * (n + 1) + 6) := Nat.mul_le_mul hnz (by omega)

/-- Unconditional `10^{O(n³)}` value ceiling on every term of OEIS A301743. -/
theorem term_lt_pow_cubic {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    a n < 10 ^ ((n + 1) * (n * (n + 1) + 6)) := by
  have h1 : a n < 10 ^ (D (a n)).length := by
    simpa only [D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) (a n)).mp le_rfl
  have h2 := term_len_le_cubic ha n
  exact h1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))

/-- Unconditional quartic ceiling on total digit-stream length `(digitStr a n).length`. -/
theorem digitStr_len_le_quartic {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    2 * (digitStr a n).length ≤ n * ((n + 1) * (n * (n + 1) + 6)) := by
  rw [digitStr_length_eq_sum, Finset.mul_sum]
  calc
    ∑ i ∈ Finset.range n, 2 * (D (a i)).length
        ≤ ∑ _i ∈ Finset.range n, (n + 1) * (n * (n + 1) + 6) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hin : i ≤ n := (Finset.mem_range.mp hi).le
          exact (term_len_le_cubic ha i).trans (Nat.mul_le_mul (by omega) (by nlinarith))
    _ = n * ((n + 1) * (n * (n + 1) + 6)) := by simp

/-- Unconditional quartic ceiling on the pending queue remainder length `(D r).length`
for every `n ≥ 11` with `Lag a (n + 1) r`. -/
theorem queue_len_le_quartic {a : ℕ → ℕ} (ha : IsLexEarliest a) {n r : ℕ}
    (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    2 * (D r).length ≤ n * ((n + 2) * ((n + 1) * (n + 2) + 6) + 2) := by
  have htel := queue_length_telescoping ha hn lag
  have hsum : 2 * ∑ i ∈ Finset.range n,
      ((D (a i + a (i + 1))).length - (D (a (i + 1))).length) ≤
      n * ((n + 2) * ((n + 1) * (n + 2) + 6) + 2) := by
    rw [Finset.mul_sum]
    calc
      ∑ i ∈ Finset.range n, 2 * ((D (a i + a (i + 1))).length - (D (a (i + 1))).length)
          ≤ ∑ _i ∈ Finset.range n, ((n + 2) * ((n + 1) * (n + 2) + 6) + 2) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hin : i < n := Finset.mem_range.mp hi
            have hadd := len_add_le_max_succ (a i) (a (i + 1))
            have h1 := term_len_le_cubic ha i
            have h2 := term_len_le_cubic ha (i + 1)
            have hm1 : (i + 1) * (i * (i + 1) + 6) ≤ (n + 2) * ((n + 1) * (n + 2) + 6) :=
              Nat.mul_le_mul (by omega) (by nlinarith)
            have hm2 : (i + 1 + 1) * ((i + 1) * (i + 1 + 1) + 6) ≤
                (n + 2) * ((n + 1) * (n + 2) + 6) :=
              Nat.mul_le_mul (by omega) (by nlinarith)
            omega
      _ = n * ((n + 2) * ((n + 1) * (n + 2) + 6) + 2) := by simp
  omega

end Sum301.PolyLength
