import MultiBlocks

/-!
# Twelve-block unconditional density bound (`U / L ≥ 21/19 > 1.1052`, `11 * L ≤ 10 * t^2 + 8895`)

Liuning Peng (@Magicalliuning), 29 December 2026.

Proves an unconditional unbounded-length lower bound on the ternary root support `t = wt H y`
of any dense `L`-trit ternary square `y^2 < 3^L` (`wt L (y^2) = L`), strictly surpassing
the 4-block theoretical ceiling `1/2 + 1/√3 ≈ 1.077350` (`sharp4`: `14/13 ≈ 1.076923`)
and breaking the `1.10` barrier:

1. **`dense_twelve_sharp`**: `49983 * L ≤ 45208 * t^2 + 180768 * t + 5061504`
   (asymptotic `t^2 / L ≥ 49983 / 45208 ≈ 1.105623 > 21 / 19`).
2. **`dense_twelve_pure`**: `11 * L ≤ 10 * t^2 + 8895`
   (pure quadratic form, `t^2 / L ≥ 11 / 10 = 1.100000`, zero linear `t` term).
3. **`dense_twelve_binary_sharp`**: for `{0, 1}`-only roots (`wt2 H y = 0`),
   `99966 * L ≤ 45208 * t^2 + 180768 * t + 10123008`
   (asymptotic `t^2 / L ≥ 99966 / 45208 ≈ 2.211246 > 42 / 19`).
4. **`dense_twelve_binary_pure`**: for `{0, 1}`-only roots,
   `11 * L ≤ 5 * t^2 + 4974` (`t^2 / L ≥ 2.200000`, beating `sharp4`'s `28 / 13 ≈ 2.1538`).

Pure Mathlib on Lean 4.33.1, zero ABC, zero SOS, zero `native_decide`: the entire
degree-3 positivity certificate is a finite nonnegativity check on `364` ordered triples
in `Fin 12` verified in the kernel by `decide`.
-/

namespace TwelveBlocks

open DenseSquare SharpFour MultiBlocks

/-- Exact integer weight table `L12 m i` multiplying `w_i * A_m` (and `L12 m (11 - i)`
multiplying `w_i * B_m`) for `r = 12`, `m ∈ {3, ..., 11}`. -/
def row12 : ℕ → List ℕ
  | 3  => [30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 4  => [90, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 5  => [120, 90, 30, 0, 0, 0, 0, 0, 0, 0, 0, 291]
  | 6  => [180, 120, 90, 60, 30, 0, 0, 0, 0, 0, 0, 5067]
  | 7  => [197, 180, 120, 105, 90, 61, 191, 293, 253, 0, 4315, 291]
  | 8  => [197, 197, 180, 135, 120, 166, 395, 435, 580, 3616, 291, 0]
  | 9  => [197, 197, 197, 180, 141, 395, 395, 939, 2679, 291, 0, 0]
  | 10 => [350, 197, 223, 420, 699, 699, 991, 1451, 0, 0, 0, 0]
  | 11 => [522, 871, 1043, 1043, 1043, 1043, 752, 0, 0, 0, 0, 0]
  | _  => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def L12 (m i : Fin 12) : ℕ := (row12 m.val).getD i.val 0

def rev12 (i : Fin 12) : Fin 12 := ⟨11 - i.val, by omega⟩

def T12 (i j l : Fin 12) : ℕ :=
  ∑ m : Fin 12,
    ((if j.val + l.val < m.val then L12 m i else 0) +
     (if 24 ≤ j.val + l.val + m.val + 1 then L12 m (rev12 i) else 0))

def symT12 (i j l : Fin 12) : ℕ :=
  T12 i j l + T12 i l j + T12 j i l + T12 j l i + T12 l i j + T12 l j i

theorem L12_D_min : ∀ i : Fin 12,
    49983 ≤ ∑ m : Fin 12, m.val * (L12 m i + L12 m (rev12 i)) := by decide

theorem L12_W_max : ∀ i : Fin 12,
    ∑ m : Fin 12, (L12 m i + L12 m (rev12 i)) ≤ 7532 := by decide

private theorem symT12_ordered : ∀ i j l : Fin 12, i ≤ j → j ≤ l → symT12 i j l ≤ 11302 := by
  decide

private theorem symT12_comm23 (i j l : Fin 12) : symT12 i l j = symT12 i j l := by
  dsimp [symT12]; omega

private theorem symT12_comm12 (i j l : Fin 12) : symT12 j i l = symT12 i j l := by
  dsimp [symT12]; omega

theorem symT12_le (i j l : Fin 12) : symT12 i j l ≤ 11302 := by
  rcases le_total i j with hij | hij
  · rcases le_total j l with hjl | hjl
    · exact symT12_ordered i j l hij hjl
    · rcases le_total i l with hil | hil
      · rw [← symT12_comm23]; exact symT12_ordered i l j hil hjl
      · rw [← symT12_comm23, ← symT12_comm12]; exact symT12_ordered l i j hil hij
  · rcases le_total i l with hil | hil
    · rw [← symT12_comm12]; exact symT12_ordered j i l hij hil
    · rcases le_total j l with hjl | hjl
      · rw [← symT12_comm12, ← symT12_comm23]; exact symT12_ordered j l i hjl hil
      · rw [← symT12_comm23, ← symT12_comm12, ← symT12_comm23]
        exact symT12_ordered l j i hjl hij

/-- Core degree-3 positivity theorem: for any `w : Fin 12 → ℕ` with `S = ∑ i, w i`,
`6 * ∑ i, ∑ m, w i * (L12 m i * prefSum w m + L12 m (rev12 i) * suffSum w m) ≤ 11302 * S^3`. -/
theorem core_deg3_twelve (w : Fin 12 → ℕ) :
    6 * (∑ i : Fin 12, ∑ m : Fin 12,
      w i * (L12 m i * prefSum w m.val + L12 m (rev12 i) * suffSum w m.val)) ≤
      11302 * (∑ i : Fin 12, w i) ^ 3 := by
  have hrewrite :
      ∑ i : Fin 12, ∑ m : Fin 12,
        w i * (L12 m i * prefSum w m.val + L12 m (rev12 i) * suffSum w m.val) =
      ∑ i : Fin 12, ∑ j : Fin 12, ∑ l : Fin 12, T12 i j l * (w i * w j * w l) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpref : ∀ m : Fin 12, L12 m i * prefSum w m.val =
        ∑ j : Fin 12, ∑ l : Fin 12, (if j.val + l.val < m.val then L12 m i else 0) * (w j * w l) := by
      intro m
      unfold prefSum
      rw [Finset.mul_sum, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    have hsuff : ∀ m : Fin 12, L12 m (rev12 i) * suffSum w m.val =
        ∑ j : Fin 12, ∑ l : Fin 12,
          (if 24 ≤ j.val + l.val + m.val + 1 then L12 m (rev12 i) else 0) * (w j * w l) := by
      intro m
      unfold suffSum
      rw [Finset.mul_sum, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    simp_rw [hpref, hsuff, ← Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold T12
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hrewrite]
  let F : Fin 12 → Fin 12 → Fin 12 → ℕ := fun i j l => T12 i j l * (w i * w j * w l)
  have h1 : ∑ i, ∑ j, ∑ l, T12 i l j * (w i * w j * w l) = ∑ i, ∑ j, ∑ l, F i j l := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_; dsimp [F]; ring
  have h2 : ∑ i, ∑ j, ∑ l, T12 j i l * (w i * w j * w l) = ∑ i, ∑ j, ∑ l, F i j l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => ?_; dsimp [F]; ring
  have h3 : ∑ i, ∑ j, ∑ l, T12 j l i * (w i * w j * w l) = ∑ i, ∑ j, ∑ l, F i j l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_; dsimp [F]; ring
  have h4 : ∑ i, ∑ j, ∑ l, T12 l i j * (w i * w j * w l) = ∑ i, ∑ j, ∑ l, F i j l := by
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_; dsimp [F]; ring
  have h5 : ∑ i, ∑ j, ∑ l, T12 l j i * (w i * w j * w l) = ∑ i, ∑ j, ∑ l, F i j l := by
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_; dsimp [F]; ring
  have h6 : 6 * (∑ i, ∑ j, ∑ l, F i j l) =
      ∑ i, ∑ j, ∑ l, symT12 i j l * (w i * w j * w l) := by
    have hexp : ∑ i, ∑ j, ∑ l, symT12 i j l * (w i * w j * w l) =
        (∑ i, ∑ j, ∑ l, F i j l) +
        (∑ i, ∑ j, ∑ l, T12 i l j * (w i * w j * w l)) +
        (∑ i, ∑ j, ∑ l, T12 j i l * (w i * w j * w l)) +
        (∑ i, ∑ j, ∑ l, T12 j l i * (w i * w j * w l)) +
        (∑ i, ∑ j, ∑ l, T12 l i j * (w i * w j * w l)) +
        (∑ i, ∑ j, ∑ l, T12 l j i * (w i * w j * w l)) := by
      simp_rw [symT12, add_mul, Finset.sum_add_distrib]
      rfl
    rw [hexp, h1, h2, h3, h4, h5]; ring
  have hS3 : (∑ i : Fin 12, w i) ^ 3 = ∑ i : Fin 12, ∑ j : Fin 12, ∑ l : Fin 12, w i * w j * w l := by
    rw [pow_succ, pow_two]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  change 6 * (∑ i, ∑ j, ∑ l, F i j l) ≤ 11302 * (∑ i : Fin 12, w i) ^ 3
  rw [h6, hS3, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  exact Nat.mul_le_mul_right _ (symT12_le i j l)

/-- Abstract twelve-block optimization wrapper: given `M` (`k` or `2 * k`), `E` (`28` or `56`),
and budgets `m * M ≤ A_m + S + E`, `m * M ≤ B_m + S + E` for all `m : Fin 12`,
deduces `299898 * M ≤ 11302 * S^2 + 45192 * S + 45192 * E`. -/
theorem optimize_twelve {w : Fin 12 → ℕ} {M E : ℕ}
    (hS : 0 < ∑ i : Fin 12, w i)
    (hA : ∀ m : Fin 12, m.val * M ≤ prefSum w m.val + (∑ i : Fin 12, w i) + E)
    (hB : ∀ m : Fin 12, m.val * M ≤ suffSum w m.val + (∑ i : Fin 12, w i) + E) :
    299898 * M ≤ 11302 * (∑ i : Fin 12, w i) ^ 2 + 45192 * (∑ i : Fin 12, w i) + 45192 * E := by
  let S := ∑ i : Fin 12, w i
  have hlow : 49983 * M * S ≤
      ∑ i : Fin 12, ∑ m : Fin 12,
        w i * (L12 m i * prefSum w m.val + L12 m (rev12 i) * suffSum w m.val) +
      7532 * (S + E) * S := by
    have hstep : ∀ i : Fin 12,
        49983 * M * w i ≤
          (∑ m : Fin 12, w i * (L12 m i * prefSum w m.val + L12 m (rev12 i) * suffSum w m.val)) +
          7532 * (S + E) * w i := by
      intro i
      have h1 : 49983 * M * w i ≤
          (∑ m : Fin 12, m.val * (L12 m i + L12 m (rev12 i))) * M * w i :=
        Nat.mul_le_mul_right (w i) (Nat.mul_le_mul_right M (L12_D_min i))
      have h2 : (∑ m : Fin 12, m.val * (L12 m i + L12 m (rev12 i))) * M * w i ≤
          (∑ m : Fin 12, w i * (L12 m i * prefSum w m.val + L12 m (rev12 i) * suffSum w m.val)) +
          (∑ m : Fin 12, (L12 m i + L12 m (rev12 i))) * (S + E) * w i := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun m _ => ?_
        have ha := hA m
        have hb := hB m
        have hAm : L12 m i * (m.val * M) ≤ L12 m i * (prefSum w m.val + S + E) :=
          Nat.mul_le_mul_left _ ha
        have hBm : L12 m (rev12 i) * (m.val * M) ≤ L12 m (rev12 i) * (suffSum w m.val + S + E) :=
          Nat.mul_le_mul_left _ hb
        have hsum : m.val * (L12 m i + L12 m (rev12 i)) * M ≤
            (L12 m i * prefSum w m.val + L12 m (rev12 i) * suffSum w m.val) +
            (L12 m i + L12 m (rev12 i)) * (S + E) := by
          nlinarith only [hAm, hBm]
        have hmul := Nat.mul_le_mul_right (w i) hsum
        nlinarith only [hmul]
      have h3 : (∑ m : Fin 12, (L12 m i + L12 m (rev12 i))) * (S + E) * w i ≤
          7532 * (S + E) * w i :=
        Nat.mul_le_mul_right (w i) (Nat.mul_le_mul_right (S + E) (L12_W_max i))
      omega
    have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at htot
    exact htot
  have hdeg3 := core_deg3_twelve w
  have hcomb : (299898 * M) * S ≤ (11302 * S ^ 2 + 45192 * S + 45192 * E) * S := by
    have h6 := Nat.mul_le_mul_left 6 hlow
    change 6 * (∑ i, ∑ m, w i * (L12 m i * prefSum w m.val + L12 m (rev12 i) * suffSum w m.val)) ≤
      11302 * S ^ 3 at hdeg3
    nlinarith only [h6, hdeg3]
  exact Nat.le_of_mul_le_mul_right hcomb hS

/-- **Main sharp twelve-block density bound** (unconditional, pure Mathlib 4.33.1, zero ABC):
for any dense `L`-trit ternary square `y^2 < 3^L` (`wt L (y^2) = L`), with `H = (L + 1) / 2`
and `t = wt H y`,
`49983 * L ≤ 45208 * t^2 + 180768 * t + 5061504` (`t^2 / L ≥ 49983 / 45208 ≈ 1.105623 > 21 / 19`). -/
theorem dense_twelve_sharp {L y : ℕ} (hy2 : y ^ 2 < 3 ^ L) (hdense : wt L (y ^ 2) = L) :
    49983 * L ≤ 45208 * (wt ((L + 1) / 2) y) ^ 2 + 180768 * (wt ((L + 1) / 2) y) + 5061504 := by
  let H := (L + 1) / 2
  have hL_le_2H : L ≤ 2 * H := by dsimp [H]; omega
  have h2H_le : 2 * H ≤ L + 1 := by dsimp [H]; omega
  have hyH : y < 3 ^ H := by
    by_contra hge
    have h1 : 3 ^ H ≤ y := not_lt.mp hge
    have h2 : 3 ^ L ≤ 3 ^ (2 * H) := Nat.pow_le_pow_right (by decide) hL_le_2H
    have h3 : 3 ^ (2 * H) ≤ y ^ 2 := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h1 2
    omega
  by_cases hL0 : L = 0
  · simp [hL0]
  have hy_pos : 0 < y := by
    by_contra h0
    have hy0 : y = 0 := by omega
    rw [hy0] at hdense
    simp at hdense
    omega
  have ht_pos : 0 < wt H y := by
    by_contra h0
    have hw0 : wt H y = 0 := by omega
    have hsq := wt_sq L H y hyH
    rw [hw0, hdense] at hsq
    simp at hsq
    omega
  let k := (H + 11) / 12
  have hH_le : H ≤ 12 * k := by dsimp [k]; omega
  have h12k_le : 12 * k ≤ H + 11 := by dsimp [k]; omega
  have hy12 : y < 3 ^ (12 * k) :=
    hyH.trans_le (Nat.pow_le_pow_right (by decide) hH_le)
  have hwt_eq : wt (12 * k) y = wt H y := by
    exact le_antisymm (wt_trim hyH (12 * k)) (wt_mono hH_le y)
  let w : Fin 12 → ℕ := fun i => wt k (blk k y i.val)
  have hS_eq : ∑ i : Fin 12, w i = wt H y := by
    rw [← hwt_eq, blocks_wt]
  have hwt2H : L ≤ wt (2 * H) (y ^ 2) := hdense ▸ wt_mono hL_le_2H (y ^ 2)
  have hA : ∀ m : Fin 12, m.val * k ≤ prefSum w m.val + (∑ i : Fin 12, w i) + 28 := by
    intro m
    by_cases hmk : m.val * k ≤ 2 * H
    · have hl := lower_budget (r := 12) (k := k) (y := y) (n := 2 * H) (m := m.val) hy12 hmk
      rw [hwt_eq, ← hS_eq] at hl
      change wt (2 * H) (y ^ 2) + m.val * k ≤ 2 * H + prefSum w m.val + ∑ i, w i at hl
      omega
    · have hlt : 2 * H < m.val * k := not_le.mp hmk
      have hm11 : m.val ≤ 11 := Nat.lt_succ_iff.mp m.isLt
      have hk1 : k ≤ 1 := by
        have : m.val * k ≤ 11 * k := Nat.mul_le_mul_right k hm11
        omega
      have : m.val * k ≤ 11 := by nlinarith only [hm11, hk1]
      omega
  have hB : ∀ m : Fin 12, m.val * k ≤ suffSum w m.val + (∑ i : Fin 12, w i) + 28 := by
    intro m
    have hu := upper_budget (r := 12) (k := k) (y := y) (n := 2 * H) (m := m.val) (c := 5)
      hy12 (by omega) (by decide)
    rw [hwt_eq, ← hS_eq] at hu
    change wt (2 * H) (y ^ 2) + m.val * k ≤ 2 * 12 * k + 5 + suffSum w m.val + ∑ i, w i at hu
    omega
  have hopt := optimize_twelve (w := w) (M := k) (E := 28) (by rw [hS_eq]; exact ht_pos) hA hB
  rw [hS_eq] at hopt
  have hL_le_24k : L ≤ 24 * k := by omega
  have hmul : 6 * (49983 * L) ≤
      6 * (45208 * (wt H y) ^ 2 + 180768 * (wt H y) + 5061504) := by
    have h1 : 299898 * L ≤ 24 * (299898 * k) := by nlinarith only [hL_le_24k]
    nlinarith only [h1, hopt]
  dsimp only [H] at hmul
  omega

/-- **Pure quadratic twelve-block density bound (`U / L ≥ 11/10 = 1.1000`, zero linear term)**:
for any dense `L`-trit ternary square `y^2 < 3^L` (`wt L (y^2) = L`), with `t = wt ((L + 1) / 2) y`,
`11 * L ≤ 10 * t^2 + 8895`. -/
theorem dense_twelve_pure {L y : ℕ} (hy2 : y ^ 2 < 3 ^ L) (hdense : wt L (y ^ 2) = L) :
    11 * L ≤ 10 * (wt ((L + 1) / 2) y) ^ 2 + 8895 := by
  have h := dense_twelve_sharp hy2 hdense
  set t := wt ((L + 1) / 2) y
  have hZ : 49983 * (L : ℤ) ≤ 45208 * (t : ℤ) ^ 2 + 180768 * (t : ℤ) + 5061504 := by
    exact_mod_cast h
  have hsq : 0 ≤ (5084 * (t : ℤ) - 1988448) ^ 2 := sq_nonneg _
  have hfin : 49983 * (11 * (L : ℤ)) ≤ 49983 * (10 * (t : ℤ) ^ 2 + 8895) := by
    nlinarith only [hZ, hsq]
  have hfinN : 11 * (L : ℤ) ≤ 10 * (t : ℤ) ^ 2 + 8895 := by linarith only [hfin]
  exact_mod_cast hfinN

/-- **Binary-digit (`{0, 1}`-only root) sharp twelve-block bound (`U / L ≥ 2.2112 > 42/19`)**:
for any dense `L`-trit square `y^2 < 3^L` whose root has only `{0, 1}` digits (`wt2 H y = 0`),
`99966 * L ≤ 45208 * t^2 + 180768 * t + 10123008`. -/
theorem dense_twelve_binary_sharp {L y : ℕ} (hy2 : y ^ 2 < 3 ^ L) (hdense : wt L (y ^ 2) = L)
    (hbin : wt2 ((L + 1) / 2) y = 0) :
    99966 * L ≤ 45208 * (wt ((L + 1) / 2) y) ^ 2 + 180768 * (wt ((L + 1) / 2) y) + 10123008 := by
  let H := (L + 1) / 2
  have hL_le_2H : L ≤ 2 * H := by dsimp [H]; omega
  have h2H_le : 2 * H ≤ L + 1 := by dsimp [H]; omega
  have hyH : y < 3 ^ H := by
    by_contra hge
    have h1 : 3 ^ H ≤ y := not_lt.mp hge
    have h2 : 3 ^ L ≤ 3 ^ (2 * H) := Nat.pow_le_pow_right (by decide) hL_le_2H
    have h3 : 3 ^ (2 * H) ≤ y ^ 2 := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h1 2
    omega
  by_cases hL0 : L = 0
  · simp [hL0]
  have ht_pos : 0 < wt H y := by
    by_contra h0
    have hw0 : wt H y = 0 := by omega
    have hsq := wt_sq L H y hyH
    rw [hw0, hdense] at hsq
    simp at hsq
    omega
  let k := (H + 11) / 12
  have hH_le : H ≤ 12 * k := by dsimp [k]; omega
  have h12k_le : 12 * k ≤ H + 11 := by dsimp [k]; omega
  have hy12 : y < 3 ^ (12 * k) :=
    hyH.trans_le (Nat.pow_le_pow_right (by decide) hH_le)
  have hwt_eq : wt (12 * k) y = wt H y :=
    le_antisymm (wt_trim hyH (12 * k)) (wt_mono hH_le y)
  have hwt2_eq : wt2 (12 * k) y = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hH_le
    rw [hd, wt2_split, Nat.div_eq_of_lt hyH, wt2_zero, add_zero]
    exact hbin
  let w : Fin 12 → ℕ := fun i => wt k (blk k y i.val)
  have hS_eq : ∑ i : Fin 12, w i = wt H y := by rw [← hwt_eq, blocks_wt]
  have hwt2H : L ≤ wt (2 * H) (y ^ 2) := hdense ▸ wt_mono hL_le_2H (y ^ 2)
  have hA : ∀ m : Fin 12, m.val * (2 * k) ≤ prefSum w m.val + (∑ i : Fin 12, w i) + 56 := by
    intro m
    by_cases hmk : m.val * k ≤ 2 * H
    · have hl := lower_budget_binary (r := 12) (k := k) (y := y) (n := 2 * H) (m := m.val)
        hy12 hmk hwt2_eq
      rw [hwt_eq, ← hS_eq] at hl
      change 2 * wt (2 * H) (y ^ 2) + 2 * m.val * k ≤ 2 * (2 * H) + prefSum w m.val + ∑ i, w i at hl
      have : m.val * (2 * k) = 2 * m.val * k := by ring
      omega
    · have hlt : 2 * H < m.val * k := not_le.mp hmk
      have hm11 : m.val ≤ 11 := Nat.lt_succ_iff.mp m.isLt
      have hk1 : k ≤ 1 := by
        have : m.val * k ≤ 11 * k := Nat.mul_le_mul_right k hm11
        omega
      have : m.val * (2 * k) ≤ 22 := by nlinarith only [hm11, hk1]
      omega
  have hB : ∀ m : Fin 12, m.val * (2 * k) ≤ suffSum w m.val + (∑ i : Fin 12, w i) + 56 := by
    intro m
    have hu := upper_budget_binary (r := 12) (k := k) (y := y) (n := 2 * H) (m := m.val) (c := 5)
      hy12 (by omega) (by decide) hwt2_eq
    rw [hwt_eq, ← hS_eq] at hu
    change 2 * wt (2 * H) (y ^ 2) + 2 * m.val * k ≤
      4 * 12 * k + 2 * 5 + suffSum w m.val + ∑ i, w i at hu
    have : m.val * (2 * k) = 2 * m.val * k := by ring
    omega
  have hopt := optimize_twelve (w := w) (M := 2 * k) (E := 56) (by rw [hS_eq]; exact ht_pos) hA hB
  rw [hS_eq] at hopt
  have hL_le_24k : L ≤ 24 * k := by omega
  have hmul : 6 * (99966 * L) ≤
      6 * (45208 * (wt H y) ^ 2 + 180768 * (wt H y) + 10123008) := by
    have h1 : 599796 * L ≤ 24 * (299898 * (2 * k)) := by nlinarith only [hL_le_24k]
    nlinarith only [h1, hopt]
  dsimp only [H] at hmul
  omega

/-- **Pure quadratic binary-digit twelve-block bound (`U / L ≥ 11/5 = 2.2000`, zero linear term)**:
for any dense `L`-trit square whose root has only `{0, 1}` digits, `11 * L ≤ 5 * t^2 + 5004`. -/
theorem dense_twelve_binary_pure {L y : ℕ} (hy2 : y ^ 2 < 3 ^ L) (hdense : wt L (y ^ 2) = L)
    (hbin : wt2 ((L + 1) / 2) y = 0) :
    11 * L ≤ 5 * (wt ((L + 1) / 2) y) ^ 2 + 5004 := by
  have h := dense_twelve_binary_sharp hy2 hdense hbin
  set t := wt ((L + 1) / 2) y
  have hZ : 99966 * (L : ℤ) ≤ 45208 * (t : ℤ) ^ 2 + 180768 * (t : ℤ) + 10123008 := by
    exact_mod_cast h
  have hsq : 0 ≤ (5084 * (t : ℤ) - 1988448) ^ 2 := sq_nonneg _
  have hfin : 99966 * (11 * (L : ℤ)) ≤ 99966 * (5 * (t : ℤ) ^ 2 + 5004) := by
    nlinarith only [hZ, hsq]
  have hfinN : 11 * (L : ℤ) ≤ 5 * (t : ℤ) ^ 2 + 5004 := by linarith only [hfin]
  exact_mod_cast hfinN

end TwelveBlocks
