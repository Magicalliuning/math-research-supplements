import WickInequality

/-! Finite degree-(2,2) complex Wick functional and the Gaussian block
contraction identities for the fourth-moment bounds (a22886 `lem:gaussian`).
No measure theory is used: `expect2` is an exact finite 256-point average
over 4th-root coordinate phases and the 4-point radial mask
`{(1,1,1), (1,0,0), (0,1,0), (0,0,1)}`. -/
noncomputable section
open Matrix
open scoped ComplexConjugate Kronecker BigOperators
namespace Qutrit.Fourth
open Qutrit.Wick

abbrev Pair := T × T

def mon2 (x : C) (i : Pair) : ℂ := x i.1 * x i.2

def exp2 (k : T) (i : Pair) : ℕ :=
  (if i.1 = k then 1 else 0) + (if i.2 = k then 1 else 0)

theorem exp2_bound (k : T) (i : Pair) : exp2 k i ≤ 3 := by
  unfold exp2; split_ifs <;> omega

theorem mon2_twist (k : T) (z : ℂ) (x : C) (i : Pair) :
    mon2 (twist k z x) i = z ^ (exp2 k i) * mon2 x i := by
  unfold exp2 mon2 twist
  split_ifs <;> ring

def pairMon2 (i j : Pair) (x : C) : ℂ := conj (mon2 x i) * mon2 x j

theorem avg_mon2 (k : T) (i j : Pair) :
    avg k (pairMon2 i j) =
      if exp2 k i = exp2 k j then pairMon2 i j else 0 := by
  funext x
  have he := phase_cut _ _ (exp2_bound k i) (exp2_bound k j)
  simp only [avg, pairMon2, mon2_twist, map_mul, ite_apply, Pi.zero_apply]
  split_ifs at he ⊢ <;>
    linear_combination (conj (mon2 x i) * mon2 x j / 4) * he

def same2 (i j : Pair) : Prop :=
  exp2 0 i = exp2 0 j ∧ exp2 1 i = exp2 1 j ∧ exp2 2 i = exp2 2 j

instance (i j : Pair) : Decidable (same2 i j) := by unfold same2; infer_instance

theorem all_mon2 (i j : Pair) :
    allAvg (pairMon2 i j) = if same2 i j then pairMon2 i j else 0 := by
  unfold allAvg same2
  by_cases h2 : exp2 2 i = exp2 2 j
  · by_cases h1 : exp2 1 i = exp2 1 j <;> simp [avg_mon2, h2, h1]
  · simp [avg_mon2, h2]

def radial2 (f : C → ℂ) : ℂ :=
  f (mask 1 1 1) + f (mask 1 0 0) + f (mask 0 1 0) + f (mask 0 0 1)

def expect2 (f : C → ℂ) : ℂ := radial2 (allAvg f)

def shells2 (i : Pair) : ℕ := if i.1 = i.2 then 2 else 1

def wickCount2 (i j : Pair) : ℕ :=
  delta i.1 j.1 * delta i.2 j.2 + delta i.1 j.2 * delta i.2 j.1

theorem count2_iff : ∀ i j : Pair, wickCount2 i j = if same2 i j then shells2 i else 0 := by
  decide +kernel

def count2ByTuple (i j : Pair) : ℕ :=
  (if j = (i.1, i.2) then 1 else 0) + (if j = (i.2, i.1) then 1 else 0)

theorem count2_by_tuple : ∀ i j : Pair, wickCount2 i j = count2ByTuple i j := by
  decide +kernel

theorem radial2_mono (i : Pair) : radial2 (pairMon2 i i) = (shells2 i : ℂ) := by
  rcases i with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    norm_num [radial2, pairMon2, mon2, mask, shells2]

theorem mon2_expansion (x : C) (i : Pair) :
    mon2 x i = (x 0) ^ (exp2 0 i) * (x 1) ^ (exp2 1 i) * (x 2) ^ (exp2 2 i) := by
  rcases i with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [mon2, exp2] <;> ring_nf!

theorem wick_second (i j : Pair) : expect2 (pairMon2 i j) = (wickCount2 i j : ℂ) := by
  rw [expect2, all_mon2, count2_iff]
  split
  · rename_i h
    have hm : pairMon2 i j = pairMon2 i i := by
      funext x
      rw [pairMon2, pairMon2, mon2_expansion x i, mon2_expansion x j, h.1, h.2.1, h.2.2]
    rw [hm, radial2_mono]
  · simp [radial2]

def moment2 : (C → ℂ) →ₗ[ℂ] ℂ where
  toFun := expect2
  map_add' f g := by
    unfold expect2 allAvg
    rw [avg_add, avg_add, avg_add]
    simp only [radial2, Pi.add_apply]
    ring
  map_smul' r f := by
    unfold expect2 allAvg
    rw [avg_scale, avg_scale, avg_scale]
    simp only [radial2, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

theorem moment2_re_nonneg {f : C → ℂ} (h : ∀ x, 0 ≤ (f x).re) :
    0 ≤ (moment2 f).re := by
  have hstep (k : T) (g : C → ℂ) (hg : ∀ x, 0 ≤ (g x).re) (x : C) :
      0 ≤ (avg k g x).re := by
    simp only [avg, Complex.div_ofNat_re, Complex.add_re]
    exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (hg _) (hg _)) (hg _)) (hg _)) (by norm_num)
  let g := allAvg f
  have hg : ∀ x, 0 ≤ (g x).re := hstep 0 _ (hstep 1 _ (hstep 2 _ h))
  change 0 ≤ (radial2 g).re
  norm_num [radial2, Complex.add_re]
  exact add_nonneg (add_nonneg (add_nonneg (hg _) (hg _)) (hg _)) (hg _)

theorem moment2_re_mono {f g : C → ℂ} (h : ∀ x, (f x).re ≤ (g x).re) :
    (moment2 f).re ≤ (moment2 g).re := by
  have hs := moment2_re_nonneg (f := g - f) fun x => by
    simp only [Pi.sub_apply, Complex.sub_re]
    exact sub_nonneg.mpr (h x)
  rw [map_sub, Complex.sub_re] at hs
  linarith

theorem moment2_entry (a b c d : T) :
    moment2 (fun x => conj (x a) * x b * conj (x c) * x d) =
      (if b = a ∧ d = c then 1 else 0) + (if b = c ∧ d = a then 1 else 0) := by
  have he : (fun x : C => conj (x a) * x b * conj (x c) * x d) = pairMon2 (a, c) (b, d) := by
    funext x; simp [pairMon2, mon2, map_mul]; ring
  rw [he]
  change expect2 (pairMon2 (a, c) (b, d)) = _
  rw [wick_second, count2_by_tuple]
  simp [count2ByTuple, Prod.ext_iff]

theorem avg_conj (k : T) (f : C → ℂ) :
    avg k (fun x => f (star x)) = fun x => avg k f (star x) := by
  have htw (z : ℂ) (x : C) : twist k z (star x) = star (twist k (conj z) x) := by
    funext i
    simp only [twist, Pi.star_apply, Complex.star_def]
    split_ifs <;> simp
  funext x
  simp only [avg, htw, map_neg, map_one, Complex.conj_I, neg_neg]
  ring

theorem moment2_conj (f : C → ℂ) :
    moment2 (fun x => f (star x)) = moment2 f := by
  have hm (a b c : ℂ) : star (mask a b c) = mask (conj a) (conj b) (conj c) := by
    funext i; fin_cases i <;> simp [mask]
  change radial2 (allAvg (fun x => f (star x))) = radial2 (allAvg f)
  unfold allAvg
  rw [avg_conj, avg_conj, avg_conj]
  simp [radial2, hm]

theorem collapse2 {F : Pair → ℂ} (a c : T) :
    (∑ v : Pair, F v * (wickCount2 (a, c) v : ℂ)) = F (a, c) + F (c, a) := by
  simp_rw [count2_by_tuple]
  simp only [count2ByTuple, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem moment2_contract (F : T → T → T → T → ℂ) :
    moment2 (fun x => ∑ a, ∑ b, ∑ c, ∑ d,
      conj (x a) * x b * conj (x c) * x d * F a b c d) =
    (∑ a, ∑ c, F a a c c) + (∑ a, ∑ c, F a c c a) := by
  have he : (fun x : C => ∑ a, ∑ b, ∑ c, ∑ d,
      conj (x a) * x b * conj (x c) * x d * F a b c d) =
      ∑ i : Pair, ∑ j : Pair, F i.1 j.1 i.2 j.2 • pairMon2 i j := by
    funext x
    simp only [Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      pairMon2, mon2, map_mul]
    apply Finset.sum_congr rfl; intro a _
    conv_rhs => enter [2, c]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    ring
  rw [he]
  have hw (i j : Pair) : moment2 (pairMon2 i j) = (wickCount2 i j : ℂ) := wick_second i j
  simp only [map_sum, map_smul, hw, smul_eq_mul]
  simp_rw [Fintype.sum_prod_type]
  conv_lhs =>
    enter [2, a, 2, c]
    rw [show (∑ b, ∑ d, F a b c d * (wickCount2 (a, c) (b, d) : ℂ)) =
      ∑ v : Pair, F a v.1 c v.2 * (wickCount2 (a, c) v : ℂ) from
        (Fintype.sum_prod_type fun v : Pair => F a v.1 c v.2 * (wickCount2 (a, c) v : ℂ)).symm]
    rw [collapse2]
  simp only [Finset.sum_add_distrib]

theorem pair_eval (A B : Small) :
    moment2 (fun x => qform A x * qform B x) = A.trace * B.trace + (A * B).trace := by
  have he : (fun x : C => qform A x * qform B x) =
      fun x => ∑ a, ∑ b, ∑ c, ∑ d,
        conj (x a) * x b * conj (x c) * x d * (A a b * B c d) := by
    funext x
    have hq (M : Small) : qform M x = ∑ a, ∑ b, conj (x a) * x b * M a b := by
      simp only [qform, mulVec, dotProduct, Pi.star_apply, Complex.star_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hq A, hq B, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [he, moment2_contract]
  congr 1
  simp only [Matrix.trace, diag_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

def biMoment2 (f : C → C → ℂ) : ℂ :=
  moment2 (fun x => moment2 (fun y => f x y))

theorem biMoment2_re_mono {f g : C → C → ℂ} (h : ∀ x y, (f x y).re ≤ (g x y).re) :
    (biMoment2 f).re ≤ (biMoment2 g).re :=
  moment2_re_mono fun x => moment2_re_mono fun y => h x y

theorem biMoment2_conj_first (f : C → C → ℂ) :
    biMoment2 (fun x y => f (star x) y) = biMoment2 f :=
  moment2_conj (fun x => moment2 (fun y => f x y))

theorem bi_qform_sq (M : Big) :
    biMoment2 (fun x y => (star (ket x y) ⬝ᵥ (M *ᵥ ket x y)) ^ 2) =
      M.trace ^ 2 + tr2 (marginalA M) + tr2 (marginalB M) + tr2 M := by
  have hsq' (x y : C) :
      (star (ket x y) ⬝ᵥ (M *ᵥ ket x y)) ^ 2 =
        ∑ a, ∑ b, ∑ c, ∑ d,
          conj (x a) * x b * conj (x c) * x d *
            (qform (Wick.sub M a b) y * qform (Wick.sub M c d) y) := by
    have hs : star (ket x y) ⬝ᵥ (M *ᵥ ket x y) =
        ∑ a, ∑ b, conj (x a) * x b * qform (Wick.sub M a b) y := by
      rw [← slice_pair]
      simp only [slice, of_apply, mulVec, dotProduct, Pi.star_apply, Complex.star_def,
        Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      ring
    rw [sq, hs]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    ring
  unfold biMoment2
  simp_rw [hsq']
  have hpull (x : C) :
      moment2 (fun y => ∑ a, ∑ b, ∑ c, ∑ d,
        conj (x a) * x b * conj (x c) * x d *
          (qform (Wick.sub M a b) y * qform (Wick.sub M c d) y)) =
      ∑ a, ∑ b, ∑ c, ∑ d,
        conj (x a) * x b * conj (x c) * x d *
          ((Wick.sub M a b).trace * (Wick.sub M c d).trace +
            (Wick.sub M a b * Wick.sub M c d).trace) := by
    have he : (fun y : C => ∑ a, ∑ b, ∑ c, ∑ d,
        conj (x a) * x b * conj (x c) * x d *
          (qform (Wick.sub M a b) y * qform (Wick.sub M c d) y)) =
        ∑ a, ∑ b, ∑ c, ∑ d,
          (conj (x a) * x b * conj (x c) * x d) •
            (fun y => qform (Wick.sub M a b) y * qform (Wick.sub M c d) y) := by
      funext y; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [he]
    simp only [map_sum, map_smul, pair_eval, smul_eq_mul]
  simp_rw [hpull]
  rw [moment2_contract]
  have h1 : (∑ a, ∑ c, (Wick.sub M a a).trace * (Wick.sub M c c).trace) = M.trace ^ 2 := by
    rw [trace_subsum M, sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have h2 : (∑ a, ∑ c, (Wick.sub M a a * Wick.sub M c c).trace) = tr2 (marginalB M) := by
    simp only [tr2, marginalB, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
    exact Finset.sum_comm
  have h3 : (∑ a, ∑ c, (Wick.sub M a c).trace * (Wick.sub M c a).trace) = tr2 (marginalA M) := by
    simp only [tr2, Matrix.trace, diag_apply, Matrix.mul_apply, marginalA, of_apply]
  have h4 : (∑ a, ∑ c, (Wick.sub M a c * Wick.sub M c a).trace) = tr2 M := by
    rw [tr2, trace_two]
  simp only [Finset.sum_add_distrib, h1, h2, h3, h4]
  ring

theorem bi_qform_sq_conj (M : Big) :
    biMoment2 (fun x y => (star (ket (star x) y) ⬝ᵥ (M *ᵥ ket (star x) y)) ^ 2) =
      M.trace ^ 2 + tr2 (marginalA M) + tr2 (marginalB M) + tr2 M := by
  rw [biMoment2_conj_first (fun x y => (star (ket x y) ⬝ᵥ (M *ᵥ ket x y)) ^ 2), bi_qform_sq]

/-! ### Block compression, Gram matrix, and defect matrix -/

def tr4 {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) : ℂ := (A * A * A * A).trace

theorem trace_four (W : Big) :
    tr4 W = ∑ a, ∑ b, ∑ c, ∑ d,
      (Wick.sub W a b * Wick.sub W b c * Wick.sub W c d * Wick.sub W d a).trace := by
  rw [tr4, show W * W * W * W = (W * W * W) * W from rfl, trace_two]
  simp only [Wick.sub_mul, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc
    (∑ d, ∑ c, ∑ b, (Wick.sub W a b * Wick.sub W b c * Wick.sub W c d * Wick.sub W d a).trace)
      = ∑ d, ∑ b, ∑ c, (Wick.sub W a b * Wick.sub W b c * Wick.sub W c d * Wick.sub W d a).trace :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ d, ∑ c, (Wick.sub W a b * Wick.sub W b c * Wick.sub W c d * Wick.sub W d a).trace :=
        Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, (Wick.sub W a b * Wick.sub W b c * Wick.sub W c d * Wick.sub W d a).trace :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem tr4_switch (W : Big) : tr4 (switch W) = tr4 W := by
  simp only [tr4, switch_mul, switch_tr]

theorem tr4_revA_switch (W : Big) : tr4 (revA (switch W)) = tr4 (revA W) := by
  unfold tr4
  rw [rev_switch, ← transpose_mul, ← transpose_mul, ← transpose_mul, trace_transpose,
    switch_mul, switch_mul, switch_mul, switch_tr]
  simp only [Matrix.mul_assoc]

theorem tr2_transpose {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) : tr2 Aᵀ = tr2 A := by
  unfold tr2
  rw [← transpose_mul, trace_transpose]

theorem tr2_sub (A B : Small) : tr2 (A - B) = tr2 A + tr2 B - 2 * (A * B).trace := by
  simp only [tr2, Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_mul_comm B A]
  ring

def compBlock (W : Big) (x y : C) : Small :=
  Matrix.of fun k l => ∑ a, ∑ b, conj (x a) * W (a, k) (b, l) * y b

theorem compBlock_eq_sum (W : Big) (x y : C) :
    compBlock W x y = ∑ a, ∑ b, (conj (x a) * y b) • Wick.sub W a b := by
  ext k l
  simp only [compBlock, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Wick.sub]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem compBlock_conjTranspose {W : Big} (h : W.IsHermitian) (x y : C) :
    (compBlock W x y)ᴴ = compBlock W y x := by
  ext l k
  simp only [conjTranspose_apply, compBlock, of_apply, star_sum, star_mul, Complex.star_def,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  have hw : conj (W (a, k) (b, l)) = W (b, l) (a, k) := h.apply (b, l) (a, k)
  rw [hw]
  ring

def gramFactor (W : Big) : Big :=
  Matrix.of fun p q => W (q.1, p.1) (q.2, p.2)

def gramMat (W : Big) : Big := (gramFactor W)ᴴ * gramFactor W

def defMat (W : Big) : Big := (marginalA W)ᵀ ⊗ₖ marginalA W - gramMat W

theorem gramMat_herm (W : Big) : (gramMat W).IsHermitian := by
  rw [gramMat, IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]

theorem gramMat_apply {W : Big} (h : W.IsHermitian) (a b c d : T) :
    gramMat W (a, b) (c, d) = (Wick.sub W b a * Wick.sub W c d).trace := by
  simp only [gramMat, gramFactor, Matrix.mul_apply, conjTranspose_apply, of_apply,
    Fintype.sum_prod_type, Matrix.trace, diag_apply, Wick.sub, Complex.star_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro k _
  have hw : conj (W (a, k) (b, l)) = W (b, l) (a, k) := h.apply (b, l) (a, k)
  rw [hw]

theorem marginalA_gramMat {W : Big} (h : W.IsHermitian) :
    marginalA (gramMat W) = (marginalA (W * W))ᵀ := by
  ext a c
  have hl : marginalA (gramMat W) a c = ∑ b : T, gramMat W (a, b) (c, b) := rfl
  have hr : (marginalA (W * W))ᵀ a c = (Wick.sub (W * W) c a).trace := rfl
  rw [hl, hr, Wick.sub_mul, Matrix.trace_sum]
  simp_rw [gramMat_apply h]
  apply Finset.sum_congr rfl; intro b _
  exact Matrix.trace_mul_comm (Wick.sub W b a) (Wick.sub W c b)

theorem marginalB_gramMat {W : Big} (h : W.IsHermitian) :
    marginalB (gramMat W) = marginalA (W * W) := by
  ext b d
  have hl : marginalB (gramMat W) b d = ∑ a : T, gramMat W (a, b) (a, d) := by
    simp [marginalB, Matrix.sum_apply, Wick.sub]
  have hr : marginalA (W * W) b d = (Wick.sub (W * W) b d).trace := rfl
  rw [hl, hr, Wick.sub_mul, Matrix.trace_sum]
  simp_rw [gramMat_apply h]

theorem trace_gramMat {W : Big} (h : W.IsHermitian) :
    (gramMat W).trace = tr2 W := by
  rw [← marginalB_trace, marginalB_gramMat h, marginalA_trace, tr2]

theorem gramFactor_switch (W : Big) : gramFactor (switch W) = (gramFactor W)ᵀ := by
  ext ⟨a, b⟩ ⟨k, l⟩
  rfl

theorem tr2_gramMat_switch (W : Big) :
    tr2 (gramMat (switch W)) = tr2 (gramMat W) := by
  have h1 : gramMat (switch W) = ((gramFactor W) * (gramFactor W)ᴴ)ᵀ := by
    rw [gramMat, gramFactor_switch]
    ext p q
    simp only [Matrix.mul_apply, conjTranspose_apply, transpose_apply, Complex.star_def, mul_comm]
  rw [h1, tr2_transpose]
  unfold tr2
  simp only [gramMat]
  rw [show (gramFactor W * (gramFactor W)ᴴ) * (gramFactor W * (gramFactor W)ᴴ) =
    gramFactor W * ((gramFactor W)ᴴ * gramFactor W * (gramFactor W)ᴴ) by simp [Matrix.mul_assoc],
    trace_mul_comm]
  simp [Matrix.mul_assoc]

theorem gramMat_eval {W : Big} (h : W.IsHermitian) (x y : C) :
    star (ket (star x) y) ⬝ᵥ (gramMat W *ᵥ ket (star x) y) =
      (compBlock W x y * (compBlock W x y)ᴴ).trace := by
  rw [compBlock_conjTranspose h, compBlock_eq_sum W x y, compBlock_eq_sum W y x]
  have hR : ((∑ c, ∑ d, (conj (x c) * y d) • Wick.sub W c d) *
      (∑ b, ∑ a, (conj (y b) * x a) • Wick.sub W b a)).trace =
      ∑ a, ∑ b, ∑ c, ∑ d,
        x a * conj (y b) * conj (x c) * y d * (Wick.sub W b a * Wick.sub W c d).trace := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, trace_smul, smul_eq_mul]
    calc
      (∑ c, ∑ d, ∑ b, ∑ a, (conj (x c) * y d) * ((conj (y b) * x a) *
            (Wick.sub W c d * Wick.sub W b a).trace))
        = ∑ b, ∑ a, ∑ c, ∑ d, (conj (x c) * y d) * ((conj (y b) * x a) *
            (Wick.sub W c d * Wick.sub W b a).trace) := by
          let e : (T × T) × (T × T) ≃ (T × T) × (T × T) := Equiv.prodComm _ _
          have hs := e.sum_comp (fun ⟨⟨b, a⟩, ⟨c, d⟩⟩ =>
            (conj (x c) * y d) * ((conj (y b) * x a) *
              (Wick.sub W c d * Wick.sub W b a).trace))
          simpa only [Fintype.sum_prod_type, e, Equiv.prodComm_apply, Prod.swap_prod_mk] using hs
      _ = ∑ a, ∑ b, ∑ c, ∑ d, (conj (x c) * y d) * ((conj (y b) * x a) *
            (Wick.sub W c d * Wick.sub W b a).trace) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
          rw [Matrix.trace_mul_comm (Wick.sub W c d) (Wick.sub W b a)]
          ring
  rw [hR]
  simp only [dotProduct, mulVec, ket, Pi.star_apply, star_mul, Fintype.sum_prod_type,
    gramMat_apply h, Finset.mul_sum, Complex.star_def,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

theorem marginalA_herm {W : Big} (h : W.IsHermitian) : (marginalA W).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, marginalA, of_apply, Matrix.trace, diag_apply, Wick.sub,
    star_sum]
  exact Finset.sum_congr rfl fun k _ => h.apply (i, k) (j, k)

theorem marginalB_herm {W : Big} (h : W.IsHermitian) : (marginalB W).IsHermitian := by
  rw [← switch_a]; exact marginalA_herm (h.submatrix _)

theorem kron_eval_prod (A B : Small) (x y : C) :
    star (ket x y) ⬝ᵥ ((A ⊗ₖ B) *ᵥ ket x y) = qform A x * qform B y := by
  have h1 : qform A x = ∑ a, ∑ c, star (x a) * A a c * x c := by
    simp only [qform, mulVec, dotProduct, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : qform B y = ∑ b, ∑ d, star (y b) * B b d * y d := by
    simp only [qform, mulVec, dotProduct, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2, Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  simp only [dotProduct, mulVec, ket, Pi.star_apply, star_mul, Fintype.sum_prod_type,
    kroneckerMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc
    (∑ b, ∑ c, ∑ d, star (y b) * star (x a) * (A a c * B b d * (x c * y d)))
      = ∑ c, ∑ b, ∑ d, star (y b) * star (x a) * (A a c * B b d * (x c * y d)) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun d _ => by ring

theorem qform_transpose_conj (A : Small) (x : C) :
    qform Aᵀ (star x) = qform A x := by
  simp only [qform, mulVec, dotProduct, Pi.star_apply, transpose_apply,
    Finset.mul_sum, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem defMat_herm {W : Big} (h : W.IsHermitian) : (defMat W).IsHermitian := by
  have hA := marginalA_herm h
  have hAT : (marginalA W)ᵀ.IsHermitian := by
    ext i j; simp [conjTranspose_apply, transpose_apply, hA.apply j i]
  have hK : ((marginalA W)ᵀ ⊗ₖ marginalA W).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, hAT.eq, hA.eq]
  exact hK.sub (gramMat_herm W)

theorem marginalA_kron (A B : Small) : marginalA (A ⊗ₖ B) = B.trace • A := by
  ext i j
  simp only [marginalA, of_apply, Matrix.trace, diag_apply, Wick.sub, kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_comm]

theorem marginalB_kron (A B : Small) : marginalB (A ⊗ₖ B) = A.trace • B := by
  ext k l
  simp only [marginalB, Matrix.sum_apply, Wick.sub, of_apply, kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.trace, diag_apply, Finset.sum_mul]

theorem marginalA_defMat {W : Big} (h : W.IsHermitian) (ht : W.trace = 1) :
    marginalA (defMat W) = (marginalA W - marginalA (W * W))ᵀ := by
  have hm : marginalA (defMat W) = marginalA ((marginalA W)ᵀ ⊗ₖ marginalA W) -
      marginalA (gramMat W) := by
    ext i j
    simp [defMat, marginalA, Matrix.trace, diag_apply, Wick.sub, Finset.sum_sub_distrib]
  rw [hm, marginalA_kron, marginalA_trace, ht, one_smul, marginalA_gramMat h, transpose_sub]

theorem marginalB_defMat {W : Big} (h : W.IsHermitian) (ht : W.trace = 1) :
    marginalB (defMat W) = marginalA W - marginalA (W * W) := by
  have hm : marginalB (defMat W) = marginalB ((marginalA W)ᵀ ⊗ₖ marginalA W) -
      marginalB (gramMat W) := by
    ext i j
    simp [defMat, marginalB, Matrix.sum_apply, Wick.sub, Finset.sum_sub_distrib]
  rw [hm, marginalB_kron, Matrix.trace_transpose, marginalA_trace, ht, one_smul,
    marginalB_gramMat h]

theorem trace_defMat {W : Big} (h : W.IsHermitian) (ht : W.trace = 1) :
    (defMat W).trace = 1 - tr2 W := by
  rw [← marginalB_trace, marginalB_defMat h ht, trace_sub, marginalA_trace, ht,
    marginalA_trace, tr2]

theorem defMat_eval {W : Big} (h : W.IsHermitian) (x y : C) :
    star (ket (star x) y) ⬝ᵥ (defMat W *ᵥ ket (star x) y) =
      qform (marginalA W) x * qform (marginalA W) y -
        (compBlock W x y * (compBlock W x y)ᴴ).trace := by
  rw [defMat, sub_mulVec, dotProduct_sub, kron_eval_prod,
    qform_transpose_conj (marginalA W), gramMat_eval h]

theorem bi_comp_fourth {W : Big} (h : W.IsHermitian) :
    biMoment2 (fun x y =>
      ((compBlock W x y * (compBlock W x y)ᴴ) *
       (compBlock W x y * (compBlock W x y)ᴴ)).trace) =
      2 * tr2 (marginalB (W * W)) + tr4 W + tr4 (revA W) := by
  let F : T → T → T → T → T → T → T → T → ℂ := fun a1 c1 a2 c2 d1 b1 d2 b2 =>
    (Wick.sub W a1 b1 * Wick.sub W d1 c1 * Wick.sub W a2 b2 * Wick.sub W d2 c2).trace
  have hinner (x : C) :
      moment2 (fun y =>
        ((compBlock W x y * (compBlock W x y)ᴴ) *
         (compBlock W x y * (compBlock W x y)ᴴ)).trace) =
      ∑ a1, ∑ c1, ∑ a2, ∑ c2,
        conj (x a1) * x c1 * conj (x a2) * x c2 *
          ((∑ d1, ∑ d2, F a1 c1 a2 c2 d1 d1 d2 d2) +
           (∑ d1, ∑ d2, F a1 c1 a2 c2 d1 d2 d2 d1)) := by
    have hexp (y : C) :
        ((compBlock W x y * (compBlock W x y)ᴴ) *
         (compBlock W x y * (compBlock W x y)ᴴ)).trace =
        ∑ a1, ∑ c1, ∑ a2, ∑ c2,
          (conj (x a1) * x c1 * conj (x a2) * x c2) *
            (∑ d1, ∑ b1, ∑ d2, ∑ b2,
              conj (y d1) * y b1 * conj (y d2) * y b2 * F a1 c1 a2 c2 d1 b1 d2 b2) := by
      have hBB : compBlock W x y * (compBlock W x y)ᴴ =
          ∑ a, ∑ c, (conj (x a) * x c) •
            (∑ d, ∑ b, (conj (y d) * y b) • (Wick.sub W a b * Wick.sub W d c)) := by
        rw [compBlock_conjTranspose h, compBlock_eq_sum W x y, compBlock_eq_sum W y x]
        calc
          (∑ a, ∑ b, (conj (x a) * y b) • Wick.sub W a b) *
            (∑ d, ∑ c, (conj (y d) * x c) • Wick.sub W d c)
            = ∑ a, ∑ b, ∑ d, ∑ c,
                (conj (x a) * x c) • ((conj (y d) * y b) • (Wick.sub W a b * Wick.sub W d c)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
              congr 1; ring
          _ = ∑ a, ∑ c, ∑ d, ∑ b,
                (conj (x a) * x c) • ((conj (y d) * y b) • (Wick.sub W a b * Wick.sub W d c)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              let e : T × (T × T) ≃ T × (T × T) :=
                { toFun := fun ⟨b, ⟨d, c⟩⟩ => ⟨c, ⟨d, b⟩⟩
                  invFun := fun ⟨c, ⟨d, b⟩⟩ => ⟨b, ⟨d, c⟩⟩
                  left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
                  right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
              have hs := e.symm.sum_comp (fun ⟨b, ⟨d, c⟩⟩ =>
                (conj (x a) * x c) • ((conj (y d) * y b) • (Wick.sub W a b * Wick.sub W d c)))
              simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_symm_mk] using hs.symm
          _ = _ := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
              simp only [Finset.smul_sum]
      rw [hBB]
      have hexp_outer :
          ((∑ a1, ∑ c1, (conj (x a1) * x c1) •
              (∑ d, ∑ b, (conj (y d) * y b) • (Wick.sub W a1 b * Wick.sub W d c1))) *
           (∑ a2, ∑ c2, (conj (x a2) * x c2) •
              (∑ d, ∑ b, (conj (y d) * y b) • (Wick.sub W a2 b * Wick.sub W d c2)))).trace =
          ∑ a1, ∑ c1, ∑ a2, ∑ c2,
            (conj (x a1) * x c1 * conj (x a2) * x c2) *
              ((∑ d, ∑ b, (conj (y d) * y b) • (Wick.sub W a1 b * Wick.sub W d c1)) *
               (∑ d, ∑ b, (conj (y d) * y b) • (Wick.sub W a2 b * Wick.sub W d c2))).trace := by
        rw [Finset.sum_mul]
        rw [Matrix.trace_sum]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun c1 _ => ?_
        rw [Finset.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun c2 _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul]
        ring
      rw [hexp_outer]
      refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun c1 _ =>
        Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun c2 _ => ?_
      congr 1
      rw [Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      rw [Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun d2 _ => ?_
      rw [Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun b2 _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul]
      simp only [F, Matrix.mul_assoc]; ring
    have hpull_y :
        (fun y : C =>
          ((compBlock W x y * (compBlock W x y)ᴴ) *
           (compBlock W x y * (compBlock W x y)ᴴ)).trace) =
        ∑ a1, ∑ c1, ∑ a2, ∑ c2,
          (conj (x a1) * x c1 * conj (x a2) * x c2) •
            (fun y => ∑ d1, ∑ b1, ∑ d2, ∑ b2,
              conj (y d1) * y b1 * conj (y d2) * y b2 * F a1 c1 a2 c2 d1 b1 d2 b2) := by
      funext y
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hexp y
    rw [hpull_y]
    simp only [map_sum, map_smul, moment2_contract, smul_eq_mul]
  unfold biMoment2
  simp_rw [hinner]
  rw [moment2_contract]
  have ht1 : (∑ a1, ∑ a2, ∑ d1, ∑ d2, F a1 a1 a2 a2 d1 d1 d2 d2) =
      tr2 (marginalB (W * W)) := by
    have hR : tr2 (marginalB (W * W)) =
        ∑ d1, ∑ d2, ∑ a1, ∑ a2,
          (Wick.sub W d2 a2 * Wick.sub W a2 d2 *
            (Wick.sub W d1 a1 * Wick.sub W a1 d1)).trace := by
      simp only [tr2, marginalB, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
      simp only [Wick.sub_mul, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
    rw [hR]
    calc
      (∑ a1, ∑ a2, ∑ d1, ∑ d2, F a1 a1 a2 a2 d1 d1 d2 d2)
        = ∑ d1, ∑ d2, ∑ a1, ∑ a2,
            (Wick.sub W a1 d1 * Wick.sub W d1 a1 *
              (Wick.sub W a2 d2 * Wick.sub W d2 a2)).trace := by
          let e : (T × T) × (T × T) ≃ (T × T) × (T × T) :=
            { toFun := fun ⟨⟨a1, a2⟩, ⟨d1, d2⟩⟩ => ⟨⟨d1, d2⟩, ⟨a1, a2⟩⟩
              invFun := fun ⟨⟨d1, d2⟩, ⟨a1, a2⟩⟩ => ⟨⟨a1, a2⟩, ⟨d1, d2⟩⟩
              left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
              right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
          have hs := e.sum_comp (fun ⟨⟨d1, d2⟩, ⟨a1, a2⟩⟩ =>
            (Wick.sub W a1 d1 * Wick.sub W d1 a1 *
              (Wick.sub W a2 d2 * Wick.sub W d2 a2)).trace)
          simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, F, Matrix.mul_assoc] using hs
      _ = ∑ d1, ∑ d2, ∑ a1, ∑ a2,
            (Wick.sub W d2 a2 * Wick.sub W a2 d2 *
              (Wick.sub W d1 a1 * Wick.sub W a1 d1)).trace := by
          let e : (T × T) × (T × T) ≃ (T × T) × (T × T) :=
            { toFun := fun ⟨⟨d1, d2⟩, ⟨a1, a2⟩⟩ => ⟨⟨a1, a2⟩, ⟨d1, d2⟩⟩
              invFun := fun ⟨⟨a1, a2⟩, ⟨d1, d2⟩⟩ => ⟨⟨d1, d2⟩, ⟨a1, a2⟩⟩
              left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
              right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
          have hs := e.sum_comp (fun ⟨⟨d1, d2⟩, ⟨a1, a2⟩⟩ =>
            (Wick.sub W d2 a2 * Wick.sub W a2 d2 *
              (Wick.sub W d1 a1 * Wick.sub W a1 d1)).trace)
          rw [show (∑ d1, ∑ d2, ∑ a1, ∑ a2,
              (Wick.sub W a1 d1 * Wick.sub W d1 a1 *
                (Wick.sub W a2 d2 * Wick.sub W d2 a2)).trace) =
            ∑ d1, ∑ d2, ∑ a1, ∑ a2,
              (Wick.sub W a2 d2 * Wick.sub W d2 a2 *
                (Wick.sub W a1 d1 * Wick.sub W d1 a1)).trace from by
            refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ =>
              Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
                trace_mul_comm _ _]
          simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using hs
  have ht2 : (∑ a1, ∑ a2, ∑ d1, ∑ d2, F a1 a2 a2 a1 d1 d2 d2 d1) =
      tr2 (marginalB (W * W)) := by
    have hR : tr2 (marginalB (W * W)) =
        ∑ d2, ∑ d1, ∑ a1, ∑ a2,
          (Wick.sub W d1 a2 * Wick.sub W a2 d1 *
            (Wick.sub W d2 a1 * Wick.sub W a1 d2)).trace := by
      simp only [tr2, marginalB, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun d2 _ => Finset.sum_congr rfl fun d1 _ => ?_
      simp only [Wick.sub_mul, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
    rw [hR]
    have hcyc (a1 a2 d1 d2 : T) : F a1 a2 a2 a1 d1 d2 d2 d1 =
        (Wick.sub W d1 a2 * Wick.sub W a2 d1 *
          (Wick.sub W d2 a1 * Wick.sub W a1 d2)).trace := by
      simp only [F]
      rw [show Wick.sub W a1 d2 * Wick.sub W d1 a2 * Wick.sub W a2 d1 * Wick.sub W d2 a1 =
        (Wick.sub W a1 d2 * (Wick.sub W d1 a2 * Wick.sub W a2 d1)) * Wick.sub W d2 a1 by
          simp [Matrix.mul_assoc],
        trace_mul_comm,
        show Wick.sub W d2 a1 * (Wick.sub W a1 d2 * (Wick.sub W d1 a2 * Wick.sub W a2 d1)) =
          (Wick.sub W d2 a1 * Wick.sub W a1 d2) * (Wick.sub W d1 a2 * Wick.sub W a2 d1) by
          simp [Matrix.mul_assoc],
        trace_mul_comm]
    simp_rw [hcyc]
    let e : (T × T) × (T × T) ≃ (T × T) × (T × T) :=
      { toFun := fun ⟨⟨a1, a2⟩, ⟨d1, d2⟩⟩ => ⟨⟨d2, d1⟩, ⟨a1, a2⟩⟩
        invFun := fun ⟨⟨d2, d1⟩, ⟨a1, a2⟩⟩ => ⟨⟨a1, a2⟩, ⟨d1, d2⟩⟩
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    have hs := e.sum_comp (fun ⟨⟨d2, d1⟩, ⟨a1, a2⟩⟩ =>
      (Wick.sub W d1 a2 * Wick.sub W a2 d1 *
        (Wick.sub W d2 a1 * Wick.sub W a1 d2)).trace)
    simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using hs
  have ht3 : (∑ a1, ∑ a2, ∑ d1, ∑ d2, F a1 a1 a2 a2 d1 d2 d2 d1) = tr4 (revA W) := by
    rw [trace_four]
    simp only [F, sub_revA]
    let e : (T × T) × (T × T) ≃ (T × T) × (T × T) :=
      { toFun := fun ⟨⟨a1, a2⟩, ⟨d1, d2⟩⟩ => ⟨⟨d2, a1⟩, ⟨d1, a2⟩⟩
        invFun := fun ⟨⟨d2, a1⟩, ⟨d1, a2⟩⟩ => ⟨⟨a1, a2⟩, ⟨d1, d2⟩⟩
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    have hs := e.sum_comp (fun ⟨⟨p, q⟩, ⟨r, s⟩⟩ =>
      (Wick.sub W q p * Wick.sub W r q * Wick.sub W s r * Wick.sub W p s).trace)
    simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using hs
  have ht4 : (∑ a1, ∑ a2, ∑ d1, ∑ d2, F a1 a2 a2 a1 d1 d1 d2 d2) = tr4 W := by
    rw [trace_four]
    simp only [F]
    apply Finset.sum_congr rfl; intro a1 _
    rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, ht1, ht2, ht3, ht4]
  ring

#print axioms wick_second
#print axioms pair_eval
#print axioms bi_qform_sq
#print axioms bi_qform_sq_conj
#print axioms bi_comp_fourth
#print axioms tr2_gramMat_switch
#print axioms defMat_eval
end Qutrit.Fourth
