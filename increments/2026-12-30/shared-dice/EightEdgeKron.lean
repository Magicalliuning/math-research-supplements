import EightEdgeK3

/-!
# Pure-Kernel Kronecker Base-3 SWAR 7D Bernstein Certificate Engine

Encodes any 7-variable degree-1 (multilinear) or degree-2 Bernstein polynomial over `ℕ`
in a **single** GMP natural number using base-3 Kronecker exponents with `W = 88`-bit lanes:
- Degree-1 polynomial `f : (Fin 8 → Bool) → ℕ` is packed as
  `∑ u : Fin 8 → Bool, f u * (2^88)^(idx3Bool u)`.
- Degree-2 polynomial `g : Fin 6561 → ℕ` (indexed by base-3 digits `w ∈ {0, 1, 2}^7`) is packed as
  `∑ w < 6561, g w * (2^88)^w`.

Because `u_e + v_e ∈ {0, 1, 2} < 3` has **zero base-3 carry**, one native Lean kernel `Nat.mul`
computes all 2,187 degree-2 Bernstein coefficients of `H * T` simultaneously, one SWAR subtraction
checks all 2,187 inequalities simultaneously, and three SWAR additions perform `splitL`/`splitR`
in place. Soundness relies purely on `SevenEdgeK3` (`mul_le_19329_lt`, `wgm_dom_floorPay_le`,
`wgm_secant_floorPay_le`, `wgm_secant_floorPay_le_swap`) with zero `native_decide` and zero
custom axioms.
-/

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdgeKron

open Seven BinaryReduction CycleFive K3WGM SixEdge SevenEdgeK3 EightEdgeK3

/-! ## 1. Executable Kronecker Base-3 SWAR Checker -/

def W : ℕ := 96

def pow3 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 9
  | 3 => 27
  | 4 => 81
  | 5 => 243
  | 6 => 729
  | 7 => 2187
  | _ => 6561

def kron8 (step : ℕ → ℕ → ℕ) (init : ℕ) : ℕ :=
  let a0 := step 0 init
  let a1 := step 1 a0
  let a2 := step 2 a1
  let a3 := step 3 a2
  let a4 := step 4 a3
  let a5 := step 5 a4
  let a6 := step 6 a5
  step 7 a6

def b3_0 : ℕ := 2 ^ W
def b3_1 : ℕ := b3_0 * b3_0 * b3_0
def b3_2 : ℕ := b3_1 * b3_1 * b3_1
def b3_3 : ℕ := b3_2 * b3_2 * b3_2
def b3_4 : ℕ := b3_3 * b3_3 * b3_3
def b3_5 : ℕ := b3_4 * b3_4 * b3_4
def b3_6 : ℕ := b3_5 * b3_5 * b3_5
def b3_7 : ℕ := b3_6 * b3_6 * b3_6

def powB3 : ℕ → ℕ
  | 0 => b3_0
  | 1 => b3_1
  | 2 => b3_2
  | 3 => b3_3
  | 4 => b3_4
  | 5 => b3_5
  | 6 => b3_6
  | _ => b3_7

def top6561 : ℕ :=
  kron8 (fun e acc => let p := powB3 e; acc + acc * p + acc * (p * p)) (2 ^ (W - 1))

def cweights6561 : ℕ :=
  kron8 (fun e acc => let p := powB3 e; acc + (acc + acc) * p + acc * (p * p)) 1

def laneMask3 (k : ℕ) : ℕ :=
  kron8 (fun e acc => if e == k then acc else acc + acc * powB3 e) (2 ^ W - 1)

def mask0 : ℕ := laneMask3 0
def mask1 : ℕ := laneMask3 1
def mask2 : ℕ := laneMask3 2
def mask3 : ℕ := laneMask3 3
def mask4 : ℕ := laneMask3 4
def mask5 : ℕ := laneMask3 5
def mask6 : ℕ := laneMask3 6
def mask7 : ℕ := laneMask3 7

def getMask : ℕ → ℕ
  | 0 => mask0
  | 1 => mask1
  | 2 => mask2
  | 3 => mask3
  | 4 => mask4
  | 5 => mask5
  | 6 => mask6
  | _ => mask7

def splitL (k : ℕ) (h : ℕ) : ℕ :=
  let m := getMask k
  let sh := powB3 k
  let a := h &&& m
  let b := (h / sh) &&& m
  (a + a) + (a + b) * sh

def splitR (k : ℕ) (h : ℕ) : ℕ :=
  let m := getMask k
  let sh := powB3 k
  let a := h &&& m
  let b := (h / sh) &&& m
  (a + b) + (b + b) * sh

def allLe6561 (A B : ℕ) : Bool :=
  (((B + top6561) - A) &&& top6561) == top6561

def packAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, m, idx, _ => if (m / 2 ^ idx) % 2 == 1 then 1 else 0
  | n + 1, m, idx, stride =>
    let lo := packAux n m idx (stride + stride)
    let hi := packAux n m (idx + stride) (stride + stride)
    lo + hi * powB3 (7 - n)

def packMask8 (m : ℕ) : ℕ := packAux 8 m 0 1

structure Box8 where
  lo0 : ℕ
  lo1 : ℕ
  lo2 : ℕ
  lo3 : ℕ
  lo4 : ℕ
  lo5 : ℕ
  lo6 : ℕ
  lo7 : ℕ
  sh0 : ℕ
  sh1 : ℕ
  sh2 : ℕ
  sh3 : ℕ
  sh4 : ℕ
  sh5 : ℕ
  sh6 : ℕ
  sh7 : ℕ
  depth : ℕ

def rootBox8 : Box8 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Box8.getLo (b : Box8) : ℕ → ℕ
  | 0 => b.lo0
  | 1 => b.lo1
  | 2 => b.lo2
  | 3 => b.lo3
  | 4 => b.lo4
  | 5 => b.lo5
  | 6 => b.lo6
  | _ => b.lo7

def Box8.getSh (b : Box8) : ℕ → ℕ
  | 0 => b.sh0
  | 1 => b.sh1
  | 2 => b.sh2
  | 3 => b.sh3
  | 4 => b.sh4
  | 5 => b.sh5
  | 6 => b.sh6
  | _ => b.sh7

def splitBoxL (b : Box8) : ℕ → Box8
  | 0 => { b with lo0 := 2 * b.lo0, sh0 := b.sh0 + 1, depth := b.depth + 1 }
  | 1 => { b with lo1 := 2 * b.lo1, sh1 := b.sh1 + 1, depth := b.depth + 1 }
  | 2 => { b with lo2 := 2 * b.lo2, sh2 := b.sh2 + 1, depth := b.depth + 1 }
  | 3 => { b with lo3 := 2 * b.lo3, sh3 := b.sh3 + 1, depth := b.depth + 1 }
  | 4 => { b with lo4 := 2 * b.lo4, sh4 := b.sh4 + 1, depth := b.depth + 1 }
  | 5 => { b with lo5 := 2 * b.lo5, sh5 := b.sh5 + 1, depth := b.depth + 1 }
  | 6 => { b with lo6 := 2 * b.lo6, sh6 := b.sh6 + 1, depth := b.depth + 1 }
  | _ => { b with lo7 := 2 * b.lo7, sh7 := b.sh7 + 1, depth := b.depth + 1 }

def splitBoxR (b : Box8) : ℕ → Box8
  | 0 => { b with lo0 := 2 * b.lo0 + 1, sh0 := b.sh0 + 1, depth := b.depth + 1 }
  | 1 => { b with lo1 := 2 * b.lo1 + 1, sh1 := b.sh1 + 1, depth := b.depth + 1 }
  | 2 => { b with lo2 := 2 * b.lo2 + 1, sh2 := b.sh2 + 1, depth := b.depth + 1 }
  | 3 => { b with lo3 := 2 * b.lo3 + 1, sh3 := b.sh3 + 1, depth := b.depth + 1 }
  | 4 => { b with lo4 := 2 * b.lo4 + 1, sh4 := b.sh4 + 1, depth := b.depth + 1 }
  | 5 => { b with lo5 := 2 * b.lo5 + 1, sh5 := b.sh5 + 1, depth := b.depth + 1 }
  | 6 => { b with lo6 := 2 * b.lo6 + 1, sh6 := b.sh6 + 1, depth := b.depth + 1 }
  | _ => { b with lo7 := 2 * b.lo7 + 1, sh7 := b.sh7 + 1, depth := b.depth + 1 }

structure K32Wit where
  isT : Bool
  a : ℕ
  b : ℕ
  x0 : ℕ
  x1 : ℕ
  x2 : ℕ

def K32Wit.distinct (w : K32Wit) : Bool :=
  decide (w.a < 8) && decide (w.b < 8) && decide (w.x0 < 8) && decide (w.x1 < 8) && decide (w.x2 < 8) &&
  decide (w.a ≠ w.b) && decide (w.a ≠ w.x0) && decide (w.a ≠ w.x1) && decide (w.a ≠ w.x2) &&
  decide (w.b ≠ w.x0) && decide (w.b ≠ w.x1) && decide (w.b ≠ w.x2) &&
  decide (w.x0 ≠ w.x1) && decide (w.x0 ≠ w.x2) && decide (w.x1 ≠ w.x2)

def witEnds (box : Box8) (e : ℕ) (isT : Bool) : ℕ × ℕ :=
  let d := 2 ^ box.getSh e
  let lo := box.getLo e
  if isT then (d - lo, d - lo - 1) else (lo, lo + 1)

def rank1 (sc : ℕ) (f : ℕ → ℕ × ℕ) : ℕ :=
  kron8 (fun e acc => let c := f e; c.1 * acc + (c.2 * acc) * powB3 e) sc

def buildK32And (box : Box8) (w : K32Wit) : ℕ :=
  let wa := witEnds box w.a w.isT
  let wb := witEnds box w.b w.isT
  let w0 := witEnds box w.x0 w.isT
  let w1 := witEnds box w.x1 w.isT
  let w2 := witEnds box w.x2 w.isT
  let sc := 2 ^ (box.depth - (box.getSh w.a + box.getSh w.b + box.getSh w.x0 + box.getSh w.x1 + box.getSh w.x2))
  rank1 sc fun e =>
    if e == w.a then wa
    else if e == w.b then wb
    else if e == w.x0 then w0
    else if e == w.x1 then w1
    else if e == w.x2 then w2
    else (1, 1)

def buildK32Tri (box : Box8) (w : K32Wit) : ℕ :=
  let da := 2 ^ box.getSh w.a
  let db := 2 ^ box.getSh w.b
  let d0 := 2 ^ box.getSh w.x0
  let d1 := 2 ^ box.getSh w.x1
  let d2 := 2 ^ box.getSh w.x2
  let wa := witEnds box w.a w.isT
  let wb := witEnds box w.b w.isT
  let w0 := witEnds box w.x0 w.isT
  let w1 := witEnds box w.x1 w.isT
  let w2 := witEnds box w.x2 w.isT
  let qa := (da - wa.1, da - wa.2)
  let qb := (db - wb.1, db - wb.2)
  let q0 := (d0 - w0.1, d0 - w0.2)
  let q1 := (d1 - w1.1, d1 - w1.2)
  let q2 := (d2 - w2.1, d2 - w2.2)
  let sc := 2 ^ (box.depth - (box.getSh w.a + box.getSh w.b + box.getSh w.x0 + box.getSh w.x1 + box.getSh w.x2))
  let t1 := rank1 sc fun e =>
    if e == w.a then qa else if e == w.b then qb
    else if e == w.x0 then (d0, d0) else if e == w.x1 then q1 else if e == w.x2 then q2 else (1, 1)
  let t2 := rank1 sc fun e =>
    if e == w.a then qa else if e == w.b then qb
    else if e == w.x0 then q0 else if e == w.x1 then w1 else if e == w.x2 then q2 else (1, 1)
  let t3 := rank1 sc fun e =>
    if e == w.a then qa else if e == w.b then qb
    else if e == w.x0 then q0 else if e == w.x1 then q1 else if e == w.x2 then w2 else (1, 1)
  t1 + t2 + t3

def checkStrict8 (box : Box8) (pH pT : ℕ) (w : K32Wit) : Bool :=
  decide (box.depth ≤ 28) && w.distinct &&
  let pA := buildK32And box w
  let pK := buildK32Tri box w
  let sideOk := if w.isT then allLe6561 pT pA else allLe6561 pH pA
  sideOk && allLe6561 (pH * pT) (pA * pK)

def checkSec8 (box : Box8) (pH pT : ℕ) (w : K32Wit) : Bool :=
  decide (box.depth ≤ 28) && w.distinct &&
  let pA := buildK32And box w
  let pK := buildK32Tri box w
  let opp := if w.isT then pH else pT
  allLe6561 pK (2 * opp) &&
  allLe6561 (pH * pT) (pA * pK) &&
  allLe6561 (16 * (pH * pT)) (pA * (15 * pK + opp))

inductive Cert8 where
  | deg2 : Cert8
  | strictH (a b x0 x1 x2 : ℕ) : Cert8
  | strictT (a b x0 x1 x2 : ℕ) : Cert8
  | secH (a b x0 x1 x2 : ℕ) : Cert8
  | secT (a b x0 x1 x2 : ℕ) : Cert8
  | split (ax : ℕ) (l r : Cert8) : Cert8

def checkTree8Aux (box : Box8) (pH pT : ℕ) : Cert8 → Bool
  | .deg2 =>
    decide (box.depth ≤ 28) &&
    allLe6561 (1000000 * (pH * pT)) ((4832 * 4 ^ box.depth) * cweights6561)
  | .strictH a b x0 x1 x2 => checkStrict8 box pH pT ⟨false, a, b, x0, x1, x2⟩
  | .strictT a b x0 x1 x2 => checkStrict8 box pH pT ⟨true, a, b, x0, x1, x2⟩
  | .secH a b x0 x1 x2 => checkSec8 box pH pT ⟨false, a, b, x0, x1, x2⟩
  | .secT a b x0 x1 x2 => checkSec8 box pH pT ⟨true, a, b, x0, x1, x2⟩
  | .split ax l r =>
    decide (ax < 8) && decide (box.depth < 28) &&
    checkTree8Aux (splitBoxL box ax) (splitL ax pH) (splitL ax pT) l &&
    checkTree8Aux (splitBoxR box ax) (splitR ax pH) (splitR ax pT) r

def checkTree8 (mH mT : ℕ) (tr : Cert8) : Bool :=
  checkTree8Aux rootBox8 (packMask8 mH) (packMask8 mT) tr

/-! ## 2. Base-`2^W` Lane Packing Theory -/

section Theory

private abbrev B : ℕ := 2 ^ W
private abbrev Tguard : ℕ := 2 ^ (W - 1)

private def packVec (N : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, f i * B ^ i

private lemma pow_W_eq : B = 2 * Tguard := by decide

private lemma packVec_lt {N : ℕ} {f : ℕ → ℕ} (hf : ∀ i < N, f i < B) :
    packVec N f < B ^ N := by
  induction N with
  | zero => simp [packVec]
  | succ n ih =>
    unfold packVec at ih ⊢
    rw [Finset.sum_range_succ]
    have hlt := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hn := hf n (Nat.lt_succ_self n)
    have h1 : ∑ x ∈ Finset.range n, f x * B ^ x + f n * B ^ n < B ^ n + f n * B ^ n :=
      Nat.add_lt_add_right hlt _
    have h2 : B ^ n + f n * B ^ n = (f n + 1) * B ^ n := by ring
    have h3 : (f n + 1) * B ^ n ≤ B * B ^ n := Nat.mul_le_mul_right _ hn
    have h4 : B * B ^ n = B ^ (n + 1) := by rw [pow_succ, mul_comm]
    omega

private lemma packVec_split (N k : ℕ) (hk : k ≤ N) (f : ℕ → ℕ) :
    packVec N f = packVec k f + (∑ j ∈ Finset.range (N - k), f (k + j) * B ^ j) * B ^ k := by
  unfold packVec
  have hN : N = k + (N - k) := (Nat.add_sub_of_le hk).symm
  conv_lhs => rw [hN, Finset.sum_range_add]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]; ring

private lemma packVec_div_pow {N k : ℕ} (hk : k ≤ N) {f : ℕ → ℕ} (hf : ∀ i < N, f i < B) :
    packVec N f / B ^ k = ∑ j ∈ Finset.range (N - k), f (k + j) * B ^ j := by
  rw [packVec_split N k hk f]
  have hpos : 0 < B ^ k := by positivity
  have hlt : packVec k f < B ^ k := packVec_lt fun i hi => hf i (lt_of_lt_of_le hi hk)
  rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]

private lemma packVec_coeff {N k : ℕ} (hk : k < N) {f : ℕ → ℕ} (hf : ∀ i < N, f i < B) :
    (packVec N f / B ^ k) % B = f k := by
  rw [packVec_div_pow hk.le hf]
  have hsub : N - k = 1 + (N - (k + 1)) := by omega
  rw [hsub, Finset.sum_range_add]
  simp only [Finset.range_one, Finset.sum_singleton, add_zero, pow_zero, mul_one]
  have hshift : ∑ x ∈ Finset.range (N - (k + 1)), f (k + (1 + x)) * B ^ (1 + x) =
      (∑ x ∈ Finset.range (N - (k + 1)), f (k + 1 + x) * B ^ x) * B := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [show k + (1 + x) = k + 1 + x by omega, pow_add, pow_one]; ring
  rw [hshift, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf k hk)]

private lemma testBit_packVec {N : ℕ} {f : ℕ → ℕ} (hf : ∀ i < N, f i < B) (r : ℕ) :
    (packVec N f).testBit r = if r / W < N then (f (r / W)).testBit (r % W) else false := by
  have hW : 0 < W := by decide
  have hr : r = (r / W) * W + r % W := (Nat.div_add_mod' r W).symm
  have hmod : r % W < W := Nat.mod_lt r hW
  conv_lhs => rw [Nat.testBit, hr, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul]
  have hBpow : 2 ^ ((r / W) * W) = B ^ (r / W) := by
    rw [mul_comm, pow_mul]
  rw [hBpow]
  split_ifs with hlt
  · have hmodB : ((packVec N f / B ^ (r / W)) / 2 ^ (r % W)) % 2 =
        (((packVec N f / B ^ (r / W)) % B) / 2 ^ (r % W)) % 2 := by
      have hdiv : 2 ^ (r % W + 1) ∣ B := Nat.pow_dvd_pow 2 (by omega)
      have h1 : (packVec N f / B ^ (r / W)) =
          ((packVec N f / B ^ (r / W)) % B) + B * ((packVec N f / B ^ (r / W)) / B) :=
        (Nat.mod_add_div _ _).symm
      obtain ⟨q, hq⟩ := hdiv
      have hB : B = (2 * q) * 2 ^ (r % W) := by rw [hq, pow_succ]; ring
      have h2 : (packVec N f / B ^ (r / W)) / 2 ^ (r % W) =
          (packVec N f / B ^ (r / W) % B) / 2 ^ (r % W) + 2 * (q * (packVec N f / B ^ (r / W) / B)) := by
        conv_lhs => rw [h1]
        rw [show B * (packVec N f / B ^ (r / W) / B) =
            (2 * (q * (packVec N f / B ^ (r / W) / B))) * 2 ^ (r % W) by rw [hB]; ring,
            Nat.add_mul_div_right _ _ (by positivity)]
      rw [h2, Nat.add_mul_mod_self_left]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_comm 1,
        Nat.and_one_is_mod, Nat.and_one_is_mod]
    simp only [Nat.mod_two_bne_zero, decide_eq_decide]
    rw [hmodB, packVec_coeff hlt hf]
  · have hge : N ≤ r / W := Nat.le_of_not_lt hlt
    have hlt1 : packVec N f < B ^ (r / W) :=
      lt_of_lt_of_le (packVec_lt hf) (Nat.pow_le_pow_right (by decide) hge)
    rw [Nat.div_eq_of_lt hlt1, Nat.zero_div]; rfl

private lemma packVec_add {N : ℕ} (f g : ℕ → ℕ) :
    packVec N f + packVec N g = packVec N (fun i => f i + g i) := by
  unfold packVec; rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

private lemma packVec_mul_left {N : ℕ} (c : ℕ) (f : ℕ → ℕ) :
    c * packVec N f = packVec N (fun i => c * f i) := by
  unfold packVec; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

private lemma packVec_land_mask {N : ℕ} {f : ℕ → ℕ} (hf : ∀ i < N, f i < B) (P : ℕ → Bool) :
    packVec N f &&& packVec N (fun i => if P i then B - 1 else 0) =
    packVec N (fun i => if P i then f i else 0) := by
  have hm : ∀ i < N, (if P i then B - 1 else 0) < B := fun i _ => by
    cases P i <;> decide
  have hres : ∀ i < N, (if P i then f i else 0) < B := fun i hi => by
    split_ifs
    · exact hf i hi
    · decide
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_and, testBit_packVec hf, testBit_packVec hm, testBit_packVec hres]
  by_cases hlt : r / W < N
  · rw [if_pos hlt, if_pos hlt, if_pos hlt]
    cases hP : P (r / W)
    · simp [Nat.zero_testBit]
    · simp only [↓reduceIte]
      have hmaskBit : (B - 1).testBit (r % W) = true := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (Nat.mod_lt r (by decide))
      rw [hmaskBit, Bool.and_true]
  · simp [hlt]

private lemma packVec_shiftRight {N s : ℕ} {f : ℕ → ℕ} (hf : ∀ i < N, f i < B) :
    packVec N f >>> (s * W) = packVec N (fun i => if i + s < N then f (i + s) else 0) := by
  have hres : ∀ i < N, (if i + s < N then f (i + s) else 0) < B := fun i _ => by
    split_ifs with h
    · exact hf _ h
    · decide
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_shiftRight, testBit_packVec hf, testBit_packVec hres]
  have hW : 0 < W := by decide
  have hdiv : (s * W + r) / W = r / W + s := by
    rw [add_comm, Nat.add_mul_div_right _ _ hW]
  have hmod : (s * W + r) % W = r % W := by
    rw [add_comm, Nat.add_mul_mod_self_right]
  rw [hdiv, hmod]
  by_cases h1 : r / W + s < N <;> by_cases h2 : r / W < N
  · simp [h1, h2]
  · omega
  · simp [h1, h2, Nat.zero_testBit]
  · simp [h1, h2]

private lemma packVec_div_pow_shift {N s : ℕ} {f : ℕ → ℕ} (hf : ∀ i < N, f i < B) :
    packVec N f / 2 ^ (s * W) = packVec N (fun i => if i + s < N then f (i + s) else 0) := by
  rw [← Nat.shiftRight_eq_div_pow]; exact packVec_shiftRight hf

private lemma packVec_shiftLeft {N s : ℕ} {f : ℕ → ℕ} (hf : ∀ i < N, f i < B)
    (hsupp : ∀ i < N, N ≤ i + s → f i = 0) :
    packVec N f <<< (s * W) = packVec N (fun i => if s ≤ i then f (i - s) else 0) := by
  have hres : ∀ i < N, (if s ≤ i then f (i - s) else 0) < B := fun i hi => by
    split_ifs with h
    · exact hf (i - s) (by omega)
    · decide
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_shiftLeft, testBit_packVec hres]
  by_cases hge : s * W ≤ r
  · simp only [decide_eq_true hge, Bool.true_and, testBit_packVec hf]
    have hW : 0 < W := by decide
    have hsub : r - s * W = (r / W - s) * W + r % W := by
      have h1 : s ≤ r / W := by
        rw [Nat.le_div_iff_mul_le hW]; exact hge
      have h2 := Nat.div_add_mod' r W
      have hmul : s * W ≤ r / W * W := Nat.mul_le_mul_right W h1
      rw [Nat.sub_mul]; omega
    have hdiv : (r - s * W) / W = r / W - s := by
      rw [hsub, add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt (Nat.mod_lt r hW), zero_add]
    have hmod : (r - s * W) % W = r % W := by
      rw [hsub, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt r hW)]
    have hsle : s ≤ r / W := (Nat.le_div_iff_mul_le hW).mpr hge
    rw [hdiv, hmod]
    by_cases h1 : r / W - s < N <;> by_cases h2 : r / W < N
    · simp [h1, h2, hsle]
    · simp only [h1, h2, ↓reduceIte]
      have hzero : f (r / W - s) = 0 := hsupp (r / W - s) h1 (by omega)
      rw [hzero, Nat.zero_testBit]
    · omega
    · simp [h1, h2]
  · simp only [decide_eq_false hge, Bool.false_and]
    have hW : 0 < W := by decide
    have hlt : r / W < s := by
      by_contra hc; push Not at hc
      exact hge ((Nat.le_div_iff_mul_le hW).mp hc)
    split_ifs with h1 h2
    · omega
    · simp
    · rfl

private lemma packVec_congr {N : ℕ} {f g : ℕ → ℕ} (h : ∀ i < N, f i = g i) :
    packVec N f = packVec N g := by
  unfold packVec; apply Finset.sum_congr rfl; intro i hi
  rw [h i (Finset.mem_range.mp hi)]

/-! ## 3. Base-3 Kronecker Identities for `top6561`, `cweights6561`, `laneMask3` -/

private def digit3 (w e : ℕ) : ℕ := (w / 3 ^ e) % 3

private def ones3 (w : ℕ) : ℕ :=
  ∑ e : Fin 8, if digit3 w e.val = 1 then 1 else 0

private lemma pow3_eq_three_pow (e : Fin 8) : pow3 e.val = 3 ^ e.val := by
  fin_cases e <;> rfl

/-- General 7-step base-3 Kronecker product lemma:
if `g e 0, g e 1, g e 2` are the three digit multipliers at coordinate `e` and the
running product stays `< B`, then `kron8` builds `packVec 6561 (fun w => init * ∏ e, g e (digit3 w e))`. -/
private lemma powB3_eq (e : Fin 8) : powB3 e.val = 2 ^ (pow3 e.val * W) := by
  have hmul3 (k : ℕ) : k * W + k * W + k * W = (3 * k) * W := by ring
  have h0 : b3_0 = 2 ^ (1 * W) := by simp [b3_0, W]
  have h1 : b3_1 = 2 ^ (3 * W) := by rw [b3_1, h0, ← pow_add, ← pow_add, hmul3]
  have h2 : b3_2 = 2 ^ (9 * W) := by rw [b3_2, h1, ← pow_add, ← pow_add, hmul3]
  have h3 : b3_3 = 2 ^ (27 * W) := by rw [b3_3, h2, ← pow_add, ← pow_add, hmul3]
  have h4 : b3_4 = 2 ^ (81 * W) := by rw [b3_4, h3, ← pow_add, ← pow_add, hmul3]
  have h5 : b3_5 = 2 ^ (243 * W) := by rw [b3_5, h4, ← pow_add, ← pow_add, hmul3]
  have h6 : b3_6 = 2 ^ (729 * W) := by rw [b3_6, h5, ← pow_add, ← pow_add, hmul3]
  have h7 : b3_7 = 2 ^ (2187 * W) := by rw [b3_7, h6, ← pow_add, ← pow_add, hmul3]
  fin_cases e <;> simp [powB3, pow3, h0, h1, h2, h3, h4, h5, h6, h7]

private lemma powB3_sq (e : Fin 8) : powB3 e.val * powB3 e.val = 2 ^ (2 * pow3 e.val * W) := by
  rw [powB3_eq e, ← pow_add]; congr 1; ring

private lemma kron8_packVec (init : ℕ) (g : ℕ → ℕ → ℕ)
    (hbnd : ∀ w < 6561, init * ∏ e : Fin 8, g e.val (digit3 w e.val) < B)
    (hstep : ∀ e acc, e < 7 →
      (fun e' a => g e' 0 * a + (g e' 1 * a) * powB3 e' + (g e' 2 * a) * (powB3 e' * powB3 e')) e acc =
      (fun e' a => g e' 0 * a + (g e' 1 * a) * powB3 e' + (g e' 2 * a) * (powB3 e' * powB3 e')) e acc) :
    kron8 (fun e acc => g e 0 * acc + (g e 1 * acc) * powB3 e + (g e 2 * acc) * (powB3 e * powB3 e)) init =
    packVec 6561 (fun w => init * ∏ e : Fin 8, g e.val (digit3 w e.val)) := by
  -- Prove by induction on `k = 0..7` that after `k` steps we have `packVec (3^k) (fun w => init * ∏ e < k, g e (digit3 w e))`!
  let F (k w : ℕ) : ℕ := init * ∏ e ∈ Finset.range k, g e (digit3 w e)
  have hF_step (k : ℕ) (hk : k < 8) (acc : ℕ) (hacc : acc = packVec (3 ^ k) (F k)) :
      g k 0 * acc + (g k 1 * acc) * powB3 k + (g k 2 * acc) * (powB3 k * powB3 k) =
      packVec (3 ^ (k + 1)) (F (k + 1)) := by
    have hp3 : pow3 k = 3 ^ k := pow3_eq_three_pow ⟨k, hk⟩
    rw [powB3_sq ⟨k, hk⟩, powB3_eq ⟨k, hk⟩, hacc, hp3]
    have hsh (c : ℕ) (d : ℕ) :
        (c * packVec (3 ^ k) (F k)) * 2 ^ (d * 3 ^ k * W) =
        ∑ r ∈ Finset.range (3 ^ k), (c * F k r) * B ^ (r + d * 3 ^ k) := by
      rw [packVec_mul_left]
      unfold packVec; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r _
      have hB : 2 ^ (d * 3 ^ k * W) = B ^ (d * 3 ^ k) := by rw [mul_comm (d * 3 ^ k) W, pow_mul]
      rw [hB, mul_assoc, ← pow_add]
    have h0 : g k 0 * packVec (3 ^ k) (F k) =
        ∑ r ∈ Finset.range (3 ^ k), (g k 0 * F k r) * B ^ (r + 0 * 3 ^ k) := by
      rw [packVec_mul_left]; unfold packVec
      apply Finset.sum_congr rfl; intro r _; simp
    have h1 := hsh (g k 1) 1
    simp only [one_mul] at h1
    have h2 := hsh (g k 2) 2
    rw [h0, h1, h2]
    unfold packVec
    have h3 : 3 ^ (k + 1) = 3 ^ k + 3 ^ k + 3 ^ k := by rw [pow_succ]; ring
    rw [h3, Finset.sum_range_add, Finset.sum_range_add]
    have hblock (d : ℕ) (hd : d < 3) :
        ∑ r ∈ Finset.range (3 ^ k), (g k d * F k r) * B ^ (r + d * 3 ^ k) =
        ∑ r ∈ Finset.range (3 ^ k), F (k + 1) (d * 3 ^ k + r) * B ^ (d * 3 ^ k + r) := by
      apply Finset.sum_congr rfl; intro r hr
      have hrlt : r < 3 ^ k := Finset.mem_range.mp hr
      rw [add_comm r (d * 3 ^ k)]
      congr 1
      simp only [F, Finset.prod_range_succ]
      have hdk : digit3 (d * 3 ^ k + r) k = d := by
        unfold digit3
        rw [add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hrlt, zero_add, Nat.mod_eq_of_lt hd]
      have hprev : ∏ e ∈ Finset.range k, g e (digit3 (d * 3 ^ k + r) e) =
          ∏ e ∈ Finset.range k, g e (digit3 r e) := by
        apply Finset.prod_congr rfl; intro e he
        have helt : e < k := Finset.mem_range.mp he
        congr 1; unfold digit3
        have hpow : 3 ^ k = 3 ^ e * 3 ^ (k - e) := by rw [← pow_add, Nat.add_sub_of_le helt.le]
        have hdiv : 3 ∣ 3 ^ (k - e) := dvd_pow_self 3 (by omega)
        obtain ⟨q, hq⟩ := hdiv
        rw [hpow, show d * (3 ^ e * 3 ^ (k - e)) + r = r + (d * (3 * q)) * 3 ^ e by rw [hq]; ring,
            Nat.add_mul_div_right _ _ (by positivity), show d * (3 * q) = 3 * (d * q) by ring,
            Nat.add_mul_mod_self_left]
      rw [hdk, hprev]; ring
    have hb0 := hblock 0 (by decide)
    have hb1 := hblock 1 (by decide)
    have hb2 := hblock 2 (by decide)
    simp only [zero_mul, add_zero, zero_add, one_mul] at hb0 hb1 ⊢
    rw [hb0, hb1, show 3 ^ k + 3 ^ k = 2 * 3 ^ k by ring, hb2]
  have hinit : init = packVec (3 ^ 0) (F 0) := by simp [packVec, F]
  have s1 := hF_step 0 (by decide) init hinit
  have s2 := hF_step 1 (by decide) (packVec (3 ^ 1) (F 1)) rfl
  have s3 := hF_step 2 (by decide) (packVec (3 ^ 2) (F 2)) rfl
  have s4 := hF_step 3 (by decide) (packVec (3 ^ 3) (F 3)) rfl
  have s5 := hF_step 4 (by decide) (packVec (3 ^ 4) (F 4)) rfl
  have s6 := hF_step 5 (by decide) (packVec (3 ^ 5) (F 5)) rfl
  have s7 := hF_step 6 (by decide) (packVec (3 ^ 6) (F 6)) rfl
  have s8 := hF_step 7 (by decide) (packVec (3 ^ 7) (F 7)) rfl
  change kron8 _ init = _
  unfold kron8; dsimp only
  rw [s1, s2, s3, s4, s5, s6, s7, s8]
  change packVec 6561 (F 8) = _
  apply packVec_congr; intro w _
  dsimp only [F]
  rw [Fin.prod_univ_eq_prod_range (fun e => g e (digit3 w e))]

private lemma top6561_eq : top6561 = packVec 6561 (fun _ => Tguard) := by
  have h := kron8_packVec Tguard (fun _ _ => 1)
    (fun _ _ => by simp; decide) (fun _ _ _ => rfl)
  have hrew : top6561 = kron8 (fun e acc => 1 * acc + (1 * acc) * powB3 e + (1 * acc) * (powB3 e * powB3 e)) Tguard := by
    have hs : (fun e acc => let p := powB3 e; acc + acc * p + acc * (p * p)) =
        (fun e acc => 1 * acc + (1 * acc) * powB3 e + (1 * acc) * (powB3 e * powB3 e)) := by
      funext e acc; simp only [one_mul]
    unfold top6561; rw [hs]
  rw [hrew, h]
  apply packVec_congr; intro w _; simp

private lemma cweights6561_eq : cweights6561 = packVec 6561 (fun w => 2 ^ ones3 w) := by
  let g : ℕ → ℕ → ℕ := fun _ d => if d = 1 then 2 else 1
  have h := kron8_packVec 1 g
    (fun w _ => by
      have hle : ∏ e : Fin 8, g e.val (digit3 w e.val) ≤ ∏ _e : Fin 8, 2 :=
        Finset.prod_le_prod' fun e _ => by simp only [g]; split_ifs <;> omega
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
      exact lt_of_le_of_lt (by simpa using hle) (by decide))
    (fun _ _ _ => rfl)
  have hrew : cweights6561 =
      kron8 (fun e acc => g e 0 * acc + (g e 1 * acc) * powB3 e + (g e 2 * acc) * (powB3 e * powB3 e)) 1 := by
    have hs : (fun e acc => let p := powB3 e; acc + (acc + acc) * p + acc * (p * p)) =
        (fun e acc => g e 0 * acc + (g e 1 * acc) * powB3 e + (g e 2 * acc) * (powB3 e * powB3 e)) := by
      funext e acc; simp only [g, zero_ne_one, ↓reduceIte, one_mul, two_mul, OfNat.ofNat_ne_one]
    unfold cweights6561; rw [hs]
  rw [hrew, h]
  apply packVec_congr; intro w _
  simp only [one_mul, ones3, Finset.prod_pow_eq_pow_sum]
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl; intro e _
  simp only [g]; split_ifs <;> simp

/-! ## 4. Soundness of `allLe6561` (SWAR Borrow-Free Lane Comparison) -/

private lemma allLe6561_sound {f g : ℕ → ℕ}
    (hf : ∀ i < 6561, f i < Tguard) (hg : ∀ i < 6561, g i < Tguard)
    (hchk : allLe6561 (packVec 6561 f) (packVec 6561 g) = true) :
    ∀ i < 6561, f i ≤ g i := by
  classical
  have hTltB : Tguard < B := by decide
  have hsum : packVec 6561 g + top6561 = packVec 6561 (fun i => g i + Tguard) := by
    rw [top6561_eq, packVec_add]
  have hgtB : ∀ i < 6561, g i + Tguard < B := fun i hi => by
    have := hg i hi; rw [pow_W_eq]; omega
  have hftB : ∀ i < 6561, f i < B := fun i hi => lt_trans (hf i hi) hTltB
  simp only [allLe6561, beq_iff_eq, hsum] at hchk
  by_contra hnot
  push Not at hnot
  -- Pick minimal violating index `i0 < 6561` with `g i0 < f i0`!
  let i0 := Nat.find hnot
  have hi0_spec : i0 < 6561 ∧ g i0 < f i0 := Nat.find_spec hnot
  have hi0_lt : i0 < 6561 := hi0_spec.1
  have hviol : g i0 < f i0 := hi0_spec.2
  have hmin : ∀ j < i0, f j ≤ g j := fun j hj => by
    by_contra hc; push Not at hc
    exact Nat.find_min hnot hj ⟨lt_trans hj hi0_lt, hc⟩
  set P := packVec 6561 (fun i => g i + Tguard)
  set Q := packVec 6561 f
  -- First, `P ≥ Q` (otherwise `P - Q = 0`, contradicting `0 &&& top6561 = top6561`!).
  have hPQ : Q ≤ P := by
    by_contra hlt; push Not at hlt
    have h0 : P - Q = 0 := Nat.sub_eq_zero_of_le hlt.le
    rw [h0, Nat.zero_and] at hchk
    have hpos : 0 < top6561 := by
      rw [top6561_eq]; unfold packVec
      have hmem : (0 : ℕ) ∈ Finset.range 6561 := Finset.mem_range.mpr (by decide)
      exact lt_of_lt_of_le (by decide : 0 < Tguard * B ^ 0)
        (Finset.single_le_sum (f := fun i => Tguard * B ^ i) (fun _ _ => Nat.zero_le _) hmem)
    omega
  -- Split `P` and `Q` at `i0` and `i0 + 1`!
  set D := P - Q
  have hPsp := packVec_split 6561 i0 hi0_lt.le (fun i => g i + Tguard)
  have hQsp := packVec_split 6561 i0 hi0_lt.le f
  have hP1 := packVec_split 6561 (i0 + 1) hi0_lt (fun i => g i + Tguard)
  have hQ1 := packVec_split 6561 (i0 + 1) hi0_lt f
  have hL_le : packVec i0 f ≤ packVec i0 (fun i => g i + Tguard) := by
    unfold packVec; apply Finset.sum_le_sum; intro j hj
    have hj' : j < i0 := Finset.mem_range.mp hj
    exact Nat.mul_le_mul_right _ (Nat.le_trans (hmin j hj') (Nat.le_add_right _ _))
  have hL_lt : packVec i0 (fun i => g i + Tguard) < B ^ i0 :=
    packVec_lt fun j hj => hgtB j (lt_trans hj hi0_lt)
  set L1 := packVec i0 (fun i => g i + Tguard)
  set L2 := packVec i0 f
  set H1 := ∑ j ∈ Finset.range (6561 - (i0 + 1)), (g (i0 + 1 + j) + Tguard) * B ^ j
  set H2 := ∑ j ∈ Finset.range (6561 - (i0 + 1)), f (i0 + 1 + j) * B ^ j
  have hP_eq : P = L1 + (g i0 + Tguard) * B ^ i0 + H1 * B ^ (i0 + 1) := by
    change packVec 6561 (fun i => g i + Tguard) = _
    rw [hP1]; unfold packVec; rw [Finset.sum_range_succ]; rfl
  have hQ_eq : Q = L2 + f i0 * B ^ i0 + H2 * B ^ (i0 + 1) := by
    change packVec 6561 f = _
    rw [hQ1]; unfold packVec; rw [Finset.sum_range_succ]; rfl
  have hfi0_le : f i0 ≤ g i0 + Tguard := by have := hf i0 hi0_lt; omega
  have hdiff_lt : g i0 + Tguard - f i0 < Tguard := by omega
  have hH_le : H2 ≤ H1 := by
    by_contra hc; push Not at hc
    have h1 : (H1 + 1) * B ^ (i0 + 1) ≤ H2 * B ^ (i0 + 1) := Nat.mul_le_mul_right _ hc
    have hlow : L1 + (g i0 + Tguard) * B ^ i0 < B ^ (i0 + 1) := by
      have : L1 + (g i0 + Tguard) * B ^ i0 < B ^ i0 + (g i0 + Tguard) * B ^ i0 :=
        Nat.add_lt_add_right hL_lt _
      have h2 : B ^ i0 + (g i0 + Tguard) * B ^ i0 = (g i0 + Tguard + 1) * B ^ i0 := by ring
      have h3 : (g i0 + Tguard + 1) * B ^ i0 ≤ B * B ^ i0 := Nat.mul_le_mul_right _ (hgtB i0 hi0_lt)
      have h4 : B * B ^ i0 = B ^ (i0 + 1) := by rw [pow_succ, mul_comm]
      omega
    have h5 : (H1 + 1) * B ^ (i0 + 1) = B ^ (i0 + 1) + H1 * B ^ (i0 + 1) := by ring
    omega
  have hD_eq : D = (L1 - L2) + (g i0 + Tguard - f i0) * B ^ i0 + (H1 - H2) * B ^ (i0 + 1) := by
    have hadd : Q + ((L1 - L2) + (g i0 + Tguard - f i0) * B ^ i0 + (H1 - H2) * B ^ (i0 + 1)) = P := by
      rw [hP_eq, hQ_eq]
      have a1 : L2 + (L1 - L2) = L1 := Nat.add_sub_of_le hL_le
      have a2 : f i0 * B ^ i0 + (g i0 + Tguard - f i0) * B ^ i0 = (g i0 + Tguard) * B ^ i0 := by
        rw [← add_mul, Nat.add_sub_of_le hfi0_le]
      have a3 : H2 * B ^ (i0 + 1) + (H1 - H2) * B ^ (i0 + 1) = H1 * B ^ (i0 + 1) := by
        rw [← add_mul, Nat.add_sub_of_le hH_le]
      linarith
    exact (Nat.sub_eq_of_eq_add' hadd.symm)
  -- Now inspect bit `i0 * W + (W - 1)` of `D &&& top6561 = top6561`!
  have hbit_eq := congrArg (fun x => x.testBit (i0 * W + (W - 1))) hchk
  rw [Nat.testBit_and, top6561_eq, testBit_packVec (fun _ _ => hTltB)] at hbit_eq
  have hdivW : (i0 * W + (W - 1)) / W = i0 := by
    rw [add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by decide), zero_add]
  have hmodW : (i0 * W + (W - 1)) % W = W - 1 := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by decide)]
  rw [hdivW, hmodW, if_pos hi0_lt, Nat.testBit_two_pow_self, Bool.and_true] at hbit_eq
  -- Compute `D.testBit (i0 * W + (W - 1))` directly: it is `false`!
  have hD_div : D / B ^ i0 = (g i0 + Tguard - f i0) + (H1 - H2) * B := by
    rw [hD_eq, pow_succ, show (H1 - H2) * (B ^ i0 * B) = ((H1 - H2) * B) * B ^ i0 by ring,
        add_assoc, ← add_mul, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le L1 L2) hL_lt), zero_add]
  have hD_bit : D.testBit (i0 * W + (W - 1)) = false := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul,
        show 2 ^ (i0 * W) = B ^ i0 by rw [mul_comm, pow_mul], hD_div, pow_W_eq]
    rw [show (H1 - H2) * (2 * Tguard) = (2 * (H1 - H2)) * Tguard by ring,
        Nat.add_mul_div_right _ _ (by decide : 0 < Tguard),
        Nat.div_eq_of_lt hdiff_lt, zero_add, Nat.and_comm 1, Nat.and_one_is_mod]
    simp
  rw [hD_bit] at hbit_eq
  exact Bool.false_ne_true hbit_eq

/-! ## 5. Degree-1 Packing (`pack1`), Splits, Multiplication, and `K3Wit` -/

private def idx3Bool (u : Fin 8 → Bool) : ℕ :=
  ∑ e : Fin 8, (if u e then 1 else 0) * 3 ^ e.val

private lemma idx3Bool_lt (u : Fin 8 → Bool) : idx3Bool u < 3281 := by
  have hle : idx3Bool u ≤ ∑ e : Fin 8, 3 ^ e.val :=
    Finset.sum_le_sum fun e _ => by cases u e <;> simp
  have hsum : ∑ e : Fin 8, 3 ^ e.val = 3280 := by decide
  omega

private lemma digit3_idx3Bool (u : Fin 8 → Bool) (e : Fin 8) :
    digit3 (idx3Bool u) e.val = if u e then 1 else 0 := by
  unfold idx3Bool digit3
  have h1 : ∀ k : Fin 8, ((if u k then 1 else 0) * 3 ^ k.val) = (if u k then 3 ^ k.val else 0) :=
    fun k => by cases u k <;> simp
  -- Split `Fin 8` into `k < e`, `k = e`, `k > e` via `Fin.sum_univ_eq_sum_range`!
  let d : ℕ → ℕ := fun k => if h : k < 8 then (if u ⟨k, h⟩ then 1 else 0) else 0
  have hsum_range : ∑ k : Fin 8, (if u k then 1 else 0) * 3 ^ k.val =
      ∑ k ∈ Finset.range 8, d k * 3 ^ k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => d k * 3 ^ k)]
    apply Finset.sum_congr rfl; intro k _
    simp [d, k.isLt]
  rw [hsum_range]
  have hd_lt : ∀ k < 8, d k < 3 := fun k hk => by simp only [d, dif_pos hk]; cases u ⟨k, hk⟩ <;> decide
  have hrange7 : Finset.range 8 = Finset.range (e.val + (1 + (8 - (e.val + 1)))) := by congr 1; omega
  rw [hrange7, Finset.sum_range_add, Finset.sum_range_add]
  have hlo_all : ∀ m ≤ 8, ∑ x ∈ Finset.range m, d x * 3 ^ x < 3 ^ m := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ]
      have h1' : ∑ x ∈ Finset.range m, d x * 3 ^ x < 3 ^ m := ih (by omega)
      have hdm : d m ≤ 2 := by have := hd_lt m (by omega); omega
      have h2' : d m * 3 ^ m ≤ 2 * 3 ^ m := Nat.mul_le_mul_right _ hdm
      rw [pow_succ]; omega
  have hlo_lt : ∑ x ∈ Finset.range e.val, d x * 3 ^ x < 3 ^ e.val := hlo_all e.val (by omega)
  simp only [Finset.range_one, Finset.sum_singleton, add_zero]
  have hhi_eq : ∑ x ∈ Finset.range (8 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ (e.val + 1 + x) =
      (∑ x ∈ Finset.range (8 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ x * 3) * 3 ^ e.val := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _
    rw [pow_add, pow_add, pow_one]; ring
  rw [show ∑ x ∈ Finset.range (8 - (e.val + 1)), d (e.val + (1 + x)) * 3 ^ (e.val + (1 + x)) =
      ∑ x ∈ Finset.range (8 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ (e.val + 1 + x) from
      Finset.sum_congr rfl fun x _ => by rw [add_assoc], hhi_eq, ← add_mul,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo_lt, zero_add]
  have h3mul : ∑ x ∈ Finset.range (8 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ x * 3 =
      (∑ x ∈ Finset.range (8 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ x) * 3 := by
    rw [Finset.sum_mul]
  rw [h3mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hd_lt e.val e.isLt)]
  simp [d, e.isLt]

private lemma idx3Bool_inj : Function.Injective idx3Bool := by
  intro u v h
  funext e
  have hd := congrArg (fun x => digit3 x e.val) h
  rw [digit3_idx3Bool, digit3_idx3Bool] at hd
  cases hu : u e <;> cases hv : v e <;> simp [hu, hv] at hd ⊢

private def embed1 (f : (Fin 8 → Bool) → ℕ) (w : ℕ) : ℕ :=
  if h : ∀ e : Fin 8, digit3 w e.val < 2 then
    f (fun e => digit3 w e.val == 1)
  else 0

private lemma digit3_lt_three (w e : ℕ) : digit3 w e < 3 := Nat.mod_lt _ (by decide)

private lemma eq_idx3Bool_of_digits_lt_two {w : ℕ} (hw : w < 6561) (h : ∀ e : Fin 8, digit3 w e.val < 2) :
    w = idx3Bool (fun e => digit3 w e.val == 1) := by
  -- Every `w < 3^7` equals `∑ e : Fin 8, digit3 w e * 3^e`!
  have hbase3 : ∀ (k n : ℕ), n < 3 ^ k → n = ∑ e ∈ Finset.range k, digit3 n e * 3 ^ e := by
    intro k; induction k with
    | zero => intro n hn; simp at hn; simp [hn]
    | succ k ih =>
      intro n hn
      have hdiv_lt : n / 3 < 3 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]; exact hn
      have hrec := ih (n / 3) hdiv_lt
      rw [Finset.sum_range_succ']
      simp only [digit3, pow_zero, Nat.div_one, mul_one]
      have hshift : ∑ x ∈ Finset.range k, (n / 3 ^ (x + 1) % 3) * 3 ^ (x + 1) =
          3 * ∑ x ∈ Finset.range k, digit3 (n / 3) x * 3 ^ x := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
        unfold digit3
        rw [pow_succ', Nat.div_div_eq_div_mul, mul_comm 3 (3 ^ x)]; ring
      rw [hshift, ← hrec, Nat.div_add_mod]
  conv_lhs => rw [hbase3 8 w hw, ← Fin.sum_univ_eq_sum_range (fun e => digit3 w e * 3 ^ e)]
  unfold idx3Bool
  apply Finset.sum_congr rfl; intro e _
  have he := h e
  rcases (by omega : digit3 w e.val = 0 ∨ digit3 w e.val = 1) with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma embed1_idx3Bool (f : (Fin 8 → Bool) → ℕ) (u : Fin 8 → Bool) :
    embed1 f (idx3Bool u) = f u := by
  unfold embed1
  have h : ∀ e : Fin 8, digit3 (idx3Bool u) e.val < 2 := fun e => by
    rw [digit3_idx3Bool]; cases u e <;> decide
  rw [dif_pos h]
  congr 1; funext e; rw [digit3_idx3Bool]; cases u e <;> rfl

private lemma embed1_le {f : (Fin 8 → Bool) → ℕ} {M : ℕ} (hf : ∀ u, f u ≤ M) (w : ℕ) :
    embed1 f w ≤ M := by
  unfold embed1; split_ifs; exact hf _; exact Nat.zero_le _

private def pack1 (f : (Fin 8 → Bool) → ℕ) : ℕ :=
  packVec 6561 (embed1 f)

private lemma pack1_eq_sum (f : (Fin 8 → Bool) → ℕ) :
    pack1 f = ∑ u : Fin 8 → Bool, f u * B ^ idx3Bool u := by
  unfold pack1 packVec
  have hsub : Finset.image idx3Bool Finset.univ ⊆ Finset.range 6561 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩
    exact Finset.mem_range.mpr (lt_trans (idx3Bool_lt u) (by decide))
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun u _ v _ h => idx3Bool_inj h)]
    apply Finset.sum_congr rfl; intro u _; rw [embed1_idx3Bool]
  · intro w hw hnot
    have hfail : ¬ (∀ e : Fin 8, digit3 w e.val < 2) := by
      intro hall
      apply hnot
      refine Finset.mem_image.mpr ⟨fun e => digit3 w e.val == 1, Finset.mem_univ _, ?_⟩
      exact (eq_idx3Bool_of_digits_lt_two (Finset.mem_range.mp hw) hall).symm
    rw [embed1, dif_neg hfail]; simp

private lemma pack1_add (f g : (Fin 8 → Bool) → ℕ) :
    pack1 f + pack1 g = pack1 (fun u => f u + g u) := by
  rw [pack1_eq_sum, pack1_eq_sum, pack1_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro u _; ring

private lemma pack1_mul_left (c : ℕ) (f : (Fin 8 → Bool) → ℕ) :
    c * pack1 f = pack1 (fun u => c * f u) := by
  rw [pack1_eq_sum, pack1_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _; ring

private lemma laneMask3_eq (k : Fin 8) :
    laneMask3 k.val = packVec 6561 (fun w =>
      if (∀ e : Fin 8, digit3 w e.val < 2) ∧ digit3 w k.val = 0 then B - 1 else 0) := by
  let g : ℕ → ℕ → ℕ := fun e d => if d = 0 then 1 else if d = 1 ∧ e ≠ k.val then 1 else 0
  have h := kron8_packVec (B - 1) g
    (fun w _ => by
      have hle : ∏ e : Fin 8, g e.val (digit3 w e.val) ≤ 1 := by
        calc ∏ e : Fin 8, g e.val (digit3 w e.val) ≤ ∏ _e : Fin 8, 1 :=
              Finset.prod_le_prod' fun e _ => by simp only [g]; split_ifs <;> omega
          _ = 1 := by simp
      have hB0 : 0 < B := by decide
      have := Nat.mul_le_mul_left (B - 1) hle
      omega)
    (fun _ _ _ => rfl)
  have hrew : laneMask3 k.val =
      kron8 (fun e acc => g e 0 * acc + (g e 1 * acc) * powB3 e + (g e 2 * acc) * (powB3 e * powB3 e)) (B - 1) := by
    have hstep_eq : (fun e acc => if e == k.val then acc else acc + acc * powB3 e) =
        (fun e acc => g e 0 * acc + (g e 1 * acc) * powB3 e + (g e 2 * acc) * (powB3 e * powB3 e)) := by
      funext e acc
      by_cases he : e = k.val <;> simp [g, he]
    unfold laneMask3; rw [hstep_eq]
  rw [hrew, h]
  apply packVec_congr; intro w _
  by_cases hcond : (∀ e : Fin 8, digit3 w e.val < 2) ∧ digit3 w k.val = 0
  · rw [if_pos hcond]
    have hp1 : ∏ e : Fin 8, g e.val (digit3 w e.val) = 1 := by
      apply Finset.prod_eq_one; intro e _
      have := hcond.1 e
      by_cases he0 : digit3 w e.val = 0
      · simp [g, he0]
      · have he1 : digit3 w e.val = 1 := by omega
        have hne : e.val ≠ k.val := fun h => he0 (h ▸ hcond.2)
        simp [g, he1, hne]
    rw [hp1, mul_one]
  · rw [if_neg hcond]
    have hex : ∃ e : Fin 8, g e.val (digit3 w e.val) = 0 := by
      by_cases hall : ∀ e : Fin 8, digit3 w e.val < 2
      · have hne : digit3 w k.val ≠ 0 := fun h => hcond ⟨hall, h⟩
        refine ⟨k, ?_⟩; simp [g, hne]
      · push Not at hall; obtain ⟨e, he⟩ := hall
        have he2 : digit3 w e.val = 2 := by have := digit3_lt_three w e.val; omega
        refine ⟨e, ?_⟩; simp [g, he2]
    obtain ⟨e, he⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ e) he, mul_zero]

private lemma getMask_eq (k : Fin 8) : getMask k.val = laneMask3 k.val := by
  fin_cases k <;> rfl

private def splitLFun (k : Fin 8) (f : (Fin 8 → Bool) → ℕ) (u : Fin 8 → Bool) : ℕ :=
  if u k then f (Function.update u k false) + f u else 2 * f u

private def splitRFun (k : Fin 8) (f : (Fin 8 → Bool) → ℕ) (u : Fin 8 → Bool) : ℕ :=
  if u k then 2 * f u else f u + f (Function.update u k true)

private lemma splitL_pack1 {k : Fin 8} {f : (Fin 8 → Bool) → ℕ}
    (hf : ∀ u, f u < Tguard) :
    splitL k.val (pack1 f) = pack1 (splitLFun k f) := by
  have hltB : ∀ w < 6561, embed1 f w < B := fun w _ =>
    lt_of_le_of_lt (embed1_le (fun u => (hf u).le) w) (by decide)
  have hmk : getMask k.val = packVec 6561 (fun w =>
      if ((∀ e : Fin 8, digit3 w e.val < 2) && (digit3 w k.val == 0)) then B - 1 else 0) := by
    rw [getMask_eq, laneMask3_eq]
    apply packVec_congr; intro w _; simp
  unfold splitL
  rw [hmk, powB3_eq k, pow3_eq_three_pow k]
  -- Evaluate `a = pack1 f &&& mask`!
  have ha : pack1 f &&& packVec 6561 (fun w =>
      if ((∀ e : Fin 8, digit3 w e.val < 2) && (digit3 w k.val == 0)) then B - 1 else 0) =
      pack1 (fun u => if u k then 0 else f u) := by
    unfold pack1
    rw [packVec_land_mask hltB]
    apply packVec_congr; intro w _
    unfold embed1
    by_cases hall : ∀ e : Fin 8, digit3 w e.val < 2
    · by_cases hk0 : digit3 w k.val = 0
      · have hcond : (decide (∀ e : Fin 8, digit3 w e.val < 2) && (digit3 w k.val == 0)) = true := by
          simp [hall, hk0]
        rw [if_pos hcond, dif_pos hall, dif_pos hall]
        have hk0' : (digit3 w k.val == 1) = false := by rw [hk0]; rfl
        simp [hk0']
      · have hcond : (decide (∀ e : Fin 8, digit3 w e.val < 2) && (digit3 w k.val == 0)) = false := by
          simp [hall, hk0]
        rw [if_neg (by rw [hcond]; decide), dif_pos hall]
        have hk1 : digit3 w k.val = 1 := by have := hall k; omega
        simp [hk1]
    · have hcond : (decide (∀ e : Fin 8, digit3 w e.val < 2) && (digit3 w k.val == 0)) = false := by
        rw [decide_eq_false hall]; rfl
      rw [if_neg (by rw [hcond]; decide), dif_neg hall]
  -- Evaluate `b = (pack1 f >>> (3^k * W)) &&& mask`!
  have hb : (pack1 f / 2 ^ (3 ^ k.val * W)) &&& packVec 6561 (fun w =>
      if ((∀ e : Fin 8, digit3 w e.val < 2) && (digit3 w k.val == 0)) then B - 1 else 0) =
      pack1 (fun u => if u k then 0 else f (Function.update u k true)) := by
    unfold pack1
    rw [packVec_div_pow_shift hltB, packVec_land_mask]
    · apply packVec_congr; intro w hw
      by_cases hcond : (∀ e : Fin 8, digit3 w e.val < 2) ∧ digit3 w k.val = 0
      · have hcondB : ((∀ e : Fin 8, digit3 w e.val < 2) && (digit3 w k.val == 0)) = true := by
          simp [hcond]
        rw [if_pos hcondB]
        have hw_eq := eq_idx3Bool_of_digits_lt_two hw hcond.1
        set u : Fin 8 → Bool := fun e => digit3 w e.val == 1
        have huk : u k = false := by simp [u, hcond.2]
        have hidx_add : w + 3 ^ k.val = idx3Bool (Function.update u k true) := by
          rw [hw_eq]; unfold idx3Bool
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hrest : ∑ x ∈ Finset.univ.erase k, (if Function.update u k true x then 1 else 0) * 3 ^ x.val =
              ∑ x ∈ Finset.univ.erase k, (if u x then 1 else 0) * 3 ^ x.val :=
            Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
          rw [hrest, Function.update_self, huk]; simp; ring
        have hlt_add : w + 3 ^ k.val < 6561 := by
          rw [hidx_add]; exact lt_trans (idx3Bool_lt _) (by decide)
        rw [if_pos hlt_add, hidx_add, embed1_idx3Bool, hw_eq, embed1_idx3Bool]
        simp [huk]
      · have hcondB : ((∀ e : Fin 8, digit3 w e.val < 2) && (digit3 w k.val == 0)) = false := by
          cases hbv : (decide (∀ e : Fin 8, digit3 w e.val < 2) && (digit3 w k.val == 0))
          · rfl
          · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbv; exact hcond hbv
        rw [if_neg (by rw [hcondB]; decide)]
        unfold embed1
        split_ifs with h1
        · have hne : digit3 w k.val ≠ 0 := fun h0 => hcond ⟨h1, h0⟩
          have hk1 : digit3 w k.val = 1 := by have := h1 k; omega
          simp [hk1]
        · rfl
    · intro i _; split_ifs with h; exact hltB _ h; decide
  dsimp only
  rw [ha, hb]
  -- Combine `(a + a) + ((a + b) <<< (3^k * W))` via `pack1_eq_sum`!
  rw [pack1_add, pack1_add, pack1_eq_sum, pack1_eq_sum]
  have hB : 2 ^ (3 ^ k.val * W) = B ^ (3 ^ k.val) := by rw [mul_comm, pow_mul]
  rw [hB, Finset.sum_mul, pack1_eq_sum]
  -- Split `Fin 8 → Bool` by `u k = false` vs `u k = true`!
  have hS1 : ∑ u : Fin 8 → Bool, ((if u k then 0 else f u) + (if u k then 0 else f u)) * B ^ idx3Bool u =
      ∑ u : Fin 8 → Bool, if u k then 0 else (2 * f u) * B ^ idx3Bool u := by
    apply Finset.sum_congr rfl; intro u _; cases u k <;> simp [two_mul]
  have hS2 : ∑ u : Fin 8 → Bool, ((if u k then 0 else f u) + (if u k then 0 else f (Function.update u k true))) *
        B ^ idx3Bool u * B ^ 3 ^ k.val =
      ∑ u : Fin 8 → Bool, if u k then (f (Function.update u k false) + f u) * B ^ idx3Bool u else 0 := by
    let fl : (Fin 8 → Bool) ≃ (Fin 8 → Bool) :=
      { toFun := fun u => Function.update u k (!u k)
        invFun := fun u => Function.update u k (!u k)
        left_inv := fun u => by ext i; by_cases hi : i = k <;> simp [hi]
        right_inv := fun u => by ext i; by_cases hi : i = k <;> simp [hi] }
    rw [← Equiv.sum_comp fl]
    apply Finset.sum_congr rfl; intro u _
    simp only [fl, Equiv.coe_fn_mk]
    cases huk : u k
    · simp [huk]
    · simp only [Bool.not_true, Function.update_self, Bool.false_eq_true, ↓reduceIte]
      have hupd : Function.update (Function.update u k false) k true = u := by
        ext i; by_cases hi : i = k <;> simp [hi, huk]
      rw [hupd, mul_assoc, ← pow_add]
      have hidx : idx3Bool (Function.update u k false) + 3 ^ k.val = idx3Bool u := by
        unfold idx3Bool
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hrest : ∑ x ∈ Finset.univ.erase k, (if Function.update u k false x then 1 else 0) * 3 ^ x.val =
            ∑ x ∈ Finset.univ.erase k, (if u x then 1 else 0) * 3 ^ x.val :=
          Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        rw [hrest, Function.update_self, huk]; simp; ring
      rw [hidx]
  rw [hS1, hS2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro u _
  unfold splitLFun; cases u k <;> simp

private lemma splitR_pack1 {k : Fin 8} {f : (Fin 8 → Bool) → ℕ}
    (hf : ∀ u, f u < Tguard) :
    splitR k.val (pack1 f) = pack1 (splitRFun k f) := by
  have hltB : ∀ w < 6561, embed1 f w < B := fun w _ =>
    lt_of_le_of_lt (embed1_le (fun u => (hf u).le) w) (by decide)
  have hmk : getMask k.val = packVec 6561 (fun w =>
      if ((∀ e : Fin 8, digit3 w e.val < 2) && (digit3 w k.val == 0)) then B - 1 else 0) := by
    rw [getMask_eq, laneMask3_eq]
    apply packVec_congr; intro w _; simp
  unfold splitR
  rw [hmk, powB3_eq k, pow3_eq_three_pow k]
  have ha : pack1 f &&& packVec 6561 (fun w =>
      if ((∀ e : Fin 8, digit3 w e.val < 2) && (digit3 w k.val == 0)) then B - 1 else 0) =
      pack1 (fun u => if u k then 0 else f u) := by
    unfold pack1
    rw [packVec_land_mask hltB]
    apply packVec_congr; intro w _
    unfold embed1
    by_cases hall : ∀ e : Fin 8, digit3 w e.val < 2
    · by_cases hk0 : digit3 w k.val = 0
      · have hcond : (decide (∀ e : Fin 8, digit3 w e.val < 2) && (digit3 w k.val == 0)) = true := by
          simp [hall, hk0]
        rw [if_pos hcond, dif_pos hall, dif_pos hall]
        have hk0' : (digit3 w k.val == 1) = false := by rw [hk0]; rfl
        simp [hk0']
      · have hcond : (decide (∀ e : Fin 8, digit3 w e.val < 2) && (digit3 w k.val == 0)) = false := by
          simp [hall, hk0]
        rw [if_neg (by rw [hcond]; decide), dif_pos hall]
        have hk1 : digit3 w k.val = 1 := by have := hall k; omega
        simp [hk1]
    · have hcond : (decide (∀ e : Fin 8, digit3 w e.val < 2) && (digit3 w k.val == 0)) = false := by
        rw [decide_eq_false hall]; rfl
      rw [if_neg (by rw [hcond]; decide), dif_neg hall]
  have hb : (pack1 f / 2 ^ (3 ^ k.val * W)) &&& packVec 6561 (fun w =>
      if ((∀ e : Fin 8, digit3 w e.val < 2) && (digit3 w k.val == 0)) then B - 1 else 0) =
      pack1 (fun u => if u k then 0 else f (Function.update u k true)) := by
    unfold pack1
    rw [packVec_div_pow_shift hltB, packVec_land_mask]
    · apply packVec_congr; intro w hw
      by_cases hcond : (∀ e : Fin 8, digit3 w e.val < 2) ∧ digit3 w k.val = 0
      · have hcondB : ((∀ e : Fin 8, digit3 w e.val < 2) && (digit3 w k.val == 0)) = true := by
          simp [hcond]
        rw [if_pos hcondB]
        have hw_eq := eq_idx3Bool_of_digits_lt_two hw hcond.1
        set u : Fin 8 → Bool := fun e => digit3 w e.val == 1
        have huk : u k = false := by simp [u, hcond.2]
        have hidx_add : w + 3 ^ k.val = idx3Bool (Function.update u k true) := by
          rw [hw_eq]; unfold idx3Bool
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hrest : ∑ x ∈ Finset.univ.erase k, (if Function.update u k true x then 1 else 0) * 3 ^ x.val =
              ∑ x ∈ Finset.univ.erase k, (if u x then 1 else 0) * 3 ^ x.val :=
            Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
          rw [hrest, Function.update_self, huk]; simp; ring
        have hlt_add : w + 3 ^ k.val < 6561 := by
          rw [hidx_add]; exact lt_trans (idx3Bool_lt _) (by decide)
        rw [if_pos hlt_add, hidx_add, embed1_idx3Bool, hw_eq, embed1_idx3Bool]
        simp [huk]
      · have hcondB : ((∀ e : Fin 8, digit3 w e.val < 2) && (digit3 w k.val == 0)) = false := by
          cases hbv : (decide (∀ e : Fin 8, digit3 w e.val < 2) && (digit3 w k.val == 0))
          · rfl
          · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbv; exact hcond hbv
        rw [if_neg (by rw [hcondB]; decide)]
        unfold embed1
        split_ifs with h1
        · have hne : digit3 w k.val ≠ 0 := fun h0 => hcond ⟨h1, h0⟩
          have hk1 : digit3 w k.val = 1 := by have := h1 k; omega
          simp [hk1]
        · rfl
    · intro i _; split_ifs with h; exact hltB _ h; decide
  dsimp only
  rw [ha, hb]
  rw [pack1_add, pack1_add, pack1_eq_sum, pack1_eq_sum]
  have hB : 2 ^ (3 ^ k.val * W) = B ^ (3 ^ k.val) := by rw [mul_comm, pow_mul]
  rw [hB, Finset.sum_mul, pack1_eq_sum]
  have hS1 : ∑ u : Fin 8 → Bool, ((if u k then 0 else f u) + (if u k then 0 else f (Function.update u k true))) * B ^ idx3Bool u =
      ∑ u : Fin 8 → Bool, if u k then 0 else (f u + f (Function.update u k true)) * B ^ idx3Bool u := by
    apply Finset.sum_congr rfl; intro u _; cases u k <;> simp
  have hS2 : ∑ u : Fin 8 → Bool, ((if u k then 0 else f (Function.update u k true)) + (if u k then 0 else f (Function.update u k true))) *
        B ^ idx3Bool u * B ^ 3 ^ k.val =
      ∑ u : Fin 8 → Bool, if u k then (2 * f u) * B ^ idx3Bool u else 0 := by
    let fl : (Fin 8 → Bool) ≃ (Fin 8 → Bool) :=
      { toFun := fun u => Function.update u k (!u k)
        invFun := fun u => Function.update u k (!u k)
        left_inv := fun u => by ext i; by_cases hi : i = k <;> simp [hi]
        right_inv := fun u => by ext i; by_cases hi : i = k <;> simp [hi] }
    rw [← Equiv.sum_comp fl]
    apply Finset.sum_congr rfl; intro u _
    simp only [fl, Equiv.coe_fn_mk]
    cases huk : u k
    · simp [huk]
    · simp only [Bool.not_true, Function.update_self, Bool.false_eq_true, ↓reduceIte]
      have hupd : Function.update (Function.update u k false) k true = u := by
        ext i; by_cases hi : i = k <;> simp [hi, huk]
      rw [hupd, mul_assoc, ← pow_add, ← two_mul]
      have hidx : idx3Bool (Function.update u k false) + 3 ^ k.val = idx3Bool u := by
        unfold idx3Bool
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hrest : ∑ x ∈ Finset.univ.erase k, (if Function.update u k false x then 1 else 0) * 3 ^ x.val =
            ∑ x ∈ Finset.univ.erase k, (if u x then 1 else 0) * 3 ^ x.val :=
          Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        rw [hrest, Function.update_self, huk]; simp; ring
      rw [hidx]
  rw [hS1, hS2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro u _
  unfold splitRFun; cases u k <;> simp

/-! ## 6. Kronecker Multiplication, Rank-1 Tensors, and Real Evaluation -/

private def conv (f g : (Fin 8 → Bool) → ℕ) (w : ℕ) : ℕ :=
  ∑ u : Fin 8 → Bool, ∑ v : Fin 8 → Bool, if idx3Bool u + idx3Bool v = w then f u * g v else 0

private lemma pack1_mul (f g : (Fin 8 → Bool) → ℕ) :
    pack1 f * pack1 g = packVec 6561 (conv f g) := by
  rw [pack1_eq_sum, pack1_eq_sum, Finset.sum_mul_sum]
  unfold packVec conv
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  have h1 : ∀ u : Fin 8 → Bool,
      ∑ w ∈ Finset.range 6561, ∑ v : Fin 8 → Bool, (if idx3Bool u + idx3Bool v = w then f u * g v else 0) * B ^ w =
      ∑ v : Fin 8 → Bool, f u * B ^ idx3Bool u * (g v * B ^ idx3Bool v) := by
    intro u
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    have hlt : idx3Bool u + idx3Bool v ∈ Finset.range 6561 :=
      Finset.mem_range.mpr (by have := idx3Bool_lt u; have := idx3Bool_lt v; omega)
    rw [Finset.sum_eq_single (idx3Bool u + idx3Bool v)]
    · simp only [↓reduceIte, pow_add]; ring
    · intro w _ hne; simp [hne.symm]
    · intro h; exact (h hlt).elim
  exact Finset.sum_congr rfl fun u _ => (h1 u).symm

private lemma conv_le {f g : (Fin 8 → Bool) → ℕ} {Mf Mg : ℕ}
    (hf : ∀ u, f u ≤ Mf) (hg : ∀ v, g v ≤ Mg) (w : ℕ) :
    conv f g w ≤ 256 * (Mf * Mg) := by
  unfold conv
  have hinner (u : Fin 8 → Bool) :
      (∑ v : Fin 8 → Bool, if idx3Bool u + idx3Bool v = w then f u * g v else 0) ≤ Mf * Mg := by
    by_cases hex : ∃ v : Fin 8 → Bool, idx3Bool u + idx3Bool v = w
    · obtain ⟨v0, hv0⟩ := hex
      rw [Finset.sum_eq_single v0]
      · rw [if_pos hv0]; exact Nat.mul_le_mul (hf u) (hg v0)
      · intro v _ hne
        rw [if_neg]; intro heq
        exact hne (idx3Bool_inj (by omega))
      · intro h; exact (h (Finset.mem_univ _)).elim
    · push Not at hex
      rw [Finset.sum_eq_zero (fun v _ => by rw [if_neg (hex v)])]
      exact Nat.zero_le _
  calc ∑ u : Fin 8 → Bool, ∑ v : Fin 8 → Bool, (if idx3Bool u + idx3Bool v = w then f u * g v else 0)
      ≤ ∑ _u : Fin 8 → Bool, (Mf * Mg) := Finset.sum_le_sum fun u _ => hinner u
    _ = 256 * (Mf * Mg) := by simp

private noncomputable def eval1 (f : (Fin 8 → Bool) → ℕ) (t : Fin 8 → ℝ) : ℝ :=
  ∑ u : Fin 8 → Bool, (∏ e : Fin 8, if u e then t e else 1 - t e) * (f u : ℝ)

private noncomputable def basis2 (w : ℕ) (t : Fin 8 → ℝ) : ℝ :=
  ∏ e : Fin 8,
    if digit3 w e.val = 0 then (1 - t e) ^ 2
    else if digit3 w e.val = 1 then t e * (1 - t e)
    else t e ^ 2

private noncomputable def eval2 (g : ℕ → ℕ) (t : Fin 8 → ℝ) : ℝ :=
  ∑ w ∈ Finset.range 6561, (g w : ℝ) * basis2 w t

private lemma basis2_nonneg {t : Fin 8 → ℝ} (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) (w : ℕ) :
    0 ≤ basis2 w t := by
  unfold basis2
  apply Finset.prod_nonneg; intro e _
  have h0 := (ht e).1; have h1 := sub_nonneg.mpr (ht e).2
  split_ifs <;> positivity

private lemma eval1_le_of_le {f g : (Fin 8 → Bool) → ℕ} {t : Fin 8 → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) (h : ∀ u, f u ≤ g u) :
    eval1 f t ≤ eval1 g t := by
  unfold eval1
  apply Finset.sum_le_sum; intro u _
  apply mul_le_mul_of_nonneg_left (by exact_mod_cast h u)
  exact Finset.prod_nonneg fun e _ => by cases u e; exact sub_nonneg.mpr (ht e).2; exact (ht e).1

private lemma eval1_nonneg (f : (Fin 8 → Bool) → ℕ) {t : Fin 8 → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ eval1 f t := by
  unfold eval1
  apply Finset.sum_nonneg; intro u _
  apply mul_nonneg _ (Nat.cast_nonneg _)
  exact Finset.prod_nonneg fun e _ => by cases u e; exact sub_nonneg.mpr (ht e).2; exact (ht e).1

private lemma eval1_add (f g : (Fin 8 → Bool) → ℕ) (t : Fin 8 → ℝ) :
    eval1 (fun u => f u + g u) t = eval1 f t + eval1 g t := by
  unfold eval1; rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro u _; push_cast; ring

private lemma eval1_mul_left (c : ℕ) (f : (Fin 8 → Bool) → ℕ) (t : Fin 8 → ℝ) :
    eval1 (fun u => c * f u) t = (c : ℝ) * eval1 f t := by
  unfold eval1; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _; push_cast; ring

private lemma eval2_le_of_le {f g : ℕ → ℕ} {t : Fin 8 → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) (h : ∀ w < 6561, f w ≤ g w) :
    eval2 f t ≤ eval2 g t := by
  unfold eval2
  apply Finset.sum_le_sum; intro w hw
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h w (Finset.mem_range.mp hw)) (basis2_nonneg ht w)

private lemma eval2_mul_left (c : ℕ) (g : ℕ → ℕ) (t : Fin 8 → ℝ) :
    eval2 (fun w => c * g w) t = (c : ℝ) * eval2 g t := by
  unfold eval2; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro w _; push_cast; ring

private lemma digit3_idx3Bool_add (u v : Fin 8 → Bool) (e : Fin 8) :
    digit3 (idx3Bool u + idx3Bool v) e.val = (if u e then 1 else 0) + (if v e then 1 else 0) := by
  -- Identical base-3 digit extraction using `d k = u_k + v_k ∈ {0, 1, 2} < 3` (NO CARRY!)!
  let d : ℕ → ℕ := fun k => if h : k < 8 then (if u ⟨k, h⟩ then 1 else 0) + (if v ⟨k, h⟩ then 1 else 0) else 0
  have hsum : idx3Bool u + idx3Bool v = ∑ k ∈ Finset.range 8, d k * 3 ^ k := by
    unfold idx3Bool
    rw [← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range (fun k => d k * 3 ^ k)]
    apply Finset.sum_congr rfl; intro k _
    simp only [d, k.isLt, ↓reduceDIte]; ring
  unfold digit3
  rw [hsum]
  have hd_lt : ∀ k < 8, d k < 3 := fun k hk => by
    simp only [d, dif_pos hk]; cases u ⟨k, hk⟩ <;> cases v ⟨k, hk⟩ <;> decide
  have hrange7 : Finset.range 8 = Finset.range (e.val + (1 + (8 - (e.val + 1)))) := by congr 1; omega
  rw [hrange7, Finset.sum_range_add, Finset.sum_range_add]
  have hlo_all : ∀ m ≤ 8, ∑ x ∈ Finset.range m, d x * 3 ^ x < 3 ^ m := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ]
      have h1' : ∑ x ∈ Finset.range m, d x * 3 ^ x < 3 ^ m := ih (by omega)
      have hdm : d m ≤ 2 := by have := hd_lt m (by omega); omega
      have h2' : d m * 3 ^ m ≤ 2 * 3 ^ m := Nat.mul_le_mul_right _ hdm
      rw [pow_succ]; omega
  have hlo_lt : ∑ x ∈ Finset.range e.val, d x * 3 ^ x < 3 ^ e.val := hlo_all e.val (by omega)
  simp only [Finset.range_one, Finset.sum_singleton, add_zero]
  have hhi_eq : ∑ x ∈ Finset.range (8 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ (e.val + 1 + x) =
      (∑ x ∈ Finset.range (8 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ x * 3) * 3 ^ e.val := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _
    rw [pow_add, pow_add, pow_one]; ring
  rw [show ∑ x ∈ Finset.range (8 - (e.val + 1)), d (e.val + (1 + x)) * 3 ^ (e.val + (1 + x)) =
      ∑ x ∈ Finset.range (8 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ (e.val + 1 + x) from
      Finset.sum_congr rfl fun x _ => by rw [add_assoc], hhi_eq, ← add_mul,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo_lt, zero_add]
  have h3mul : ∑ x ∈ Finset.range (8 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ x * 3 =
      (∑ x ∈ Finset.range (8 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ x) * 3 := by
    rw [Finset.sum_mul]
  rw [h3mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hd_lt e.val e.isLt)]
  simp [d, e.isLt]

private lemma basis2_idx3Bool_add (u v : Fin 8 → Bool) (t : Fin 8 → ℝ) :
    basis2 (idx3Bool u + idx3Bool v) t =
    (∏ e : Fin 8, if u e then t e else 1 - t e) * (∏ e : Fin 8, if v e then t e else 1 - t e) := by
  unfold basis2
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro e _
  rw [digit3_idx3Bool_add]
  cases u e <;> cases v e <;> simp <;> ring

private lemma eval2_conv (f g : (Fin 8 → Bool) → ℕ) (t : Fin 8 → ℝ) :
    eval2 (conv f g) t = eval1 f t * eval1 g t := by
  unfold eval2 conv eval1
  rw [Finset.sum_mul_sum]
  simp_rw [Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  have hlt : idx3Bool u + idx3Bool v ∈ Finset.range 6561 :=
    Finset.mem_range.mpr (by have := idx3Bool_lt u; have := idx3Bool_lt v; omega)
  rw [Finset.sum_eq_single (idx3Bool u + idx3Bool v)]
  · simp only [↓reduceIte, Nat.cast_mul, basis2_idx3Bool_add]; ring
  · intro w _ hne; simp [hne.symm]
  · intro h; exact (h hlt).elim

private lemma eval2_cweights (t : Fin 8 → ℝ) :
    eval2 (fun w => 2 ^ ones3 w) t = 1 := by
  unfold eval2
  -- Biject `Finset.range 6561` with `Fin 8 → Fin 3`!
  let toW : (Fin 8 → Fin 3) → ℕ := fun d => ∑ e : Fin 8, (d e).val * 3 ^ e.val
  let ofW : ℕ → (Fin 8 → Fin 3) := fun w e => ⟨digit3 w e.val, digit3_lt_three w e.val⟩
  have htoW_lt : ∀ d : Fin 8 → Fin 3, toW d < 6561 := fun d => by
    have hle : toW d ≤ ∑ e : Fin 8, 2 * 3 ^ e.val :=
      Finset.sum_le_sum fun e _ => Nat.mul_le_mul_right _ (by omega)
    have hval : ∑ e : Fin 8, 2 * 3 ^ e.val = 6560 := by decide
    omega
  have hdigit_toW (d : Fin 8 → Fin 3) (e : Fin 8) : digit3 (toW d) e.val = (d e).val := by
    unfold toW digit3
    let dd : ℕ → ℕ := fun k => if h : k < 8 then (d ⟨k, h⟩).val else 0
    have hsum : ∑ k : Fin 8, (d k).val * 3 ^ k.val = ∑ k ∈ Finset.range 8, dd k * 3 ^ k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => dd k * 3 ^ k)]
      apply Finset.sum_congr rfl; intro k _; simp [dd, k.isLt]
    rw [hsum]
    have hd_lt : ∀ k < 8, dd k < 3 := fun k hk => by simp only [dd, dif_pos hk]; exact (d ⟨k, hk⟩).isLt
    have hrange7 : Finset.range 8 = Finset.range (e.val + (1 + (8 - (e.val + 1)))) := by congr 1; omega
    rw [hrange7, Finset.sum_range_add, Finset.sum_range_add]
    have hlo_all : ∀ m ≤ 8, ∑ x ∈ Finset.range m, dd x * 3 ^ x < 3 ^ m := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ]
        have h1' : ∑ x ∈ Finset.range m, dd x * 3 ^ x < 3 ^ m := ih (by omega)
        have hdm : dd m ≤ 2 := by have := hd_lt m (by omega); omega
        have h2' : dd m * 3 ^ m ≤ 2 * 3 ^ m := Nat.mul_le_mul_right _ hdm
        rw [pow_succ]; omega
    have hlo_lt : ∑ x ∈ Finset.range e.val, dd x * 3 ^ x < 3 ^ e.val := hlo_all e.val (by omega)
    simp only [Finset.range_one, Finset.sum_singleton, add_zero]
    have hhi_eq : ∑ x ∈ Finset.range (8 - (e.val + 1)), dd (e.val + 1 + x) * 3 ^ (e.val + 1 + x) =
        (∑ x ∈ Finset.range (8 - (e.val + 1)), dd (e.val + 1 + x) * 3 ^ x * 3) * 3 ^ e.val := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _
      rw [pow_add, pow_add, pow_one]; ring
    rw [show ∑ x ∈ Finset.range (8 - (e.val + 1)), dd (e.val + (1 + x)) * 3 ^ (e.val + (1 + x)) =
        ∑ x ∈ Finset.range (8 - (e.val + 1)), dd (e.val + 1 + x) * 3 ^ (e.val + 1 + x) from
        Finset.sum_congr rfl fun x _ => by rw [add_assoc], hhi_eq, ← add_mul,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo_lt, zero_add]
    have h3mul : ∑ x ∈ Finset.range (8 - (e.val + 1)), dd (e.val + 1 + x) * 3 ^ x * 3 =
        (∑ x ∈ Finset.range (8 - (e.val + 1)), dd (e.val + 1 + x) * 3 ^ x) * 3 := by
      rw [Finset.sum_mul]
    rw [h3mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hd_lt e.val e.isLt)]
    simp [dd, e.isLt]
  have hbase3 : ∀ (k n : ℕ), n < 3 ^ k → n = ∑ e ∈ Finset.range k, digit3 n e * 3 ^ e := by
    intro k; induction k with
    | zero => intro n hn; simp at hn; simp [hn]
    | succ k ih =>
      intro n hn
      have hdiv_lt : n / 3 < 3 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]; exact hn
      have hrec := ih (n / 3) hdiv_lt
      rw [Finset.sum_range_succ']
      simp only [digit3, pow_zero, Nat.div_one, mul_one]
      have hshift : ∑ x ∈ Finset.range k, (n / 3 ^ (x + 1) % 3) * 3 ^ (x + 1) =
          3 * ∑ x ∈ Finset.range k, digit3 (n / 3) x * 3 ^ x := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
        unfold digit3
        rw [pow_succ', Nat.div_div_eq_div_mul, mul_comm 3 (3 ^ x)]; ring
      rw [hshift, ← hrec, Nat.div_add_mod]
  have hbij : ∑ w ∈ Finset.range 6561, ((2 ^ ones3 w : ℕ) : ℝ) * basis2 w t =
      ∑ d : Fin 8 → Fin 3, ((2 ^ ones3 (toW d) : ℕ) : ℝ) * basis2 (toW d) t := by
    symm
    refine Finset.sum_bij (fun d _ => toW d)
      (fun d _ => Finset.mem_range.mpr (htoW_lt d))
      (fun d1 _ d2 _ h => funext fun e => Fin.ext (by
        have := congrArg (fun x => digit3 x e.val) h
        rwa [hdigit_toW, hdigit_toW] at this))
      (fun w hw => ⟨ofW w, Finset.mem_univ _, by
        unfold toW ofW; dsimp only
        rw [Fin.sum_univ_eq_sum_range (fun e => digit3 w e * 3 ^ e)]
        exact (hbase3 8 w (Finset.mem_range.mp hw)).symm⟩)
      (fun _ _ => rfl)
  rw [hbij]
  have hterm (d : Fin 8 → Fin 3) :
      ((2 ^ ones3 (toW d) : ℕ) : ℝ) * basis2 (toW d) t =
      ∏ e : Fin 8,
        if (d e).val = 0 then (1 - t e) ^ 2
        else if (d e).val = 1 then 2 * (t e * (1 - t e))
        else t e ^ 2 := by
    unfold ones3 basis2
    push_cast
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro e _
    rw [hdigit_toW]
    generalize hv : d e = v; fin_cases v <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (e : Fin 8) (c : Fin 3) =>
    if c.val = 0 then (1 - t e) ^ 2 else if c.val = 1 then 2 * (t e * (1 - t e)) else t e ^ 2)]
  apply Finset.prod_eq_one; intro e _
  rw [Fin.sum_univ_three]; simp; ring

private lemma eval1_splitLFun (k : Fin 8) (f : (Fin 8 → Bool) → ℕ) (t : Fin 8 → ℝ) :
    eval1 (splitLFun k f) (Function.update t k (2 * t k)) = 2 * eval1 f t := by
  unfold eval1 splitLFun
  let fl : (Fin 8 → Bool) ≃ (Fin 8 → Bool) :=
    { toFun := fun u => Function.update u k (!u k)
      invFun := fun u => Function.update u k (!u k)
      left_inv := fun u => by ext i; by_cases hi : i = k <;> simp [hi]
      right_inv := fun u => by ext i; by_cases hi : i = k <;> simp [hi] }
  -- Pair each `u` with `u k = false` and `Function.update u k true`!
  let eSplit : (Bool × (Fin 8 → Bool)) → ℝ := fun _ => 0
  -- Simpler: peel `k` from `Fin 8 → Bool` by splitting `Finset.univ` into `u k = false` and `u k = true`!
  have hprod_rest (u : Fin 8 → Bool) :
      (∏ e ∈ Finset.univ.erase k, if u e then Function.update t k (2 * t k) e else 1 - Function.update t k (2 * t k) e) =
      ∏ e ∈ Finset.univ.erase k, if u e then t e else 1 - t e :=
    Finset.prod_congr rfl fun e he => by rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  have hsplit_sum (g : (Fin 8 → Bool) → ℝ) :
      ∑ u : Fin 8 → Bool, g u =
      ∑ u ∈ Finset.univ.filter (fun u : Fin 8 → Bool => u k = false),
        (g u + g (Function.update u k true)) := by
    have hdisj : Disjoint (Finset.univ.filter (fun u : Fin 8 → Bool => u k = false))
        (Finset.univ.filter (fun u : Fin 8 → Bool => u k = true)) :=
      Finset.disjoint_filter.mpr fun u _ h1 h2 => by rw [h1] at h2; exact Bool.false_ne_true h2
    have hunion : Finset.univ.filter (fun u : Fin 8 → Bool => u k = false) ∪
        Finset.univ.filter (fun u : Fin 8 → Bool => u k = true) = Finset.univ := by
      ext u; simp
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
    congr 1
    have hbij : ∑ u ∈ Finset.univ.filter (fun u : Fin 8 → Bool => u k = false), g (Function.update u k true) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin 8 → Bool => u k = true), g u := by
      refine Finset.sum_bij (fun u _ => Function.update u k true)
        (fun u _ => by simp)
        (fun u1 hu1 u2 hu2 h => by
          have h1 := (Finset.mem_filter.mp hu1).2
          have h2 := (Finset.mem_filter.mp hu2).2
          ext i; by_cases hi : i = k
          · subst hi; rw [h1, h2]
          · have := congrFun h i; simpa [Function.update_of_ne hi] using this)
        (fun u hu => ⟨Function.update u k false, by simp, by
          ext i; by_cases hi : i = k
          · subst hi; simp [(Finset.mem_filter.mp hu).2]
          · simp [Function.update_of_ne hi]⟩)
        (fun _ _ => rfl)
    exact hbij.symm
  rw [hsplit_sum, hsplit_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u hu
  have huk : u k = false := (Finset.mem_filter.mp hu).2
  have hback : Function.update (Function.update u k true) k false = u := by
    ext i; by_cases hi : i = k <;> simp [hi, huk]
  have hrest_upd : ∏ e ∈ Finset.univ.erase k, (if Function.update u k true e then t e else 1 - t e) =
      ∏ e ∈ Finset.univ.erase k, (if u e then t e else 1 - t e) :=
    Finset.prod_congr rfl fun e he => by rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  rw [hprod_rest u, hprod_rest (Function.update u k true), hrest_upd]
  simp only [huk, Function.update_self, hback, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma eval1_splitRFun (k : Fin 8) (f : (Fin 8 → Bool) → ℕ) (t : Fin 8 → ℝ) :
    eval1 (splitRFun k f) (Function.update t k (2 * t k - 1)) = 2 * eval1 f t := by
  unfold eval1 splitRFun
  have hprod_rest (u : Fin 8 → Bool) :
      (∏ e ∈ Finset.univ.erase k, if u e then Function.update t k (2 * t k - 1) e else 1 - Function.update t k (2 * t k - 1) e) =
      ∏ e ∈ Finset.univ.erase k, if u e then t e else 1 - t e :=
    Finset.prod_congr rfl fun e he => by rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  have hsplit_sum (g : (Fin 8 → Bool) → ℝ) :
      ∑ u : Fin 8 → Bool, g u =
      ∑ u ∈ Finset.univ.filter (fun u : Fin 8 → Bool => u k = false),
        (g u + g (Function.update u k true)) := by
    have hdisj : Disjoint (Finset.univ.filter (fun u : Fin 8 → Bool => u k = false))
        (Finset.univ.filter (fun u : Fin 8 → Bool => u k = true)) :=
      Finset.disjoint_filter.mpr fun u _ h1 h2 => by rw [h1] at h2; exact Bool.false_ne_true h2
    have hunion : Finset.univ.filter (fun u : Fin 8 → Bool => u k = false) ∪
        Finset.univ.filter (fun u : Fin 8 → Bool => u k = true) = Finset.univ := by
      ext u; simp
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
    congr 1
    have hbij : ∑ u ∈ Finset.univ.filter (fun u : Fin 8 → Bool => u k = false), g (Function.update u k true) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin 8 → Bool => u k = true), g u := by
      refine Finset.sum_bij (fun u _ => Function.update u k true)
        (fun u _ => by simp)
        (fun u1 hu1 u2 hu2 h => by
          have h1 := (Finset.mem_filter.mp hu1).2
          have h2 := (Finset.mem_filter.mp hu2).2
          ext i; by_cases hi : i = k
          · subst hi; rw [h1, h2]
          · have := congrFun h i; simpa [Function.update_of_ne hi] using this)
        (fun u hu => ⟨Function.update u k false, by simp, by
          ext i; by_cases hi : i = k
          · subst hi; simp [(Finset.mem_filter.mp hu).2]
          · simp [Function.update_of_ne hi]⟩)
        (fun _ _ => rfl)
    exact hbij.symm
  rw [hsplit_sum, hsplit_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u hu
  have huk : u k = false := (Finset.mem_filter.mp hu).2
  have hrest_upd : ∏ e ∈ Finset.univ.erase k, (if Function.update u k true e then t e else 1 - t e) =
      ∏ e ∈ Finset.univ.erase k, (if u e then t e else 1 - t e) :=
    Finset.prod_congr rfl fun e he => by rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  rw [hprod_rest u, hprod_rest (Function.update u k true), hrest_upd]
  simp only [huk, Function.update_self, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-! ## 7. Rank-1 Tensor Soundness, `BoxInv`, `buildK3And`, `buildK3Tri`, `packMask8` -/

private def rank1Fun (sc : ℕ) (c : ℕ → ℕ × ℕ) (u : Fin 8 → Bool) : ℕ :=
  sc * ∏ e : Fin 8, if u e then (c e.val).2 else (c e.val).1

private lemma rank1_eq_pack1 (sc : ℕ) (c : ℕ → ℕ × ℕ)
    (hbnd : ∀ u : Fin 8 → Bool, rank1Fun sc c u < B) :
    rank1 sc c = pack1 (rank1Fun sc c) := by
  let g : ℕ → ℕ → ℕ := fun e d => if d = 0 then (c e).1 else if d = 1 then (c e).2 else 0
  have h := kron8_packVec sc g
    (fun w hw => by
      by_cases hall : ∀ e : Fin 8, digit3 w e.val < 2
      · have heq := eq_idx3Bool_of_digits_lt_two hw hall
        set u : Fin 8 → Bool := fun e => digit3 w e.val == 1
        have hprod : sc * ∏ e : Fin 8, g e.val (digit3 w e.val) = rank1Fun sc c u := by
          unfold rank1Fun; congr 1; apply Finset.prod_congr rfl; intro e _
          have he := hall e
          rcases (by omega : digit3 w e.val = 0 ∨ digit3 w e.val = 1) with h0 | h1
          · simp [g, u, h0]
          · simp [g, u, h1]
        rw [hprod]; exact hbnd u
      · push Not at hall; obtain ⟨e, he⟩ := hall
        have he2 : digit3 w e.val = 2 := by have := digit3_lt_three w e.val; omega
        rw [Finset.prod_eq_zero (Finset.mem_univ e) (by simp [g, he2]), mul_zero]; decide)
    (fun _ _ _ => rfl)
  have hrew : rank1 sc c =
      kron8 (fun e acc => g e 0 * acc + (g e 1 * acc) * powB3 e + (g e 2 * acc) * (powB3 e * powB3 e)) sc := by
    have hs : (fun e acc => let c' := c e; c'.1 * acc + (c'.2 * acc) * powB3 e) =
        (fun e acc => g e 0 * acc + (g e 1 * acc) * powB3 e + (g e 2 * acc) * (powB3 e * powB3 e)) := by
      funext e acc; simp only [g, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, zero_mul, add_zero]
    unfold rank1; rw [hs]
  rw [hrew, h]
  unfold pack1
  apply packVec_congr; intro w hw
  unfold embed1
  split_ifs with hall
  · unfold rank1Fun; apply congrArg (sc * ·); apply Finset.prod_congr rfl; intro e _
    have he := hall e
    rcases (by omega : digit3 w e.val = 0 ∨ digit3 w e.val = 1) with h0 | h1
    · simp only [g, h0, ↓reduceIte, beq_iff_eq, zero_ne_one]
    · simp only [g, h1, Nat.one_ne_zero, ↓reduceIte, beq_self_eq_true]
  · push Not at hall; obtain ⟨e, he⟩ := hall
    have he2 : digit3 w e.val = 2 := by have := digit3_lt_three w e.val; omega
    rw [Finset.prod_eq_zero (Finset.mem_univ e) (by simp [g, he2]), mul_zero]

private lemma eval1_rank1Fun (sc : ℕ) (c : ℕ → ℕ × ℕ) (t : Fin 8 → ℝ) :
    eval1 (rank1Fun sc c) t =
    (sc : ℝ) * ∏ e : Fin 8, ((1 - t e) * ((c e.val).1 : ℝ) + t e * ((c e.val).2 : ℝ)) := by
  unfold eval1 rank1Fun
  have hterm (u : Fin 8 → Bool) :
      (∏ e : Fin 8, if u e then t e else 1 - t e) * ((sc * ∏ e : Fin 8, if u e then (c e.val).2 else (c e.val).1 : ℕ) : ℝ) =
      (sc : ℝ) * ∏ e : Fin 8, (if u e then t e * ((c e.val).2 : ℝ) else (1 - t e) * ((c e.val).1 : ℝ)) := by
    push_cast
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1; apply Finset.prod_congr rfl; intro e _
    cases u e <;> simp
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum (fun (e : Fin 8) (b : Bool) =>
    if b then t e * ((c e.val).2 : ℝ) else (1 - t e) * ((c e.val).1 : ℝ))]
  apply Finset.prod_congr rfl; intro e _
  simp [Fintype.sum_bool]; ring

private def BoxInv (b : Box8) : Prop :=
  (∑ e : Fin 8, b.getSh e.val) = b.depth ∧ ∀ e : Fin 8, b.getLo e.val < 2 ^ b.getSh e.val

private lemma rootBox8_inv : BoxInv rootBox8 := by
  constructor
  · decide
  · intro e; fin_cases e <;> decide

private lemma splitBoxL_getSh (b : Box8) (k e : Fin 8) :
    (splitBoxL b k.val).getSh e.val = if e = k then b.getSh e.val + 1 else b.getSh e.val := by
  fin_cases k <;> fin_cases e <;> rfl

private lemma splitBoxL_getLo (b : Box8) (k e : Fin 8) :
    (splitBoxL b k.val).getLo e.val = if e = k then 2 * b.getLo e.val else b.getLo e.val := by
  fin_cases k <;> fin_cases e <;> rfl

private lemma splitBoxR_getSh (b : Box8) (k e : Fin 8) :
    (splitBoxR b k.val).getSh e.val = if e = k then b.getSh e.val + 1 else b.getSh e.val := by
  fin_cases k <;> fin_cases e <;> rfl

private lemma splitBoxR_getLo (b : Box8) (k e : Fin 8) :
    (splitBoxR b k.val).getLo e.val = if e = k then 2 * b.getLo e.val + 1 else b.getLo e.val := by
  fin_cases k <;> fin_cases e <;> rfl

private lemma splitBoxL_depth (b : Box8) (k : Fin 8) :
    (splitBoxL b k.val).depth = b.depth + 1 := by fin_cases k <;> rfl

private lemma splitBoxR_depth (b : Box8) (k : Fin 8) :
    (splitBoxR b k.val).depth = b.depth + 1 := by fin_cases k <;> rfl

private lemma splitBoxL_inv {b : Box8} (hb : BoxInv b) (k : Fin 8) : BoxInv (splitBoxL b k.val) := by
  constructor
  · rw [splitBoxL_depth, ← hb.1]
    simp_rw [splitBoxL_getSh]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ (fun e : Fin 8 => b.getSh e.val) (Finset.mem_univ k)]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ Finset.univ.erase k, (if x = k then b.getSh x.val + 1 else b.getSh x.val) =
        ∑ x ∈ Finset.univ.erase k, b.getSh x.val :=
      Finset.sum_congr rfl fun x hx => if_neg (Finset.ne_of_mem_erase hx)
    rw [hrest]; omega
  · intro e; rw [splitBoxL_getLo, splitBoxL_getSh]
    split_ifs
    · have := hb.2 e; rw [pow_succ]; omega
    · exact hb.2 e

private lemma splitBoxR_inv {b : Box8} (hb : BoxInv b) (k : Fin 8) : BoxInv (splitBoxR b k.val) := by
  constructor
  · rw [splitBoxR_depth, ← hb.1]
    simp_rw [splitBoxR_getSh]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ (fun e : Fin 8 => b.getSh e.val) (Finset.mem_univ k)]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ Finset.univ.erase k, (if x = k then b.getSh x.val + 1 else b.getSh x.val) =
        ∑ x ∈ Finset.univ.erase k, b.getSh x.val :=
      Finset.sum_congr rfl fun x hx => if_neg (Finset.ne_of_mem_erase hx)
    rw [hrest]; omega
  · intro e; rw [splitBoxR_getLo, splitBoxR_getSh]
    split_ifs
    · have := hb.2 e; rw [pow_succ]; omega
    · exact hb.2 e

private noncomputable def boxCoord (b : Box8) (t : Fin 8 → ℝ) (i : Fin 8) : ℝ :=
  ((b.getLo i.val : ℝ) + t i) / (2 : ℝ) ^ (b.getSh i.val)

private lemma boxCoord_mem_Icc {b : Box8} (hb : BoxInv b) {t : Fin 8 → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) (i : Fin 8) :
    boxCoord b t i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold boxCoord
  have hD : (0 : ℝ) < (2 : ℝ) ^ (b.getSh i.val) := by positivity
  have hlo1 : (b.getLo i.val : ℝ) + 1 ≤ (2 : ℝ) ^ (b.getSh i.val) := by
    have : b.getLo i.val + 1 ≤ 2 ^ b.getSh i.val := hb.2 i
    exact_mod_cast this
  constructor
  · exact div_nonneg (by linarith [(ht i).1, (Nat.cast_nonneg (b.getLo i.val) : (0 : ℝ) ≤ _)]) hD.le
  · rw [div_le_one hD]; linarith [(ht i).2]

private lemma witEnds_le {b : Box8} (hb : BoxInv b) (e : Fin 8) (isT : Bool) :
    (witEnds b e.val isT).1 ≤ 2 ^ b.getSh e.val ∧ (witEnds b e.val isT).2 ≤ 2 ^ b.getSh e.val := by
  unfold witEnds
  have hlo := hb.2 e
  cases isT
  · simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [↓reduceIte]; omega

private lemma witEnds_eval {b : Box8} (hb : BoxInv b) (t : Fin 8 → ℝ) (e : Fin 8) (isT : Bool) :
    ((1 - t e) * ((witEnds b e.val isT).1 : ℝ) + t e * ((witEnds b e.val isT).2 : ℝ)) =
    (2 : ℝ) ^ b.getSh e.val * (if isT then 1 - boxCoord b t e else boxCoord b t e) := by
  unfold witEnds boxCoord
  have hlo := hb.2 e
  have hD : (0 : ℝ) < (2 : ℝ) ^ b.getSh e.val := by positivity
  cases isT
  · simp only [Bool.false_eq_true, ↓reduceIte]
    field_simp [hD.ne']
    push_cast; ring
  · simp only [↓reduceIte]
    have h1 : b.getLo e.val ≤ 2 ^ b.getSh e.val := hlo.le
    have h2 : b.getLo e.val + 1 ≤ 2 ^ b.getSh e.val := hlo
    rw [Nat.sub_sub, Nat.cast_sub h1, Nat.cast_sub h2]
    field_simp [hD.ne']
    push_cast; ring

private lemma sum_five_sh_le {b : Box8} (hb : BoxInv b) {fa fb f0 f1 f2 : Fin 8}
    (hab : fa ≠ fb) (ha0 : fa ≠ f0) (ha1 : fa ≠ f1) (ha2 : fa ≠ f2)
    (hb0 : fb ≠ f0) (hb1 : fb ≠ f1) (hb2 : fb ≠ f2)
    (h01 : f0 ≠ f1) (h02 : f0 ≠ f2) (h12 : f1 ≠ f2) :
    b.getSh fa.val + b.getSh fb.val + b.getSh f0.val + b.getSh f1.val + b.getSh f2.val ≤ b.depth := by
  rw [← hb.1]
  let S : Finset (Fin 8) := {fa, fb, f0, f1, f2}
  have hsub : ∑ e ∈ S, b.getSh e.val ≤ ∑ e : Fin 8, b.getSh e.val :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hS : ∑ e ∈ S, b.getSh e.val =
      b.getSh fa.val + b.getSh fb.val + b.getSh f0.val + b.getSh f1.val + b.getSh f2.val := by
    simp only [S]
    rw [Finset.sum_insert (by simp [hab, ha0, ha1, ha2]),
        Finset.sum_insert (by simp [hb0, hb1, hb2]),
        Finset.sum_insert (by simp [h01, h02]),
        Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
    omega
  omega

private lemma buildK32And_spec {b : Box8} {w : K32Wit}
    (hb : BoxInv b) (hd28 : b.depth ≤ 28) (hdist : w.distinct = true) :
    ∃ f : (Fin 8 → Bool) → ℕ,
      buildK32And b w = pack1 f ∧
      (∀ u, f u ≤ 2 ^ b.depth) ∧
      (∀ t : Fin 8 → ℝ,
        eval1 f t = (2 : ℝ) ^ b.depth *
          ((if w.isT then 1 - boxCoord b t ⟨w.a, by simp [K32Wit.distinct] at hdist; exact hdist.1.1.1.1.1.1.1.1.1.1.1.1.1.1⟩
            else boxCoord b t ⟨w.a, by simp [K32Wit.distinct] at hdist; exact hdist.1.1.1.1.1.1.1.1.1.1.1.1.1.1⟩) *
           (if w.isT then 1 - boxCoord b t ⟨w.b, by simp [K32Wit.distinct] at hdist; exact hdist.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
            else boxCoord b t ⟨w.b, by simp [K32Wit.distinct] at hdist; exact hdist.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩) *
           ((if w.isT then 1 - boxCoord b t ⟨w.x0, by simp [K32Wit.distinct] at hdist; exact hdist.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
             else boxCoord b t ⟨w.x0, by simp [K32Wit.distinct] at hdist; exact hdist.1.1.1.1.1.1.1.1.1.1.1.1.2⟩) *
            (if w.isT then 1 - boxCoord b t ⟨w.x1, by simp [K32Wit.distinct] at hdist; exact hdist.1.1.1.1.1.1.1.1.1.1.1.2⟩
             else boxCoord b t ⟨w.x1, by simp [K32Wit.distinct] at hdist; exact hdist.1.1.1.1.1.1.1.1.1.1.1.2⟩) *
            (if w.isT then 1 - boxCoord b t ⟨w.x2, by simp [K32Wit.distinct] at hdist; exact hdist.1.1.1.1.1.1.1.1.1.1.2⟩
             else boxCoord b t ⟨w.x2, by simp [K32Wit.distinct] at hdist; exact hdist.1.1.1.1.1.1.1.1.1.1.2⟩)))) := by
  simp only [K32Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hdist
  rcases hdist with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha8, hb8⟩, h08⟩, h18⟩, h28⟩, hab⟩, ha0⟩, ha1⟩, ha2⟩, hb0⟩, hb1⟩, hb2⟩, h01⟩, h02⟩, h12⟩
  let fa : Fin 8 := ⟨w.a, ha8⟩; let fb : Fin 8 := ⟨w.b, hb8⟩
  let f0 : Fin 8 := ⟨w.x0, h08⟩; let f1 : Fin 8 := ⟨w.x1, h18⟩; let f2 : Fin 8 := ⟨w.x2, h28⟩
  have hne : ∀ (x y : Fin 8), x.val ≠ y.val → x ≠ y := fun x y h hxy => h (congrArg Fin.val hxy)
  have hsh_le : b.getSh w.a + b.getSh w.b + b.getSh w.x0 + b.getSh w.x1 + b.getSh w.x2 ≤ b.depth :=
    sum_five_sh_le hb (hne fa fb hab) (hne fa f0 ha0) (hne fa f1 ha1) (hne fa f2 ha2)
      (hne fb f0 hb0) (hne fb f1 hb1) (hne fb f2 hb2) (hne f0 f1 h01) (hne f0 f2 h02) (hne f1 f2 h12)
  let wa := witEnds b w.a w.isT; let wb := witEnds b w.b w.isT
  let w0 := witEnds b w.x0 w.isT; let w1 := witEnds b w.x1 w.isT; let w2 := witEnds b w.x2 w.isT
  let rem := b.depth - (b.getSh w.a + b.getSh w.b + b.getSh w.x0 + b.getSh w.x1 + b.getSh w.x2)
  let sc := 2 ^ rem
  let cf : ℕ → ℕ × ℕ := fun e =>
    if e == w.a then wa else if e == w.b then wb
    else if e == w.x0 then w0 else if e == w.x1 then w1 else if e == w.x2 then w2 else (1, 1)
  have hle : ∀ u, rank1Fun sc cf u ≤ 2 ^ b.depth := fun u => by
    unfold rank1Fun
    let S : Finset (Fin 8) := {fa, fb, f0, f1, f2}
    have hprod_eq : (∏ e : Fin 8, if u e then (cf e.val).2 else (cf e.val).1) =
        ∏ e ∈ S, (if u e then (cf e.val).2 else (cf e.val).1) := by
      symm; apply Finset.prod_subset (Finset.subset_univ _)
      intro e _ hnot
      have hna : e.val ≠ w.a := fun h => hnot (by simp [S, fa, Fin.ext_iff, h])
      have hnb : e.val ≠ w.b := fun h => hnot (by simp [S, fb, Fin.ext_iff, h])
      have hn0 : e.val ≠ w.x0 := fun h => hnot (by simp [S, f0, Fin.ext_iff, h])
      have hn1 : e.val ≠ w.x1 := fun h => hnot (by simp [S, f1, Fin.ext_iff, h])
      have hn2 : e.val ≠ w.x2 := fun h => hnot (by simp [S, f2, Fin.ext_iff, h])
      simp [cf, hna, hnb, hn0, hn1, hn2]
    rw [hprod_eq]
    have hS : (∏ e ∈ S, (if u e then (cf e.val).2 else (cf e.val).1)) ≤
        2 ^ b.getSh w.a * (2 ^ b.getSh w.b * (2 ^ b.getSh w.x0 * (2 ^ b.getSh w.x1 * 2 ^ b.getSh w.x2))) := by
      simp only [S]
      rw [Finset.prod_insert (by simp [hne fa fb hab, hne fa f0 ha0, hne fa f1 ha1, hne fa f2 ha2]),
          Finset.prod_insert (by simp [hne fb f0 hb0, hne fb f1 hb1, hne fb f2 hb2]),
          Finset.prod_insert (by simp [hne f0 f1 h01, hne f0 f2 h02]),
          Finset.prod_insert (by simp [hne f1 f2 h12]),
          Finset.prod_singleton]
      have hle_end (e : Fin 8) : (if u e then (witEnds b e.val w.isT).2 else (witEnds b e.val w.isT).1) ≤ 2 ^ b.getSh e.val := by
        cases u e; exact (witEnds_le hb e w.isT).1; exact (witEnds_le hb e w.isT).2
      have hca : (if u fa then (cf w.a).2 else (cf w.a).1) ≤ 2 ^ b.getSh w.a := by
        simpa [cf, wa, fa] using hle_end fa
      have hcb : (if u fb then (cf w.b).2 else (cf w.b).1) ≤ 2 ^ b.getSh w.b := by
        simpa [cf, wb, fb, hab.symm] using hle_end fb
      have hc0 : (if u f0 then (cf w.x0).2 else (cf w.x0).1) ≤ 2 ^ b.getSh w.x0 := by
        simpa [cf, w0, f0, ha0.symm, hb0.symm] using hle_end f0
      have hc1 : (if u f1 then (cf w.x1).2 else (cf w.x1).1) ≤ 2 ^ b.getSh w.x1 := by
        simpa [cf, w1, f1, ha1.symm, hb1.symm, h01.symm] using hle_end f1
      have hc2 : (if u f2 then (cf w.x2).2 else (cf w.x2).1) ≤ 2 ^ b.getSh w.x2 := by
        simpa [cf, w2, f2, ha2.symm, hb2.symm, h02.symm, h12.symm] using hle_end f2
      exact Nat.mul_le_mul hca (Nat.mul_le_mul hcb (Nat.mul_le_mul hc0 (Nat.mul_le_mul hc1 hc2)))
    calc sc * (∏ e ∈ S, (if u e then (cf e.val).2 else (cf e.val).1))
        ≤ sc * (2 ^ b.getSh w.a * (2 ^ b.getSh w.b * (2 ^ b.getSh w.x0 * (2 ^ b.getSh w.x1 * 2 ^ b.getSh w.x2)))) :=
          Nat.mul_le_mul_left sc hS
      _ = 2 ^ b.depth := by dsimp only [sc, rem]; simp only [← pow_add]; congr 1; omega
  have hltB : ∀ u, rank1Fun sc cf u < B := fun u =>
    lt_of_le_of_lt (hle u) (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hd28) (by decide))
  refine ⟨rank1Fun sc cf, ?_, hle, ?_⟩
  · change rank1 sc cf = _; exact rank1_eq_pack1 sc cf hltB
  · intro t
    rw [eval1_rank1Fun]
    let S : Finset (Fin 8) := {fa, fb, f0, f1, f2}
    have hprod_eq : (∏ e : Fin 8, ((1 - t e) * ((cf e.val).1 : ℝ) + t e * ((cf e.val).2 : ℝ))) =
        ∏ e ∈ S, ((1 - t e) * ((cf e.val).1 : ℝ) + t e * ((cf e.val).2 : ℝ)) := by
      symm; apply Finset.prod_subset (Finset.subset_univ _)
      intro e _ hnot
      have hna : e.val ≠ w.a := fun h => hnot (by simp [S, fa, Fin.ext_iff, h])
      have hnb : e.val ≠ w.b := fun h => hnot (by simp [S, fb, Fin.ext_iff, h])
      have hn0 : e.val ≠ w.x0 := fun h => hnot (by simp [S, f0, Fin.ext_iff, h])
      have hn1 : e.val ≠ w.x1 := fun h => hnot (by simp [S, f1, Fin.ext_iff, h])
      have hn2 : e.val ≠ w.x2 := fun h => hnot (by simp [S, f2, Fin.ext_iff, h])
      simp [cf, hna, hnb, hn0, hn1, hn2]
    rw [hprod_eq]; simp only [S]
    rw [Finset.prod_insert (by simp [hne fa fb hab, hne fa f0 ha0, hne fa f1 ha1, hne fa f2 ha2]),
        Finset.prod_insert (by simp [hne fb f0 hb0, hne fb f1 hb1, hne fb f2 hb2]),
        Finset.prod_insert (by simp [hne f0 f1 h01, hne f0 f2 h02]),
        Finset.prod_insert (by simp [hne f1 f2 h12]),
        Finset.prod_singleton]
    have hea : ((1 - t fa) * ((cf w.a).1 : ℝ) + t fa * ((cf w.a).2 : ℝ)) =
        (2 : ℝ) ^ b.getSh w.a * (if w.isT then 1 - boxCoord b t fa else boxCoord b t fa) := by
      simpa [cf, wa, fa] using witEnds_eval hb t fa w.isT
    have heb : ((1 - t fb) * ((cf w.b).1 : ℝ) + t fb * ((cf w.b).2 : ℝ)) =
        (2 : ℝ) ^ b.getSh w.b * (if w.isT then 1 - boxCoord b t fb else boxCoord b t fb) := by
      simpa [cf, wb, fb, hab.symm] using witEnds_eval hb t fb w.isT
    have he0 : ((1 - t f0) * ((cf w.x0).1 : ℝ) + t f0 * ((cf w.x0).2 : ℝ)) =
        (2 : ℝ) ^ b.getSh w.x0 * (if w.isT then 1 - boxCoord b t f0 else boxCoord b t f0) := by
      simpa [cf, w0, f0, ha0.symm, hb0.symm] using witEnds_eval hb t f0 w.isT
    have he1 : ((1 - t f1) * ((cf w.x1).1 : ℝ) + t f1 * ((cf w.x1).2 : ℝ)) =
        (2 : ℝ) ^ b.getSh w.x1 * (if w.isT then 1 - boxCoord b t f1 else boxCoord b t f1) := by
      simpa [cf, w1, f1, ha1.symm, hb1.symm, h01.symm] using witEnds_eval hb t f1 w.isT
    have he2 : ((1 - t f2) * ((cf w.x2).1 : ℝ) + t f2 * ((cf w.x2).2 : ℝ)) =
        (2 : ℝ) ^ b.getSh w.x2 * (if w.isT then 1 - boxCoord b t f2 else boxCoord b t f2) := by
      simpa [cf, w2, f2, ha2.symm, hb2.symm, h02.symm, h12.symm] using witEnds_eval hb t f2 w.isT
    rw [hea, heb, he0, he1, he2]
    have hpow : (sc : ℝ) * (2 : ℝ) ^ b.getSh w.a * (2 : ℝ) ^ b.getSh w.b *
        (2 : ℝ) ^ b.getSh w.x0 * (2 : ℝ) ^ b.getSh w.x1 * (2 : ℝ) ^ b.getSh w.x2 = (2 : ℝ) ^ b.depth := by
      dsimp only [sc, rem]; push_cast; simp only [← pow_add]; congr 1; omega
    calc (sc : ℝ) * (((2 : ℝ) ^ b.getSh w.a * (if w.isT then 1 - boxCoord b t fa else boxCoord b t fa)) *
          (((2 : ℝ) ^ b.getSh w.b * (if w.isT then 1 - boxCoord b t fb else boxCoord b t fb)) *
           (((2 : ℝ) ^ b.getSh w.x0 * (if w.isT then 1 - boxCoord b t f0 else boxCoord b t f0)) *
            (((2 : ℝ) ^ b.getSh w.x1 * (if w.isT then 1 - boxCoord b t f1 else boxCoord b t f1)) *
             ((2 : ℝ) ^ b.getSh w.x2 * (if w.isT then 1 - boxCoord b t f2 else boxCoord b t f2))))))
        = ((sc : ℝ) * (2 : ℝ) ^ b.getSh w.a * (2 : ℝ) ^ b.getSh w.b *
           (2 : ℝ) ^ b.getSh w.x0 * (2 : ℝ) ^ b.getSh w.x1 * (2 : ℝ) ^ b.getSh w.x2) *
          ((if w.isT then 1 - boxCoord b t fa else boxCoord b t fa) *
           (if w.isT then 1 - boxCoord b t fb else boxCoord b t fb) *
           ((if w.isT then 1 - boxCoord b t f0 else boxCoord b t f0) *
            (if w.isT then 1 - boxCoord b t f1 else boxCoord b t f1) *
            (if w.isT then 1 - boxCoord b t f2 else boxCoord b t f2))) := by ring
      _ = _ := by rw [hpow]

private lemma buildK32Tri_spec {b : Box8} {w : K32Wit}
    (hb : BoxInv b) (hd28 : b.depth ≤ 28) (hdist : w.distinct = true) :
    ∃ f : (Fin 8 → Bool) → ℕ,
      buildK32Tri b w = pack1 f ∧
      (∀ u, f u ≤ 3 * 2 ^ b.depth) ∧
      (∀ t : Fin 8 → ℝ,
        eval1 f t = (2 : ℝ) ^ b.depth *
          ((1 - (if w.isT then 1 - boxCoord b t ⟨w.a, by simp [K32Wit.distinct] at hdist; exact hdist.1.1.1.1.1.1.1.1.1.1.1.1.1.1⟩
                 else boxCoord b t ⟨w.a, by simp [K32Wit.distinct] at hdist; exact hdist.1.1.1.1.1.1.1.1.1.1.1.1.1.1⟩)) *
           (1 - (if w.isT then 1 - boxCoord b t ⟨w.b, by simp [K32Wit.distinct] at hdist; exact hdist.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
                 else boxCoord b t ⟨w.b, by simp [K32Wit.distinct] at hdist; exact hdist.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩)) *
           triT
             (if w.isT then 1 - boxCoord b t ⟨w.x0, by simp [K32Wit.distinct] at hdist; exact hdist.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
              else boxCoord b t ⟨w.x0, by simp [K32Wit.distinct] at hdist; exact hdist.1.1.1.1.1.1.1.1.1.1.1.1.2⟩)
             (if w.isT then 1 - boxCoord b t ⟨w.x1, by simp [K32Wit.distinct] at hdist; exact hdist.1.1.1.1.1.1.1.1.1.1.1.2⟩
              else boxCoord b t ⟨w.x1, by simp [K32Wit.distinct] at hdist; exact hdist.1.1.1.1.1.1.1.1.1.1.1.2⟩)
             (if w.isT then 1 - boxCoord b t ⟨w.x2, by simp [K32Wit.distinct] at hdist; exact hdist.1.1.1.1.1.1.1.1.1.1.2⟩
              else boxCoord b t ⟨w.x2, by simp [K32Wit.distinct] at hdist; exact hdist.1.1.1.1.1.1.1.1.1.1.2⟩))) := by
  simp only [K32Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hdist
  rcases hdist with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha8, hb8⟩, h08⟩, h18⟩, h28⟩, hab⟩, ha0⟩, ha1⟩, ha2⟩, hb0⟩, hb1⟩, hb2⟩, h01⟩, h02⟩, h12⟩
  let fa : Fin 8 := ⟨w.a, ha8⟩; let fb : Fin 8 := ⟨w.b, hb8⟩
  let f0 : Fin 8 := ⟨w.x0, h08⟩; let f1 : Fin 8 := ⟨w.x1, h18⟩; let f2 : Fin 8 := ⟨w.x2, h28⟩
  have hne : ∀ (x y : Fin 8), x.val ≠ y.val → x ≠ y := fun x y h hxy => h (congrArg Fin.val hxy)
  have hsh_le : b.getSh w.a + b.getSh w.b + b.getSh w.x0 + b.getSh w.x1 + b.getSh w.x2 ≤ b.depth :=
    sum_five_sh_le hb (hne fa fb hab) (hne fa f0 ha0) (hne fa f1 ha1) (hne fa f2 ha2)
      (hne fb f0 hb0) (hne fb f1 hb1) (hne fb f2 hb2) (hne f0 f1 h01) (hne f0 f2 h02) (hne f1 f2 h12)
  let da := 2 ^ b.getSh w.a; let db := 2 ^ b.getSh w.b
  let d0 := 2 ^ b.getSh w.x0; let d1 := 2 ^ b.getSh w.x1; let d2 := 2 ^ b.getSh w.x2
  let wa := witEnds b w.a w.isT; let wb := witEnds b w.b w.isT
  let w0 := witEnds b w.x0 w.isT; let w1 := witEnds b w.x1 w.isT; let w2 := witEnds b w.x2 w.isT
  let qa := (da - wa.1, da - wa.2); let qb := (db - wb.1, db - wb.2)
  let q0 := (d0 - w0.1, d0 - w0.2); let q1 := (d1 - w1.1, d1 - w1.2); let q2 := (d2 - w2.1, d2 - w2.2)
  let rem := b.depth - (b.getSh w.a + b.getSh w.b + b.getSh w.x0 + b.getSh w.x1 + b.getSh w.x2)
  let sc := 2 ^ rem
  let c1 : ℕ → ℕ × ℕ := fun e =>
    if e == w.a then qa else if e == w.b then qb
    else if e == w.x0 then (d0, d0) else if e == w.x1 then q1 else if e == w.x2 then q2 else (1, 1)
  let c2 : ℕ → ℕ × ℕ := fun e =>
    if e == w.a then qa else if e == w.b then qb
    else if e == w.x0 then q0 else if e == w.x1 then w1 else if e == w.x2 then q2 else (1, 1)
  let c3 : ℕ → ℕ × ℕ := fun e =>
    if e == w.a then qa else if e == w.b then qb
    else if e == w.x0 then q0 else if e == w.x1 then q1 else if e == w.x2 then w2 else (1, 1)
  have hcomp_eval (e : Fin 8) (t : Fin 8 → ℝ) :
      ((1 - t e) * ((2 ^ b.getSh e.val - (witEnds b e.val w.isT).1 : ℕ) : ℝ) +
       t e * ((2 ^ b.getSh e.val - (witEnds b e.val w.isT).2 : ℕ) : ℝ)) =
      (2 : ℝ) ^ b.getSh e.val * (1 - (if w.isT then 1 - boxCoord b t e else boxCoord b t e)) := by
    have hle := witEnds_le hb e w.isT
    rw [Nat.cast_sub hle.1, Nat.cast_sub hle.2]
    have hev := witEnds_eval hb t e w.isT
    push_cast; linarith
  have hbound_c (cf : ℕ → ℕ × ℕ)
      (hca : (cf w.a).1 ≤ da ∧ (cf w.a).2 ≤ da)
      (hcb : (cf w.b).1 ≤ db ∧ (cf w.b).2 ≤ db)
      (hc0 : (cf w.x0).1 ≤ d0 ∧ (cf w.x0).2 ≤ d0)
      (hc1 : (cf w.x1).1 ≤ d1 ∧ (cf w.x1).2 ≤ d1)
      (hc2 : (cf w.x2).1 ≤ d2 ∧ (cf w.x2).2 ≤ d2)
      (hrest : ∀ e : Fin 8, e.val ≠ w.a → e.val ≠ w.b → e.val ≠ w.x0 → e.val ≠ w.x1 → e.val ≠ w.x2 → cf e.val = (1, 1)) :
      ∀ u, rank1Fun sc cf u ≤ 2 ^ b.depth := fun u => by
    unfold rank1Fun
    let S : Finset (Fin 8) := {fa, fb, f0, f1, f2}
    have h1' : (∏ e : Fin 8, if u e then (cf e.val).2 else (cf e.val).1) =
        ∏ e ∈ S, (if u e then (cf e.val).2 else (cf e.val).1) := by
      symm; apply Finset.prod_subset (Finset.subset_univ _)
      intro e _ hnot
      have hna : e.val ≠ w.a := fun h => hnot (by simp [S, fa, Fin.ext_iff, h])
      have hnb : e.val ≠ w.b := fun h => hnot (by simp [S, fb, Fin.ext_iff, h])
      have hn0 : e.val ≠ w.x0 := fun h => hnot (by simp [S, f0, Fin.ext_iff, h])
      have hn1 : e.val ≠ w.x1 := fun h => hnot (by simp [S, f1, Fin.ext_iff, h])
      have hn2 : e.val ≠ w.x2 := fun h => hnot (by simp [S, f2, Fin.ext_iff, h])
      simp [hrest e hna hnb hn0 hn1 hn2]
    rw [h1']
    have hS : (∏ e ∈ S, (if u e then (cf e.val).2 else (cf e.val).1)) ≤ da * (db * (d0 * (d1 * d2))) := by
      simp only [S]
      rw [Finset.prod_insert (by simp [hne fa fb hab, hne fa f0 ha0, hne fa f1 ha1, hne fa f2 ha2]),
          Finset.prod_insert (by simp [hne fb f0 hb0, hne fb f1 hb1, hne fb f2 hb2]),
          Finset.prod_insert (by simp [hne f0 f1 h01, hne f0 f2 h02]),
          Finset.prod_insert (by simp [hne f1 f2 h12]),
          Finset.prod_singleton]
      exact Nat.mul_le_mul (by cases u fa <;> [exact hca.1; exact hca.2])
        (Nat.mul_le_mul (by cases u fb <;> [exact hcb.1; exact hcb.2])
          (Nat.mul_le_mul (by cases u f0 <;> [exact hc0.1; exact hc0.2])
            (Nat.mul_le_mul (by cases u f1 <;> [exact hc1.1; exact hc1.2])
              (by cases u f2 <;> [exact hc2.1; exact hc2.2]))))
    calc sc * (∏ e ∈ S, (if u e then (cf e.val).2 else (cf e.val).1))
        ≤ sc * (da * (db * (d0 * (d1 * d2)))) := Nat.mul_le_mul_left sc hS
      _ = 2 ^ b.depth := by dsimp only [sc, rem, da, db, d0, d1, d2]; simp only [← pow_add]; congr 1; omega
  have hqa_le : qa.1 ≤ da ∧ qa.2 ≤ da := ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
  have hqb_le : qb.1 ≤ db ∧ qb.2 ≤ db := ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
  have hq0_le : q0.1 ≤ d0 ∧ q0.2 ≤ d0 := ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
  have hq1_le : q1.1 ≤ d1 ∧ q1.2 ≤ d1 := ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
  have hq2_le : q2.1 ≤ d2 ∧ q2.2 ≤ d2 := ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
  have hbd1 : ∀ u, rank1Fun sc c1 u ≤ 2 ^ b.depth := hbound_c c1
    (by simp [c1, hqa_le]) (by simp [c1, hab.symm, hqb_le]) (by simp [c1, ha0.symm, hb0.symm])
    (by simp [c1, ha1.symm, hb1.symm, h01.symm, hq1_le]) (by simp [c1, ha2.symm, hb2.symm, h02.symm, h12.symm, hq2_le])
    (fun e hna hnb hn0 hn1 hn2 => by simp [c1, hna, hnb, hn0, hn1, hn2])
  have hbd2 : ∀ u, rank1Fun sc c2 u ≤ 2 ^ b.depth := hbound_c c2
    (by simp [c2, hqa_le]) (by simp [c2, hab.symm, hqb_le]) (by simp [c2, ha0.symm, hb0.symm, hq0_le])
    (by simp only [c2, ha1.symm, hb1.symm, h01.symm, beq_iff_eq, beq_self_eq_true, ↓reduceIte]; simpa [w1, d1, f1] using witEnds_le hb f1 w.isT)
    (by simp [c2, ha2.symm, hb2.symm, h02.symm, h12.symm, hq2_le])
    (fun e hna hnb hn0 hn1 hn2 => by simp [c2, hna, hnb, hn0, hn1, hn2])
  have hbd3 : ∀ u, rank1Fun sc c3 u ≤ 2 ^ b.depth := hbound_c c3
    (by simp [c3, hqa_le]) (by simp [c3, hab.symm, hqb_le]) (by simp [c3, ha0.symm, hb0.symm, hq0_le])
    (by simp [c3, ha1.symm, hb1.symm, h01.symm, hq1_le])
    (by simp only [c3, ha2.symm, hb2.symm, h02.symm, h12.symm, beq_iff_eq, beq_self_eq_true, ↓reduceIte]; simpa [w2, d2, f2] using witEnds_le hb f2 w.isT)
    (fun e hna hnb hn0 hn1 hn2 => by simp [c3, hna, hnb, hn0, hn1, hn2])
  have hltB (f : (Fin 8 → Bool) → ℕ) (hf : ∀ u, f u ≤ 2 ^ b.depth) : ∀ u, f u < B := fun u =>
    lt_of_le_of_lt (hf u) (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hd28) (by decide))
  refine ⟨fun u => rank1Fun sc c1 u + rank1Fun sc c2 u + rank1Fun sc c3 u, ?_, fun u => by rw [show 3 * 2 ^ b.depth = 2 ^ b.depth + 2 ^ b.depth + 2 ^ b.depth by ring]; exact Nat.add_le_add (Nat.add_le_add (hbd1 u) (hbd2 u)) (hbd3 u), ?_⟩
  · change rank1 sc c1 + rank1 sc c2 + rank1 sc c3 = _
    rw [rank1_eq_pack1 sc c1 (hltB _ hbd1), rank1_eq_pack1 sc c2 (hltB _ hbd2),
        rank1_eq_pack1 sc c3 (hltB _ hbd3), pack1_add, pack1_add]
  · intro t
    rw [eval1_add, eval1_add, eval1_rank1Fun, eval1_rank1Fun, eval1_rank1Fun]
    have heval_c (cf : ℕ → ℕ × ℕ) (hrest : ∀ e : Fin 8, e.val ≠ w.a → e.val ≠ w.b → e.val ≠ w.x0 → e.val ≠ w.x1 → e.val ≠ w.x2 → cf e.val = (1, 1)) :
        (∏ e : Fin 8, ((1 - t e) * ((cf e.val).1 : ℝ) + t e * ((cf e.val).2 : ℝ))) =
        ((1 - t fa) * ((cf w.a).1 : ℝ) + t fa * ((cf w.a).2 : ℝ)) *
        (((1 - t fb) * ((cf w.b).1 : ℝ) + t fb * ((cf w.b).2 : ℝ)) *
         (((1 - t f0) * ((cf w.x0).1 : ℝ) + t f0 * ((cf w.x0).2 : ℝ)) *
          (((1 - t f1) * ((cf w.x1).1 : ℝ) + t f1 * ((cf w.x1).2 : ℝ)) *
           ((1 - t f2) * ((cf w.x2).1 : ℝ) + t f2 * ((cf w.x2).2 : ℝ))))) := by
      let S : Finset (Fin 8) := {fa, fb, f0, f1, f2}
      have h1' : (∏ e : Fin 8, ((1 - t e) * ((cf e.val).1 : ℝ) + t e * ((cf e.val).2 : ℝ))) =
          ∏ e ∈ S, ((1 - t e) * ((cf e.val).1 : ℝ) + t e * ((cf e.val).2 : ℝ)) := by
        symm; apply Finset.prod_subset (Finset.subset_univ _)
        intro e _ hnot
        have hna : e.val ≠ w.a := fun h => hnot (by simp [S, fa, Fin.ext_iff, h])
        have hnb : e.val ≠ w.b := fun h => hnot (by simp [S, fb, Fin.ext_iff, h])
        have hn0 : e.val ≠ w.x0 := fun h => hnot (by simp [S, f0, Fin.ext_iff, h])
        have hn1 : e.val ≠ w.x1 := fun h => hnot (by simp [S, f1, Fin.ext_iff, h])
        have hn2 : e.val ≠ w.x2 := fun h => hnot (by simp [S, f2, Fin.ext_iff, h])
        rw [hrest e hna hnb hn0 hn1 hn2]; push_cast; ring
      rw [h1']; simp only [S]
      rw [Finset.prod_insert (by simp [hne fa fb hab, hne fa f0 ha0, hne fa f1 ha1, hne fa f2 ha2]),
          Finset.prod_insert (by simp [hne fb f0 hb0, hne fb f1 hb1, hne fb f2 hb2]),
          Finset.prod_insert (by simp [hne f0 f1 h01, hne f0 f2 h02]),
          Finset.prod_insert (by simp [hne f1 f2 h12]),
          Finset.prod_singleton]
    rw [heval_c c1 (fun e hna hnb hn0 hn1 hn2 => by simp [c1, hna, hnb, hn0, hn1, hn2]),
        heval_c c2 (fun e hna hnb hn0 hn1 hn2 => by simp [c2, hna, hnb, hn0, hn1, hn2]),
        heval_c c3 (fun e hna hnb hn0 hn1 hn2 => by simp [c3, hna, hnb, hn0, hn1, hn2])]
    have hqa_ev : ((1 - t fa) * (qa.1 : ℝ) + t fa * (qa.2 : ℝ)) =
        (2 : ℝ) ^ b.getSh w.a * (1 - (if w.isT then 1 - boxCoord b t fa else boxCoord b t fa)) := by
      simpa [qa, da, wa, fa] using hcomp_eval fa t
    have hqb_ev : ((1 - t fb) * (qb.1 : ℝ) + t fb * (qb.2 : ℝ)) =
        (2 : ℝ) ^ b.getSh w.b * (1 - (if w.isT then 1 - boxCoord b t fb else boxCoord b t fb)) := by
      simpa [qb, db, wb, fb] using hcomp_eval fb t
    have hq0_ev : ((1 - t f0) * (q0.1 : ℝ) + t f0 * (q0.2 : ℝ)) =
        (2 : ℝ) ^ b.getSh w.x0 * (1 - (if w.isT then 1 - boxCoord b t f0 else boxCoord b t f0)) := by
      simpa [q0, d0, w0, f0] using hcomp_eval f0 t
    have hq1_ev : ((1 - t f1) * (q1.1 : ℝ) + t f1 * (q1.2 : ℝ)) =
        (2 : ℝ) ^ b.getSh w.x1 * (1 - (if w.isT then 1 - boxCoord b t f1 else boxCoord b t f1)) := by
      simpa [q1, d1, w1, f1] using hcomp_eval f1 t
    have hq2_ev : ((1 - t f2) * (q2.1 : ℝ) + t f2 * (q2.2 : ℝ)) =
        (2 : ℝ) ^ b.getSh w.x2 * (1 - (if w.isT then 1 - boxCoord b t f2 else boxCoord b t f2)) := by
      simpa [q2, d2, w2, f2] using hcomp_eval f2 t
    have hw1_ev : ((1 - t f1) * (w1.1 : ℝ) + t f1 * (w1.2 : ℝ)) =
        (2 : ℝ) ^ b.getSh w.x1 * (if w.isT then 1 - boxCoord b t f1 else boxCoord b t f1) := by
      simpa [w1, f1] using witEnds_eval hb t f1 w.isT
    have hw2_ev : ((1 - t f2) * (w2.1 : ℝ) + t f2 * (w2.2 : ℝ)) =
        (2 : ℝ) ^ b.getSh w.x2 * (if w.isT then 1 - boxCoord b t f2 else boxCoord b t f2) := by
      simpa [w2, f2] using witEnds_eval hb t f2 w.isT
    have hd0_ev : ((1 - t f0) * (d0 : ℝ) + t f0 * (d0 : ℝ)) = (2 : ℝ) ^ b.getSh w.x0 := by
      dsimp only [d0]; push_cast; ring
    have hpow : (sc : ℝ) * (2 : ℝ) ^ b.getSh w.a * (2 : ℝ) ^ b.getSh w.b *
        (2 : ℝ) ^ b.getSh w.x0 * (2 : ℝ) ^ b.getSh w.x1 * (2 : ℝ) ^ b.getSh w.x2 = (2 : ℝ) ^ b.depth := by
      dsimp only [sc, rem]; push_cast; simp only [← pow_add]; congr 1; omega
    simp only [c1, c2, c3, beq_self_eq_true, ↓reduceIte,
      beq_iff_eq, hab.symm, ha0.symm, ha1.symm, ha2.symm, hb0.symm, hb1.symm, hb2.symm, h01.symm, h02.symm, h12.symm]
    rw [hqa_ev, hqb_ev, hq0_ev, hq1_ev, hq2_ev, hw1_ev, hw2_ev, hd0_ev]
    set ya := if w.isT then 1 - boxCoord b t fa else boxCoord b t fa
    set yb := if w.isT then 1 - boxCoord b t fb else boxCoord b t fb
    set y0 := if w.isT then 1 - boxCoord b t f0 else boxCoord b t f0
    set y1 := if w.isT then 1 - boxCoord b t f1 else boxCoord b t f1
    set y2 := if w.isT then 1 - boxCoord b t f2 else boxCoord b t f2
    rw [triT_eq_alt, ← hpow]; ring

/-! ## 8. Connecting `packMask8 m` to Truth-Table Functions -/

def bits8 (u : Fin 8 → Bool) : ℕ :=
  (if u 0 then 1 else 0) + (if u 1 then 2 else 0) + (if u 2 then 4 else 0) +
  (if u 3 then 8 else 0) + (if u 4 then 16 else 0) + (if u 5 then 32 else 0) +
  (if u 6 then 64 else 0) + (if u 7 then 128 else 0)

def maskFun (m : ℕ) (u : Fin 8 → Bool) : ℕ :=
  if m.testBit (bits8 u) then 1 else 0

noncomputable def evalMask8 (m : ℕ) (p : Fin 8 → ℝ) : ℝ :=
  ∑ u : Fin 8 → Bool, (∏ e : Fin 8, if u e then p e else 1 - p e) *
    (if m.testBit (bits8 u) then (1 : ℝ) else 0)

private lemma eval1_maskFun (m : ℕ) (p : Fin 8 → ℝ) :
    eval1 (maskFun m) p = evalMask8 m p := by
  unfold eval1 evalMask8 maskFun
  apply Finset.sum_congr rfl; intro u _; cases m.testBit (bits8 u) <;> simp

private lemma packMask8_eq_pack1 (m : ℕ) : packMask8 m = pack1 (maskFun m) := by
  -- Prove general inductive form for `packAux n m idx (2^(7-n))`!
  have haux : ∀ (n : ℕ) (hn : n ≤ 8) (idx : ℕ),
      packAux n m idx (2 ^ (8 - n)) =
      ∑ v : Fin n → Bool,
        (if m.testBit (idx + ∑ i : Fin n, (if v i then 2 ^ (8 - n + i.val) else 0)) then 1 else 0) *
        B ^ (∑ i : Fin n, (if v i then 3 ^ (8 - n + i.val) else 0)) := by
    intro n; induction n with
    | zero =>
      intro _ idx
      have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext v; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim v Fin.elim0
      rw [huniv, Finset.sum_singleton]
      simp only [packAux, Finset.univ_eq_empty, Finset.sum_empty, add_zero, pow_zero, mul_one]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
      have h1 : (m / 2 ^ idx % 2 != 0) = (m / 2 ^ idx % 2 == 1) := by
        have hlt : m / 2 ^ idx % 2 < 2 := Nat.mod_lt _ (by decide)
        interval_cases (m / 2 ^ idx % 2) <;> rfl
      rw [h1]
    | succ n ih =>
      intro hn idx
      unfold packAux
      have hstr : 2 ^ (8 - (n + 1)) + 2 ^ (8 - (n + 1)) = 2 ^ (8 - n) := by
        rw [show 8 - n = (8 - (n + 1)) + 1 by omega, pow_succ]; ring
      rw [hstr, ih (by omega) idx, ih (by omega) (idx + 2 ^ (8 - (n + 1)))]
      dsimp only
      rw [powB3_eq ⟨7 - n, by omega⟩]
      have hp3 : pow3 (7 - n) = 3 ^ (7 - n) := pow3_eq_three_pow ⟨7 - n, by omega⟩
      have hB : 2 ^ (pow3 (7 - n) * W) = B ^ (3 ^ (8 - (n + 1))) := by
        rw [hp3, show 8 - (n + 1) = 7 - n by omega, mul_comm, pow_mul]
      rw [hB, Finset.sum_mul]
      -- Split `Fin (n + 1) → Bool` via `Fin.cons`!
      let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
        { toFun := fun ⟨b, t⟩ => Fin.cons b t
          invFun := fun s => (s 0, fun i => s i.succ)
          left_inv := fun ⟨b, t⟩ => by simp
          right_inv := fun s => by ext i; cases i using Fin.cases <;> simp }
      symm
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      congr 1
      · apply Finset.sum_congr rfl; intro t _
        simp only [e, Equiv.coe_fn_mk]
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ↓reduceIte, zero_add]
        have hidx : ∀ i : Fin n, 8 - (n + 1) + i.succ.val = 8 - n + i.val := fun i => by simp; omega
        simp_rw [hidx]
      · apply Finset.sum_congr rfl; intro t _
        simp only [e, Equiv.coe_fn_mk]
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, ↓reduceIte, Fin.val_zero, add_zero]
        have hidx : ∀ i : Fin n, 8 - (n + 1) + i.succ.val = 8 - n + i.val := fun i => by simp; omega
        simp_rw [hidx]
        rw [add_assoc, add_comm (3 ^ (8 - (n + 1))), pow_add, mul_assoc]
  unfold packMask8
  rw [show (1 : ℕ) = 2 ^ (7 - 7) by rfl, haux 8 le_rfl 0, pack1_eq_sum]
  apply Finset.sum_congr rfl; intro u _
  have hb : 0 + ∑ i : Fin 8, (if u i then 2 ^ (7 - 7 + i.val) else 0) = bits8 u := by
    rw [zero_add, Fin.sum_univ_eight]; unfold bits8; simp
  have h3 : ∑ i : Fin 8, (if u i then 3 ^ (7 - 7 + i.val) else 0) = idx3Bool u := by
    unfold idx3Bool; apply Finset.sum_congr rfl; intro i _; cases u i <;> simp
  rw [hb, h3]; rfl

/-! ## 9. Master Pure-Kernel Soundness Theorem (ALL odd `n = 7 + 2k ≥ 7`) -/

private lemma checkStrict8_sound {box : Box8} {fH fT : (Fin 8 → Bool) → ℕ} {wit : K32Wit}
    (hinv : BoxInv box) (hbH : ∀ u, fH u ≤ 2 ^ box.depth) (hbT : ∀ u, fT u ≤ 2 ^ box.depth)
    (hchk : checkStrict8 box (pack1 fH) (pack1 fT) wit = true)
    (t : Fin 8 → ℝ) (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1)
    {m k : ℕ} (hmk : m = k + 2) (hm : 0 < m) {w : ℝ} {u : I}
    (hw : IsGreatest (groupPairsValues m) w) :
    min ((u : ℝ) ^ k * (eval1 fH t / (2 : ℝ) ^ box.depth))
        ((1 - (u : ℝ)) ^ k * (eval1 fT t / (2 : ℝ) ^ box.depth)) ≤ w := by
  simp only [checkStrict8, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hd28, hdist⟩, hside_raw, hHT_raw⟩
  obtain ⟨fA, hfA_eq, hfA_le, hfA_ev⟩ := buildK32And_spec hinv hd28 hdist
  obtain ⟨fK, hfK_eq, hfK_le, hfK_ev⟩ := buildK32Tri_spec hinv hd28 hdist
  rw [hfA_eq] at hside_raw
  rw [hfA_eq, hfK_eq] at hHT_raw
  have hD : (0 : ℝ) < (2 : ℝ) ^ box.depth := by positivity
  have hD2 : (0 : ℝ) < ((2 : ℝ) ^ box.depth) ^ 2 := sq_pos_of_pos hD
  have hdist' := hdist
  simp only [K32Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hdist'
  let fa : Fin 8 := ⟨wit.a, hdist'.1.1.1.1.1.1.1.1.1.1.1.1.1.1⟩
  let fb : Fin 8 := ⟨wit.b, hdist'.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  let f0 : Fin 8 := ⟨wit.x0, hdist'.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  let f1 : Fin 8 := ⟨wit.x1, hdist'.1.1.1.1.1.1.1.1.1.1.1.2⟩
  let f2 : Fin 8 := ⟨wit.x2, hdist'.1.1.1.1.1.1.1.1.1.1.2⟩
  let ya := if wit.isT then 1 - boxCoord box t fa else boxCoord box t fa
  let yb := if wit.isT then 1 - boxCoord box t fb else boxCoord box t fb
  let y0 := if wit.isT then 1 - boxCoord box t f0 else boxCoord box t f0
  let y1 := if wit.isT then 1 - boxCoord box t f1 else boxCoord box t f1
  let y2 := if wit.isT then 1 - boxCoord box t f2 else boxCoord box t f2
  have hmem_inv (i : Fin 8) (inv : Bool) :
      (if inv then 1 - boxCoord box t i else boxCoord box t i) ∈ Set.Icc (0 : ℝ) 1 := by
    have hbc := boxCoord_mem_Icc hinv ht i
    cases inv; exact hbc; exact ⟨sub_nonneg.mpr hbc.2, sub_le_self _ hbc.1⟩
  have hya : ya ∈ Set.Icc (0 : ℝ) 1 := hmem_inv fa wit.isT
  have hyb : yb ∈ Set.Icc (0 : ℝ) 1 := hmem_inv fb wit.isT
  have hy0 : y0 ∈ Set.Icc (0 : ℝ) 1 := hmem_inv f0 wit.isT
  have hy1 : y1 ∈ Set.Icc (0 : ℝ) 1 := hmem_inv f1 wit.isT
  have hy2 : y2 ∈ Set.Icc (0 : ℝ) 1 := hmem_inv f2 wit.isT
  rw [pack1_mul, pack1_mul] at hHT_raw
  have hp : 2 ^ box.depth ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hd28
  have hHT_L : ∀ i < 6561, conv fH fT i < Tguard := fun i _ =>
    lt_of_le_of_lt (le_trans (conv_le hbH hbT i) (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hp))) (by decide)
  have hHT_R : ∀ i < 6561, conv fA fK i < Tguard := fun i _ => by
    have hp3 : 3 * 2 ^ box.depth ≤ 3 * 2 ^ 28 := Nat.mul_le_mul_left _ hp
    exact lt_of_le_of_lt (le_trans (conv_le hfA_le hfK_le i) (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hp3))) (by decide)
  have hHT_ev := eval2_le_of_le ht (allLe6561_sound hHT_L hHT_R hHT_raw)
  rw [eval2_conv, eval2_conv, hfA_ev t, hfK_ev t] at hHT_ev
  have hHT : (eval1 fH t / (2 : ℝ) ^ box.depth) * (eval1 fT t / (2 : ℝ) ^ box.depth) ≤
      (ya * yb * (y0 * y1 * y2)) * ((1 - ya) * (1 - yb) * triT y0 y1 y2) := by
    rw [div_mul_div_comm, ← sq, div_le_iff₀ hD2]
    have heq : (2 : ℝ) ^ box.depth * (ya * yb * (y0 * y1 * y2)) *
        ((2 : ℝ) ^ box.depth * ((1 - ya) * (1 - yb) * triT y0 y1 y2)) =
        (ya * yb * (y0 * y1 * y2)) * ((1 - ya) * (1 - yb) * triT y0 y1 y2) * ((2 : ℝ) ^ box.depth) ^ 2 := by ring
    linarith
  have hlt_em (g : (Fin 8 → Bool) → ℕ) (hg : ∀ v, g v ≤ 2 ^ box.depth) :
      ∀ i < 6561, embed1 g i < Tguard := fun i _ =>
    lt_of_le_of_lt (embed1_le hg i) (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hd28) (by decide))
  cases hisT : wit.isT
  · simp only [hisT, Bool.false_eq_true, ↓reduceIte] at hside_raw
    have hpt := allLe6561_sound (hlt_em fH hbH) (hlt_em fA hfA_le) hside_raw
    have hdom_raw : eval1 fH t ≤ eval1 fA t := eval1_le_of_le ht fun v => by
      have := hpt (idx3Bool v) (lt_trans (idx3Bool_lt v) (by decide))
      rwa [embed1_idx3Bool, embed1_idx3Bool] at this
    rw [hfA_ev t] at hdom_raw
    have hdomH : eval1 fH t / (2 : ℝ) ^ box.depth ≤ ya * yb * (y0 * y1 * y2) := by
      rw [div_le_iff₀ hD]; linarith
    exact wgm2_dom_floorPay_le hmk hm hw
      (div_nonneg (eval1_nonneg fH ht) hD.le) (div_nonneg (eval1_nonneg fT ht) hD.le)
      hya hyb hy0 hy1 hy2 hdomH hHT
  · simp only [hisT, ↓reduceIte] at hside_raw
    have hpt := allLe6561_sound (hlt_em fT hbT) (hlt_em fA hfA_le) hside_raw
    have hdom_raw : eval1 fT t ≤ eval1 fA t := eval1_le_of_le ht fun v => by
      have := hpt (idx3Bool v) (lt_trans (idx3Bool_lt v) (by decide))
      rwa [embed1_idx3Bool, embed1_idx3Bool] at this
    rw [hfA_ev t] at hdom_raw
    have hdomT : eval1 fT t / (2 : ℝ) ^ box.depth ≤ ya * yb * (y0 * y1 * y2) := by
      rw [div_le_iff₀ hD]; linarith
    exact wgm2_dom_floorPay_le_swap hmk hm hw
      (div_nonneg (eval1_nonneg fH ht) hD.le) (div_nonneg (eval1_nonneg fT ht) hD.le)
      hya hyb hy0 hy1 hy2 hdomT hHT

private lemma checkSec8_sound {box : Box8} {fH fT : (Fin 8 → Bool) → ℕ} {wit : K32Wit}
    (hinv : BoxInv box) (hbH : ∀ u, fH u ≤ 2 ^ box.depth) (hbT : ∀ u, fT u ≤ 2 ^ box.depth)
    (hchk : checkSec8 box (pack1 fH) (pack1 fT) wit = true)
    (t : Fin 8 → ℝ) (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1)
    {m k : ℕ} (hmk : m = k + 2) (hm : 0 < m) {w : ℝ} {u : I}
    (hw : IsGreatest (groupPairsValues m) w) :
    min ((u : ℝ) ^ k * (eval1 fH t / (2 : ℝ) ^ box.depth))
        ((1 - (u : ℝ)) ^ k * (eval1 fT t / (2 : ℝ) ^ box.depth)) ≤ w := by
  simp only [checkSec8, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hd28, hdist⟩, ⟨hlo_raw, hHT_raw⟩, hSec_raw⟩
  obtain ⟨fA, hfA_eq, hfA_le, hfA_ev⟩ := buildK32And_spec hinv hd28 hdist
  obtain ⟨fK, hfK_eq, hfK_le, hfK_ev⟩ := buildK32Tri_spec hinv hd28 hdist
  rw [hfK_eq] at hlo_raw
  rw [hfA_eq, hfK_eq] at hHT_raw hSec_raw
  have hD : (0 : ℝ) < (2 : ℝ) ^ box.depth := by positivity
  have hD2 : (0 : ℝ) < ((2 : ℝ) ^ box.depth) ^ 2 := sq_pos_of_pos hD
  have hdist' := hdist
  simp only [K32Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hdist'
  let fa : Fin 8 := ⟨wit.a, hdist'.1.1.1.1.1.1.1.1.1.1.1.1.1.1⟩
  let fb : Fin 8 := ⟨wit.b, hdist'.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  let f0 : Fin 8 := ⟨wit.x0, hdist'.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  let f1 : Fin 8 := ⟨wit.x1, hdist'.1.1.1.1.1.1.1.1.1.1.1.2⟩
  let f2 : Fin 8 := ⟨wit.x2, hdist'.1.1.1.1.1.1.1.1.1.1.2⟩
  let ya := if wit.isT then 1 - boxCoord box t fa else boxCoord box t fa
  let yb := if wit.isT then 1 - boxCoord box t fb else boxCoord box t fb
  let y0 := if wit.isT then 1 - boxCoord box t f0 else boxCoord box t f0
  let y1 := if wit.isT then 1 - boxCoord box t f1 else boxCoord box t f1
  let y2 := if wit.isT then 1 - boxCoord box t f2 else boxCoord box t f2
  have hmem_inv (i : Fin 8) (inv : Bool) :
      (if inv then 1 - boxCoord box t i else boxCoord box t i) ∈ Set.Icc (0 : ℝ) 1 := by
    have hbc := boxCoord_mem_Icc hinv ht i
    cases inv; exact hbc; exact ⟨sub_nonneg.mpr hbc.2, sub_le_self _ hbc.1⟩
  have hya : ya ∈ Set.Icc (0 : ℝ) 1 := hmem_inv fa wit.isT
  have hyb : yb ∈ Set.Icc (0 : ℝ) 1 := hmem_inv fb wit.isT
  have hy0 : y0 ∈ Set.Icc (0 : ℝ) 1 := hmem_inv f0 wit.isT
  have hy1 : y1 ∈ Set.Icc (0 : ℝ) 1 := hmem_inv f1 wit.isT
  have hy2 : y2 ∈ Set.Icc (0 : ℝ) 1 := hmem_inv f2 wit.isT
  have hp : 2 ^ box.depth ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hd28
  have hp3 : 3 * 2 ^ box.depth ≤ 3 * 2 ^ 28 := Nat.mul_le_mul_left _ hp
  rw [pack1_mul, pack1_mul] at hHT_raw
  have hHT_L : ∀ i < 6561, conv fH fT i < Tguard := fun i _ =>
    lt_of_le_of_lt (le_trans (conv_le hbH hbT i) (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hp))) (by decide)
  have hHT_R : ∀ i < 6561, conv fA fK i < Tguard := fun i _ =>
    lt_of_le_of_lt (le_trans (conv_le hfA_le hfK_le i) (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hp3))) (by decide)
  have hHT_ev := eval2_le_of_le ht (allLe6561_sound hHT_L hHT_R hHT_raw)
  rw [eval2_conv, eval2_conv, hfA_ev t, hfK_ev t] at hHT_ev
  have hHT : (eval1 fH t / (2 : ℝ) ^ box.depth) * (eval1 fT t / (2 : ℝ) ^ box.depth) ≤
      (ya * yb * (y0 * y1 * y2)) * ((1 - ya) * (1 - yb) * triT y0 y1 y2) := by
    rw [div_mul_div_comm, ← sq, div_le_iff₀ hD2]
    have heq : (2 : ℝ) ^ box.depth * (ya * yb * (y0 * y1 * y2)) *
        ((2 : ℝ) ^ box.depth * ((1 - ya) * (1 - yb) * triT y0 y1 y2)) =
        (ya * yb * (y0 * y1 * y2)) * ((1 - ya) * (1 - yb) * triT y0 y1 y2) * ((2 : ℝ) ^ box.depth) ^ 2 := by ring
    linarith
  have hlo_and_sec (fO : (Fin 8 → Bool) → ℕ) (hbO : ∀ v, fO v ≤ 2 ^ box.depth)
      (hL : allLe6561 (pack1 fK) (2 * pack1 fO) = true)
      (hS : allLe6561 (16 * (pack1 fH * pack1 fT)) (pack1 fA * (15 * pack1 fK + pack1 fO)) = true) :
      ((1 - ya) * (1 - yb) * triT y0 y1 y2 ≤ 2 * (eval1 fO t / (2 : ℝ) ^ box.depth)) ∧
      (16 * ((eval1 fH t / (2 : ℝ) ^ box.depth) * (eval1 fT t / (2 : ℝ) ^ box.depth)) ≤
        (ya * yb * (y0 * y1 * y2)) * (15 * ((1 - ya) * (1 - yb) * triT y0 y1 y2) + eval1 fO t / (2 : ℝ) ^ box.depth)) := by
    constructor
    · rw [pack1_mul_left] at hL
      have hKL : ∀ i < 6561, embed1 fK i < Tguard := fun i _ =>
        lt_of_le_of_lt (le_trans (embed1_le hfK_le i) hp3) (by decide)
      have hOR : ∀ i < 6561, embed1 (fun v => 2 * fO v) i < Tguard := fun i _ =>
        lt_of_le_of_lt (le_trans (embed1_le (fun v => Nat.mul_le_mul_left 2 (hbO v)) i) (Nat.mul_le_mul_left 2 hp)) (by decide)
      have hpt := allLe6561_sound hKL hOR hL
      have hev1 : eval1 fK t ≤ eval1 (fun v => 2 * fO v) t := eval1_le_of_le ht fun v => by
        have := hpt (idx3Bool v) (lt_trans (idx3Bool_lt v) (by decide))
        rwa [embed1_idx3Bool, embed1_idx3Bool] at this
      rw [eval1_mul_left, hfK_ev t] at hev1
      push_cast at hev1
      rw [mul_div_assoc', le_div_iff₀ hD]; linarith
    · rw [pack1_mul, pack1_mul_left (c := 15), pack1_add, pack1_mul, packVec_mul_left] at hS
      have hSL : ∀ i < 6561, 16 * conv fH fT i < Tguard := fun i _ =>
        lt_of_le_of_lt (Nat.mul_le_mul_left 16 (le_trans (conv_le hbH hbT i) (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hp)))) (by decide)
      have hSR : ∀ i < 6561, conv fA (fun v => 15 * fK v + fO v) i < Tguard := fun i _ => by
        have hbKO : ∀ v, 15 * fK v + fO v ≤ 46 * 2 ^ box.depth := fun v => by
          have := hfK_le v; have := hbO v; omega
        exact lt_of_le_of_lt (le_trans (conv_le hfA_le hbKO i)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp (Nat.mul_le_mul_left 46 hp)))) (by decide)
      have hSec_ev := eval2_le_of_le ht (allLe6561_sound hSL hSR hS)
      rw [eval2_mul_left, eval2_conv, eval2_conv, eval1_add, eval1_mul_left, hfA_ev t, hfK_ev t] at hSec_ev
      push_cast at hSec_ev
      have hmul : 16 * ((eval1 fH t / (2 : ℝ) ^ box.depth) * (eval1 fT t / (2 : ℝ) ^ box.depth)) *
          ((2 : ℝ) ^ box.depth) ^ 2 = 16 * (eval1 fH t * eval1 fT t) := by
        field_simp [hD.ne']
      have hrhs : (ya * yb * (y0 * y1 * y2)) *
          (15 * ((1 - ya) * (1 - yb) * triT y0 y1 y2) + eval1 fO t / (2 : ℝ) ^ box.depth) *
          ((2 : ℝ) ^ box.depth) ^ 2 =
          (2 : ℝ) ^ box.depth * (ya * yb * (y0 * y1 * y2)) *
            (15 * ((2 : ℝ) ^ box.depth * ((1 - ya) * (1 - yb) * triT y0 y1 y2)) + eval1 fO t) := by
        field_simp [hD.ne']
      exact le_of_mul_le_mul_right (by rw [hmul, hrhs]; exact hSec_ev) hD2
  cases hisT : wit.isT
  · simp only [hisT, Bool.false_eq_true, ↓reduceIte] at hlo_raw hSec_raw
    obtain ⟨hlo', hsec'⟩ := hlo_and_sec fT hbT hlo_raw hSec_raw
    exact wgm2_secant_floorPay_le hmk hm hw
      (div_nonneg (eval1_nonneg fH ht) hD.le) (div_nonneg (eval1_nonneg fT ht) hD.le)
      hya hyb hy0 hy1 hy2 hlo' hHT hsec'
  · simp only [hisT, ↓reduceIte] at hlo_raw hSec_raw
    obtain ⟨hlo', hsec'⟩ := hlo_and_sec fH hbH hlo_raw hSec_raw
    exact wgm2_secant_floorPay_le_swap hmk hm hw
      (div_nonneg (eval1_nonneg fH ht) hD.le) (div_nonneg (eval1_nonneg fT ht) hD.le)
      hya hyb hy0 hy1 hy2 hlo' hHT hsec'

private lemma checkTree8_sound_aux :
    ∀ (tr : Cert8) (box : Box8) (fH fT : (Fin 8 → Bool) → ℕ),
      BoxInv box →
      (∀ u, fH u ≤ 2 ^ box.depth) →
      (∀ u, fT u ≤ 2 ^ box.depth) →
      checkTree8Aux box (pack1 fH) (pack1 fT) tr = true →
      ∀ (t : Fin 8 → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ {m k : ℕ}, m = k + 2 → 0 < m → ∀ {w : ℝ} {u : I},
        IsGreatest (groupPairsValues m) w →
        min ((u : ℝ) ^ k * (eval1 fH t / (2 : ℝ) ^ box.depth))
            ((1 - (u : ℝ)) ^ k * (eval1 fT t / (2 : ℝ) ^ box.depth)) ≤ w
  | .split ax L R, box, fH, fT, hinv, hbH, hbT, hchk, t, ht, m, k, hmk, hm, w, u, hw => by
    simp only [checkTree8Aux, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hax8, hd28⟩, hL⟩, hR⟩
    let fax : Fin 8 := ⟨ax, hax8⟩
    have hHlt : ∀ v, fH v < B / 2 := fun v =>
      lt_of_le_of_lt (hbH v) (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hd28.le) (by decide))
    have hTlt : ∀ v, fT v < B / 2 := fun v =>
      lt_of_le_of_lt (hbT v) (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hd28.le) (by decide))
    by_cases hhalf : t fax ≤ (1 : ℝ) / 2
    · let tL := Function.update t fax (2 * t fax)
      have htL : ∀ i, tL i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
        by_cases hi : i = fax
        · subst hi; simp only [tL, Function.update_self]; constructor <;> linarith [(ht fax).1]
        · simp only [tL, Function.update_of_ne hi]; exact ht i
      rw [splitL_pack1 (k := fax) hHlt, splitL_pack1 (k := fax) hTlt] at hL
      have hbHL : ∀ v, splitLFun fax fH v ≤ 2 ^ (splitBoxL box fax.val).depth := fun v => by
        rw [splitBoxL_depth, pow_succ]; unfold splitLFun
        split_ifs <;> have := hbH v <;> have := hbH (Function.update v fax false) <;> omega
      have hbTL : ∀ v, splitLFun fax fT v ≤ 2 ^ (splitBoxL box fax.val).depth := fun v => by
        rw [splitBoxL_depth, pow_succ]; unfold splitLFun
        split_ifs <;> have := hbT v <;> have := hbT (Function.update v fax false) <;> omega
      have hrec := checkTree8_sound_aux L (splitBoxL box fax.val) (splitLFun fax fH) (splitLFun fax fT)
        (splitBoxL_inv hinv fax) hbHL hbTL hL tL htL hmk hm (u := u) hw
      have hd : (2 : ℝ) ^ (splitBoxL box fax.val).depth = 2 * (2 : ℝ) ^ box.depth := by
        rw [splitBoxL_depth, pow_succ, mul_comm]
      rw [eval1_splitLFun, eval1_splitLFun, hd] at hrec
      rwa [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
           mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at hrec
    · let tR := Function.update t fax (2 * t fax - 1)
      have htR : ∀ i, tR i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
        by_cases hi : i = fax
        · subst hi; simp only [tR, Function.update_self]; constructor <;> linarith [(ht fax).2]
        · simp only [tR, Function.update_of_ne hi]; exact ht i
      rw [splitR_pack1 (k := fax) hHlt, splitR_pack1 (k := fax) hTlt] at hR
      have hbHR : ∀ v, splitRFun fax fH v ≤ 2 ^ (splitBoxR box fax.val).depth := fun v => by
        rw [splitBoxR_depth, pow_succ]; unfold splitRFun
        split_ifs <;> have := hbH v <;> have := hbH (Function.update v fax true) <;> omega
      have hbTR : ∀ v, splitRFun fax fT v ≤ 2 ^ (splitBoxR box fax.val).depth := fun v => by
        rw [splitBoxR_depth, pow_succ]; unfold splitRFun
        split_ifs <;> have := hbT v <;> have := hbT (Function.update v fax true) <;> omega
      have hrec := checkTree8_sound_aux R (splitBoxR box fax.val) (splitRFun fax fH) (splitRFun fax fT)
        (splitBoxR_inv hinv fax) hbHR hbTR hR tR htR hmk hm (u := u) hw
      have hd : (2 : ℝ) ^ (splitBoxR box fax.val).depth = 2 * (2 : ℝ) ^ box.depth := by
        rw [splitBoxR_depth, pow_succ, mul_comm]
      rw [eval1_splitRFun, eval1_splitRFun, hd] at hrec
      rwa [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
           mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at hrec
  | .deg2, box, fH, fT, _, hbH, hbT, hchk, t, ht, m, k, hmk, _, w, u, hw => by
    simp only [checkTree8Aux, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hd28, hle_raw⟩
    rw [pack1_mul, packVec_mul_left, cweights6561_eq, packVec_mul_left] at hle_raw
    have hL_lt : ∀ i < 6561, 1000000 * conv fH fT i < Tguard := fun i _ => by
      have hp : 2 ^ box.depth ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hd28
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 1000000 (le_trans (conv_le hbH hbT i)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hp)))) (by decide)
    have hR_lt : ∀ i < 6561, (4832 * 4 ^ box.depth) * 2 ^ ones3 i < Tguard := fun i _ => by
      have hp : 4 ^ box.depth ≤ 4 ^ 28 := Nat.pow_le_pow_right (by decide) hd28
      have ho : ones3 i ≤ 8 := by
        unfold ones3
        calc (∑ e : Fin 8, if digit3 i e.val = 1 then 1 else 0)
            ≤ ∑ _e : Fin 8, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          _ = 8 := by simp
      have h2o : 2 ^ ones3 i ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) ho
      exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 4832 hp) h2o) (by decide)
    have hpt := allLe6561_sound hL_lt hR_lt hle_raw
    have hev := eval2_le_of_le ht hpt
    rw [eval2_mul_left, eval2_conv, eval2_mul_left, eval2_cweights] at hev
    push_cast at hev
    have h4 : ((4 : ℝ) ^ box.depth) = ((2 : ℝ) ^ box.depth) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 box.depth, pow_mul]
    have hD : (0 : ℝ) < (2 : ℝ) ^ box.depth := by positivity
    have hD2 : (0 : ℝ) < ((2 : ℝ) ^ box.depth) ^ 2 := sq_pos_of_pos hD
    have hHT : (eval1 fH t / (2 : ℝ) ^ box.depth) * (eval1 fT t / (2 : ℝ) ^ box.depth) ≤ 4832 / 1000000 := by
      rw [div_mul_div_comm, ← sq, div_le_iff₀ hD2]
      rw [h4, mul_one] at hev
      linarith
    exact (mul_le_4832_lt hmk hw
      (div_nonneg (eval1_nonneg fH ht) hD.le)
      (div_nonneg (eval1_nonneg fT ht) hD.le) hHT).le
  | .strictH a b x0 x1 x2, box, fH, fT, hinv, hbH, hbT, hchk, t, ht, m, k, hmk, hm, w, u, hw =>
      checkStrict8_sound hinv hbH hbT hchk t ht hmk hm hw
  | .strictT a b x0 x1 x2, box, fH, fT, hinv, hbH, hbT, hchk, t, ht, m, k, hmk, hm, w, u, hw =>
      checkStrict8_sound hinv hbH hbT hchk t ht hmk hm hw
  | .secH a b x0 x1 x2, box, fH, fT, hinv, hbH, hbT, hchk, t, ht, m, k, hmk, hm, w, u, hw =>
      checkSec8_sound hinv hbH hbT hchk t ht hmk hm hw
  | .secT a b x0 x1 x2, box, fH, fT, hinv, hbH, hbT, hchk, t, ht, m, k, hmk, hm, w, u, hw =>
      checkSec8_sound hinv hbH hbT hchk t ht hmk hm hw

theorem checkTree8_sound (tr : Cert8) (mH mT : ℕ)
    (hchk : checkTree8 mH mT tr = true)
    (p : Fin 8 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {m k : ℕ} (hmk : m = k + 2) (hm : 0 < m) {w : ℝ} {u : I}
    (hw : IsGreatest (groupPairsValues m) w) :
    min ((u : ℝ) ^ k * evalMask8 mH p) ((1 - (u : ℝ)) ^ k * evalMask8 mT p) ≤ w := by
  unfold checkTree8 at hchk
  rw [packMask8_eq_pack1, packMask8_eq_pack1] at hchk
  have hbH : ∀ v, maskFun mH v ≤ 2 ^ rootBox8.depth := fun v => by
    unfold maskFun rootBox8; split_ifs <;> decide
  have hbT : ∀ v, maskFun mT v ≤ 2 ^ rootBox8.depth := fun v => by
    unfold maskFun rootBox8; split_ifs <;> decide
  have h := checkTree8_sound_aux tr rootBox8 (maskFun mH) (maskFun mT)
    rootBox8_inv hbH hbT hchk p hp hmk hm (u := u) hw
  simpa [rootBox8, eval1_maskFun] using h

end Theory

end OMA.S_matching_pennies_pairwise_shared_dice.EightEdgeKron
