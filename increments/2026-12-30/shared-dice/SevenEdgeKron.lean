import SevenEdgeK3

/-!
# Pure-Kernel Kronecker Base-3 SWAR 7D Bernstein Certificate Engine

Encodes any 7-variable degree-1 (multilinear) or degree-2 Bernstein polynomial over `ℕ`
in a **single** GMP natural number using base-3 Kronecker exponents with `W = 88`-bit lanes:
- Degree-1 polynomial `f : (Fin 7 → Bool) → ℕ` is packed as
  `∑ u : Fin 7 → Bool, f u * (2^88)^(idx3Bool u)`.
- Degree-2 polynomial `g : Fin 2187 → ℕ` (indexed by base-3 digits `w ∈ {0, 1, 2}^7`) is packed as
  `∑ w < 2187, g w * (2^88)^w`.

Because `u_e + v_e ∈ {0, 1, 2} < 3` has **zero base-3 carry**, one native Lean kernel `Nat.mul`
computes all 2,187 degree-2 Bernstein coefficients of `H * T` simultaneously, one SWAR subtraction
checks all 2,187 inequalities simultaneously, and three SWAR additions perform `splitL`/`splitR`
in place. Soundness relies purely on `SevenEdgeK3` (`mul_le_19329_lt`, `wgm_dom_floorPay_le`,
`wgm_secant_floorPay_le`, `wgm_secant_floorPay_le_swap`) with zero `native_decide` and zero
custom axioms.
-/

namespace OMA.S_matching_pennies_pairwise_shared_dice.SevenEdgeKron

open Seven BinaryReduction CycleFive K3WGM SixEdge SevenEdgeK3

/-! ## 1. Executable Kronecker Base-3 SWAR Checker -/

def W : ℕ := 88

def pow3 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 9
  | 3 => 27
  | 4 => 81
  | 5 => 243
  | 6 => 729
  | _ => 2187

def kron7 (step : ℕ → ℕ → ℕ) (init : ℕ) : ℕ :=
  let a0 := step 0 init
  let a1 := step 1 a0
  let a2 := step 2 a1
  let a3 := step 3 a2
  let a4 := step 4 a3
  let a5 := step 5 a4
  step 6 a5

def b3_0 : ℕ := 2 ^ W
def b3_1 : ℕ := b3_0 * b3_0 * b3_0
def b3_2 : ℕ := b3_1 * b3_1 * b3_1
def b3_3 : ℕ := b3_2 * b3_2 * b3_2
def b3_4 : ℕ := b3_3 * b3_3 * b3_3
def b3_5 : ℕ := b3_4 * b3_4 * b3_4
def b3_6 : ℕ := b3_5 * b3_5 * b3_5

def powB3 : ℕ → ℕ
  | 0 => b3_0
  | 1 => b3_1
  | 2 => b3_2
  | 3 => b3_3
  | 4 => b3_4
  | 5 => b3_5
  | _ => b3_6

def top2187 : ℕ :=
  kron7 (fun e acc => let p := powB3 e; acc + acc * p + acc * (p * p)) (2 ^ (W - 1))

def cweights2187 : ℕ :=
  kron7 (fun e acc => let p := powB3 e; acc + (acc + acc) * p + acc * (p * p)) 1

def laneMask3 (k : ℕ) : ℕ :=
  kron7 (fun e acc => if e == k then acc else acc + acc * powB3 e) (2 ^ W - 1)

def mask0 : ℕ := laneMask3 0
def mask1 : ℕ := laneMask3 1
def mask2 : ℕ := laneMask3 2
def mask3 : ℕ := laneMask3 3
def mask4 : ℕ := laneMask3 4
def mask5 : ℕ := laneMask3 5
def mask6 : ℕ := laneMask3 6

def getMask : ℕ → ℕ
  | 0 => mask0
  | 1 => mask1
  | 2 => mask2
  | 3 => mask3
  | 4 => mask4
  | 5 => mask5
  | _ => mask6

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

def allLe2187 (A B : ℕ) : Bool :=
  (((B + top2187) - A) &&& top2187) == top2187

def packAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, m, idx, _ => if (m / 2 ^ idx) % 2 == 1 then 1 else 0
  | n + 1, m, idx, stride =>
    let lo := packAux n m idx (stride + stride)
    let hi := packAux n m (idx + stride) (stride + stride)
    lo + hi * powB3 (6 - n)

def packMask (m : ℕ) : ℕ := packAux 7 m 0 1

structure Box7 where
  lo0 : ℕ
  lo1 : ℕ
  lo2 : ℕ
  lo3 : ℕ
  lo4 : ℕ
  lo5 : ℕ
  lo6 : ℕ
  sh0 : ℕ
  sh1 : ℕ
  sh2 : ℕ
  sh3 : ℕ
  sh4 : ℕ
  sh5 : ℕ
  sh6 : ℕ
  depth : ℕ

def rootBox : Box7 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Box7.getLo (b : Box7) : ℕ → ℕ
  | 0 => b.lo0
  | 1 => b.lo1
  | 2 => b.lo2
  | 3 => b.lo3
  | 4 => b.lo4
  | 5 => b.lo5
  | _ => b.lo6

def Box7.getSh (b : Box7) : ℕ → ℕ
  | 0 => b.sh0
  | 1 => b.sh1
  | 2 => b.sh2
  | 3 => b.sh3
  | 4 => b.sh4
  | 5 => b.sh5
  | _ => b.sh6

def splitBoxL (b : Box7) : ℕ → Box7
  | 0 => { b with lo0 := 2 * b.lo0, sh0 := b.sh0 + 1, depth := b.depth + 1 }
  | 1 => { b with lo1 := 2 * b.lo1, sh1 := b.sh1 + 1, depth := b.depth + 1 }
  | 2 => { b with lo2 := 2 * b.lo2, sh2 := b.sh2 + 1, depth := b.depth + 1 }
  | 3 => { b with lo3 := 2 * b.lo3, sh3 := b.sh3 + 1, depth := b.depth + 1 }
  | 4 => { b with lo4 := 2 * b.lo4, sh4 := b.sh4 + 1, depth := b.depth + 1 }
  | 5 => { b with lo5 := 2 * b.lo5, sh5 := b.sh5 + 1, depth := b.depth + 1 }
  | _ => { b with lo6 := 2 * b.lo6, sh6 := b.sh6 + 1, depth := b.depth + 1 }

def splitBoxR (b : Box7) : ℕ → Box7
  | 0 => { b with lo0 := 2 * b.lo0 + 1, sh0 := b.sh0 + 1, depth := b.depth + 1 }
  | 1 => { b with lo1 := 2 * b.lo1 + 1, sh1 := b.sh1 + 1, depth := b.depth + 1 }
  | 2 => { b with lo2 := 2 * b.lo2 + 1, sh2 := b.sh2 + 1, depth := b.depth + 1 }
  | 3 => { b with lo3 := 2 * b.lo3 + 1, sh3 := b.sh3 + 1, depth := b.depth + 1 }
  | 4 => { b with lo4 := 2 * b.lo4 + 1, sh4 := b.sh4 + 1, depth := b.depth + 1 }
  | 5 => { b with lo5 := 2 * b.lo5 + 1, sh5 := b.sh5 + 1, depth := b.depth + 1 }
  | _ => { b with lo6 := 2 * b.lo6 + 1, sh6 := b.sh6 + 1, depth := b.depth + 1 }

structure K3Wit where
  a : ℕ
  ai : Bool
  x0 : ℕ
  x0i : Bool
  x1 : ℕ
  x1i : Bool
  x2 : ℕ
  x2i : Bool
  isT : Bool

def K3Wit.distinct (w : K3Wit) : Bool :=
  w.a < 7 && w.x0 < 7 && w.x1 < 7 && w.x2 < 7 &&
  w.a != w.x0 && w.a != w.x1 && w.a != w.x2 &&
  w.x0 != w.x1 && w.x0 != w.x2 && w.x1 != w.x2

def witEnds (b : Box7) (i : ℕ) (inv : Bool) : ℕ × ℕ :=
  let D := 2 ^ b.getSh i
  let v0 := b.getLo i
  if inv then (D - v0, D - v0 - 1) else (v0, v0 + 1)

def rank1 (sc : ℕ) (f : ℕ → ℕ × ℕ) : ℕ :=
  kron7 (fun e acc => let c := f e; c.1 * acc + (c.2 * acc) * powB3 e) sc

def buildK3And (b : Box7) (w : K3Wit) : ℕ :=
  let rem := b.depth - (b.getSh w.a + b.getSh w.x0 + b.getSh w.x1 + b.getSh w.x2)
  let wa := witEnds b w.a w.ai
  let w0 := witEnds b w.x0 w.x0i
  let w1 := witEnds b w.x1 w.x1i
  let w2 := witEnds b w.x2 w.x2i
  rank1 (2 ^ rem) (fun e =>
    if e == w.a then wa else if e == w.x0 then w0 else if e == w.x1 then w1 else if e == w.x2 then w2 else (1, 1))

def buildK3Tri (b : Box7) (w : K3Wit) : ℕ :=
  let rem := b.depth - (b.getSh w.a + b.getSh w.x0 + b.getSh w.x1 + b.getSh w.x2)
  let Da := 2 ^ b.getSh w.a
  let D0 := 2 ^ b.getSh w.x0
  let D1 := 2 ^ b.getSh w.x1
  let D2 := 2 ^ b.getSh w.x2
  let wa := witEnds b w.a w.ai
  let w0 := witEnds b w.x0 w.x0i
  let w1 := witEnds b w.x1 w.x1i
  let w2 := witEnds b w.x2 w.x2i
  let qa := (Da - wa.1, Da - wa.2)
  let q0 := (D0 - w0.1, D0 - w0.2)
  let q1 := (D1 - w1.1, D1 - w1.2)
  let q2 := (D2 - w2.1, D2 - w2.2)
  let sc := 2 ^ rem
  let t1 := rank1 sc (fun e =>
    if e == w.a then qa else if e == w.x0 then (D0, D0) else if e == w.x1 then q1 else if e == w.x2 then q2 else (1, 1))
  let t2 := rank1 sc (fun e =>
    if e == w.a then qa else if e == w.x0 then q0 else if e == w.x1 then w1 else if e == w.x2 then q2 else (1, 1))
  let t3 := rank1 sc (fun e =>
    if e == w.a then qa else if e == w.x0 then q0 else if e == w.x1 then q1 else if e == w.x2 then w2 else (1, 1))
  t1 + t2 + t3

inductive CertTree
  | split (k : ℕ) (L R : CertTree)
  | fastHT
  | deg2HT
  | strict (w : K3Wit)
  | secant (w : K3Wit)

def checkTree : CertTree → Box7 → ℕ → ℕ → Bool
  | .split k L R, box, H, T =>
    k < 7 && box.depth < 28 &&
    checkTree L (splitBoxL box k) (splitL k H) (splitL k T) &&
    checkTree R (splitBoxR box k) (splitR k H) (splitR k T)
  | .fastHT, _, _, _ => false
  | .deg2HT, box, H, T =>
    box.depth ≤ 28 &&
    allLe2187 (1000000 * (H * T)) ((19329 * (4 ^ box.depth)) * cweights2187)
  | .strict w, box, H, T =>
    box.depth ≤ 28 && w.distinct &&
    let kA := buildK3And box w
    let kT := buildK3Tri box w
    let side := if w.isT then T else H
    allLe2187 side kA && allLe2187 (H * T) (kA * kT)
  | .secant w, box, H, T =>
    box.depth ≤ 28 && w.distinct &&
    let kA := buildK3And box w
    let kT := buildK3Tri box w
    let opp := if w.isT then H else T
    allLe2187 kT (2 * opp) &&
    allLe2187 (H * T) (kA * kT) &&
    allLe2187 (16 * (H * T)) (kA * (15 * kT + opp))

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

/-! ## 3. Base-3 Kronecker Identities for `top2187`, `cweights2187`, `laneMask3` -/

private def digit3 (w e : ℕ) : ℕ := (w / 3 ^ e) % 3

private def ones3 (w : ℕ) : ℕ :=
  ∑ e : Fin 7, if digit3 w e.val = 1 then 1 else 0

private lemma pow3_eq_three_pow (e : Fin 7) : pow3 e.val = 3 ^ e.val := by
  fin_cases e <;> rfl

/-- General 7-step base-3 Kronecker product lemma:
if `g e 0, g e 1, g e 2` are the three digit multipliers at coordinate `e` and the
running product stays `< B`, then `kron7` builds `packVec 2187 (fun w => init * ∏ e, g e (digit3 w e))`. -/
private lemma powB3_eq (e : Fin 7) : powB3 e.val = 2 ^ (pow3 e.val * W) := by
  have hmul3 (k : ℕ) : k * W + k * W + k * W = (3 * k) * W := by ring
  have h0 : b3_0 = 2 ^ (1 * W) := by simp [b3_0, W]
  have h1 : b3_1 = 2 ^ (3 * W) := by rw [b3_1, h0, ← pow_add, ← pow_add, hmul3]
  have h2 : b3_2 = 2 ^ (9 * W) := by rw [b3_2, h1, ← pow_add, ← pow_add, hmul3]
  have h3 : b3_3 = 2 ^ (27 * W) := by rw [b3_3, h2, ← pow_add, ← pow_add, hmul3]
  have h4 : b3_4 = 2 ^ (81 * W) := by rw [b3_4, h3, ← pow_add, ← pow_add, hmul3]
  have h5 : b3_5 = 2 ^ (243 * W) := by rw [b3_5, h4, ← pow_add, ← pow_add, hmul3]
  have h6 : b3_6 = 2 ^ (729 * W) := by rw [b3_6, h5, ← pow_add, ← pow_add, hmul3]
  fin_cases e <;> simp [powB3, pow3, h0, h1, h2, h3, h4, h5, h6]

private lemma powB3_sq (e : Fin 7) : powB3 e.val * powB3 e.val = 2 ^ (2 * pow3 e.val * W) := by
  rw [powB3_eq e, ← pow_add]; congr 1; ring

private lemma kron7_packVec (init : ℕ) (g : ℕ → ℕ → ℕ)
    (hbnd : ∀ w < 2187, init * ∏ e : Fin 7, g e.val (digit3 w e.val) < B)
    (hstep : ∀ e acc, e < 7 →
      (fun e' a => g e' 0 * a + (g e' 1 * a) * powB3 e' + (g e' 2 * a) * (powB3 e' * powB3 e')) e acc =
      (fun e' a => g e' 0 * a + (g e' 1 * a) * powB3 e' + (g e' 2 * a) * (powB3 e' * powB3 e')) e acc) :
    kron7 (fun e acc => g e 0 * acc + (g e 1 * acc) * powB3 e + (g e 2 * acc) * (powB3 e * powB3 e)) init =
    packVec 2187 (fun w => init * ∏ e : Fin 7, g e.val (digit3 w e.val)) := by
  -- Prove by induction on `k = 0..7` that after `k` steps we have `packVec (3^k) (fun w => init * ∏ e < k, g e (digit3 w e))`!
  let F (k w : ℕ) : ℕ := init * ∏ e ∈ Finset.range k, g e (digit3 w e)
  have hF_step (k : ℕ) (hk : k < 7) (acc : ℕ) (hacc : acc = packVec (3 ^ k) (F k)) :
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
  change kron7 _ init = _
  unfold kron7; dsimp only
  rw [s1, s2, s3, s4, s5, s6, s7]
  change packVec 2187 (F 7) = _
  apply packVec_congr; intro w _
  dsimp only [F]
  rw [Fin.prod_univ_eq_prod_range (fun e => g e (digit3 w e))]

private lemma top2187_eq : top2187 = packVec 2187 (fun _ => Tguard) := by
  have h := kron7_packVec Tguard (fun _ _ => 1)
    (fun _ _ => by simp; decide) (fun _ _ _ => rfl)
  have hrew : top2187 = kron7 (fun e acc => 1 * acc + (1 * acc) * powB3 e + (1 * acc) * (powB3 e * powB3 e)) Tguard := by
    have hs : (fun e acc => let p := powB3 e; acc + acc * p + acc * (p * p)) =
        (fun e acc => 1 * acc + (1 * acc) * powB3 e + (1 * acc) * (powB3 e * powB3 e)) := by
      funext e acc; simp only [one_mul]
    unfold top2187; rw [hs]
  rw [hrew, h]
  apply packVec_congr; intro w _; simp

private lemma cweights2187_eq : cweights2187 = packVec 2187 (fun w => 2 ^ ones3 w) := by
  let g : ℕ → ℕ → ℕ := fun _ d => if d = 1 then 2 else 1
  have h := kron7_packVec 1 g
    (fun w _ => by
      have hle : ∏ e : Fin 7, g e.val (digit3 w e.val) ≤ ∏ _e : Fin 7, 2 :=
        Finset.prod_le_prod' fun e _ => by simp only [g]; split_ifs <;> omega
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
      exact lt_of_le_of_lt (by simpa using hle) (by decide))
    (fun _ _ _ => rfl)
  have hrew : cweights2187 =
      kron7 (fun e acc => g e 0 * acc + (g e 1 * acc) * powB3 e + (g e 2 * acc) * (powB3 e * powB3 e)) 1 := by
    have hs : (fun e acc => let p := powB3 e; acc + (acc + acc) * p + acc * (p * p)) =
        (fun e acc => g e 0 * acc + (g e 1 * acc) * powB3 e + (g e 2 * acc) * (powB3 e * powB3 e)) := by
      funext e acc; simp only [g, zero_ne_one, ↓reduceIte, one_mul, two_mul, OfNat.ofNat_ne_one]
    unfold cweights2187; rw [hs]
  rw [hrew, h]
  apply packVec_congr; intro w _
  simp only [one_mul, ones3, Finset.prod_pow_eq_pow_sum]
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl; intro e _
  simp only [g]; split_ifs <;> simp

/-! ## 4. Soundness of `allLe2187` (SWAR Borrow-Free Lane Comparison) -/

private lemma allLe2187_sound {f g : ℕ → ℕ}
    (hf : ∀ i < 2187, f i < Tguard) (hg : ∀ i < 2187, g i < Tguard)
    (hchk : allLe2187 (packVec 2187 f) (packVec 2187 g) = true) :
    ∀ i < 2187, f i ≤ g i := by
  classical
  have hTltB : Tguard < B := by decide
  have hsum : packVec 2187 g + top2187 = packVec 2187 (fun i => g i + Tguard) := by
    rw [top2187_eq, packVec_add]
  have hgtB : ∀ i < 2187, g i + Tguard < B := fun i hi => by
    have := hg i hi; rw [pow_W_eq]; omega
  have hftB : ∀ i < 2187, f i < B := fun i hi => lt_trans (hf i hi) hTltB
  simp only [allLe2187, beq_iff_eq, hsum] at hchk
  by_contra hnot
  push Not at hnot
  -- Pick minimal violating index `i0 < 2187` with `g i0 < f i0`!
  let i0 := Nat.find hnot
  have hi0_spec : i0 < 2187 ∧ g i0 < f i0 := Nat.find_spec hnot
  have hi0_lt : i0 < 2187 := hi0_spec.1
  have hviol : g i0 < f i0 := hi0_spec.2
  have hmin : ∀ j < i0, f j ≤ g j := fun j hj => by
    by_contra hc; push Not at hc
    exact Nat.find_min hnot hj ⟨lt_trans hj hi0_lt, hc⟩
  set P := packVec 2187 (fun i => g i + Tguard)
  set Q := packVec 2187 f
  -- First, `P ≥ Q` (otherwise `P - Q = 0`, contradicting `0 &&& top2187 = top2187`!).
  have hPQ : Q ≤ P := by
    by_contra hlt; push Not at hlt
    have h0 : P - Q = 0 := Nat.sub_eq_zero_of_le hlt.le
    rw [h0, Nat.zero_and] at hchk
    have hpos : 0 < top2187 := by
      rw [top2187_eq]; unfold packVec
      have hmem : (0 : ℕ) ∈ Finset.range 2187 := Finset.mem_range.mpr (by decide)
      exact lt_of_lt_of_le (by decide : 0 < Tguard * B ^ 0)
        (Finset.single_le_sum (f := fun i => Tguard * B ^ i) (fun _ _ => Nat.zero_le _) hmem)
    omega
  -- Split `P` and `Q` at `i0` and `i0 + 1`!
  set D := P - Q
  have hPsp := packVec_split 2187 i0 hi0_lt.le (fun i => g i + Tguard)
  have hQsp := packVec_split 2187 i0 hi0_lt.le f
  have hP1 := packVec_split 2187 (i0 + 1) hi0_lt (fun i => g i + Tguard)
  have hQ1 := packVec_split 2187 (i0 + 1) hi0_lt f
  have hL_le : packVec i0 f ≤ packVec i0 (fun i => g i + Tguard) := by
    unfold packVec; apply Finset.sum_le_sum; intro j hj
    have hj' : j < i0 := Finset.mem_range.mp hj
    exact Nat.mul_le_mul_right _ (Nat.le_trans (hmin j hj') (Nat.le_add_right _ _))
  have hL_lt : packVec i0 (fun i => g i + Tguard) < B ^ i0 :=
    packVec_lt fun j hj => hgtB j (lt_trans hj hi0_lt)
  set L1 := packVec i0 (fun i => g i + Tguard)
  set L2 := packVec i0 f
  set H1 := ∑ j ∈ Finset.range (2187 - (i0 + 1)), (g (i0 + 1 + j) + Tguard) * B ^ j
  set H2 := ∑ j ∈ Finset.range (2187 - (i0 + 1)), f (i0 + 1 + j) * B ^ j
  have hP_eq : P = L1 + (g i0 + Tguard) * B ^ i0 + H1 * B ^ (i0 + 1) := by
    change packVec 2187 (fun i => g i + Tguard) = _
    rw [hP1]; unfold packVec; rw [Finset.sum_range_succ]; rfl
  have hQ_eq : Q = L2 + f i0 * B ^ i0 + H2 * B ^ (i0 + 1) := by
    change packVec 2187 f = _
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
  -- Now inspect bit `i0 * W + (W - 1)` of `D &&& top2187 = top2187`!
  have hbit_eq := congrArg (fun x => x.testBit (i0 * W + (W - 1))) hchk
  rw [Nat.testBit_and, top2187_eq, testBit_packVec (fun _ _ => hTltB)] at hbit_eq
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

private def idx3Bool (u : Fin 7 → Bool) : ℕ :=
  ∑ e : Fin 7, (if u e then 1 else 0) * 3 ^ e.val

private lemma idx3Bool_lt (u : Fin 7 → Bool) : idx3Bool u < 1094 := by
  have hle : idx3Bool u ≤ ∑ e : Fin 7, 3 ^ e.val :=
    Finset.sum_le_sum fun e _ => by cases u e <;> simp
  have hsum : ∑ e : Fin 7, 3 ^ e.val = 1093 := by decide
  omega

private lemma digit3_idx3Bool (u : Fin 7 → Bool) (e : Fin 7) :
    digit3 (idx3Bool u) e.val = if u e then 1 else 0 := by
  unfold idx3Bool digit3
  have h1 : ∀ k : Fin 7, ((if u k then 1 else 0) * 3 ^ k.val) = (if u k then 3 ^ k.val else 0) :=
    fun k => by cases u k <;> simp
  -- Split `Fin 7` into `k < e`, `k = e`, `k > e` via `Fin.sum_univ_eq_sum_range`!
  let d : ℕ → ℕ := fun k => if h : k < 7 then (if u ⟨k, h⟩ then 1 else 0) else 0
  have hsum_range : ∑ k : Fin 7, (if u k then 1 else 0) * 3 ^ k.val =
      ∑ k ∈ Finset.range 7, d k * 3 ^ k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => d k * 3 ^ k)]
    apply Finset.sum_congr rfl; intro k _
    simp [d, k.isLt]
  rw [hsum_range]
  have hd_lt : ∀ k < 7, d k < 3 := fun k hk => by simp only [d, dif_pos hk]; cases u ⟨k, hk⟩ <;> decide
  have hrange7 : Finset.range 7 = Finset.range (e.val + (1 + (7 - (e.val + 1)))) := by congr 1; omega
  rw [hrange7, Finset.sum_range_add, Finset.sum_range_add]
  have hlo_all : ∀ m ≤ 7, ∑ x ∈ Finset.range m, d x * 3 ^ x < 3 ^ m := by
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
  have hhi_eq : ∑ x ∈ Finset.range (7 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ (e.val + 1 + x) =
      (∑ x ∈ Finset.range (7 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ x * 3) * 3 ^ e.val := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _
    rw [pow_add, pow_add, pow_one]; ring
  rw [show ∑ x ∈ Finset.range (7 - (e.val + 1)), d (e.val + (1 + x)) * 3 ^ (e.val + (1 + x)) =
      ∑ x ∈ Finset.range (7 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ (e.val + 1 + x) from
      Finset.sum_congr rfl fun x _ => by rw [add_assoc], hhi_eq, ← add_mul,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo_lt, zero_add]
  have h3mul : ∑ x ∈ Finset.range (7 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ x * 3 =
      (∑ x ∈ Finset.range (7 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ x) * 3 := by
    rw [Finset.sum_mul]
  rw [h3mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hd_lt e.val e.isLt)]
  simp [d, e.isLt]

private lemma idx3Bool_inj : Function.Injective idx3Bool := by
  intro u v h
  funext e
  have hd := congrArg (fun x => digit3 x e.val) h
  rw [digit3_idx3Bool, digit3_idx3Bool] at hd
  cases hu : u e <;> cases hv : v e <;> simp [hu, hv] at hd ⊢

private def embed1 (f : (Fin 7 → Bool) → ℕ) (w : ℕ) : ℕ :=
  if h : ∀ e : Fin 7, digit3 w e.val < 2 then
    f (fun e => digit3 w e.val == 1)
  else 0

private lemma digit3_lt_three (w e : ℕ) : digit3 w e < 3 := Nat.mod_lt _ (by decide)

private lemma eq_idx3Bool_of_digits_lt_two {w : ℕ} (hw : w < 2187) (h : ∀ e : Fin 7, digit3 w e.val < 2) :
    w = idx3Bool (fun e => digit3 w e.val == 1) := by
  -- Every `w < 3^7` equals `∑ e : Fin 7, digit3 w e * 3^e`!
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
  conv_lhs => rw [hbase3 7 w hw, ← Fin.sum_univ_eq_sum_range (fun e => digit3 w e * 3 ^ e)]
  unfold idx3Bool
  apply Finset.sum_congr rfl; intro e _
  have he := h e
  rcases (by omega : digit3 w e.val = 0 ∨ digit3 w e.val = 1) with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma embed1_idx3Bool (f : (Fin 7 → Bool) → ℕ) (u : Fin 7 → Bool) :
    embed1 f (idx3Bool u) = f u := by
  unfold embed1
  have h : ∀ e : Fin 7, digit3 (idx3Bool u) e.val < 2 := fun e => by
    rw [digit3_idx3Bool]; cases u e <;> decide
  rw [dif_pos h]
  congr 1; funext e; rw [digit3_idx3Bool]; cases u e <;> rfl

private lemma embed1_le {f : (Fin 7 → Bool) → ℕ} {M : ℕ} (hf : ∀ u, f u ≤ M) (w : ℕ) :
    embed1 f w ≤ M := by
  unfold embed1; split_ifs; exact hf _; exact Nat.zero_le _

private def pack1 (f : (Fin 7 → Bool) → ℕ) : ℕ :=
  packVec 2187 (embed1 f)

private lemma pack1_eq_sum (f : (Fin 7 → Bool) → ℕ) :
    pack1 f = ∑ u : Fin 7 → Bool, f u * B ^ idx3Bool u := by
  unfold pack1 packVec
  have hsub : Finset.image idx3Bool Finset.univ ⊆ Finset.range 2187 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩
    exact Finset.mem_range.mpr (lt_trans (idx3Bool_lt u) (by decide))
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun u _ v _ h => idx3Bool_inj h)]
    apply Finset.sum_congr rfl; intro u _; rw [embed1_idx3Bool]
  · intro w hw hnot
    have hfail : ¬ (∀ e : Fin 7, digit3 w e.val < 2) := by
      intro hall
      apply hnot
      refine Finset.mem_image.mpr ⟨fun e => digit3 w e.val == 1, Finset.mem_univ _, ?_⟩
      exact (eq_idx3Bool_of_digits_lt_two (Finset.mem_range.mp hw) hall).symm
    rw [embed1, dif_neg hfail]; simp

private lemma pack1_add (f g : (Fin 7 → Bool) → ℕ) :
    pack1 f + pack1 g = pack1 (fun u => f u + g u) := by
  rw [pack1_eq_sum, pack1_eq_sum, pack1_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro u _; ring

private lemma pack1_mul_left (c : ℕ) (f : (Fin 7 → Bool) → ℕ) :
    c * pack1 f = pack1 (fun u => c * f u) := by
  rw [pack1_eq_sum, pack1_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _; ring

private lemma laneMask3_eq (k : Fin 7) :
    laneMask3 k.val = packVec 2187 (fun w =>
      if (∀ e : Fin 7, digit3 w e.val < 2) ∧ digit3 w k.val = 0 then B - 1 else 0) := by
  let g : ℕ → ℕ → ℕ := fun e d => if d = 0 then 1 else if d = 1 ∧ e ≠ k.val then 1 else 0
  have h := kron7_packVec (B - 1) g
    (fun w _ => by
      have hle : ∏ e : Fin 7, g e.val (digit3 w e.val) ≤ 1 := by
        calc ∏ e : Fin 7, g e.val (digit3 w e.val) ≤ ∏ _e : Fin 7, 1 :=
              Finset.prod_le_prod' fun e _ => by simp only [g]; split_ifs <;> omega
          _ = 1 := by simp
      have hB0 : 0 < B := by decide
      have := Nat.mul_le_mul_left (B - 1) hle
      omega)
    (fun _ _ _ => rfl)
  have hrew : laneMask3 k.val =
      kron7 (fun e acc => g e 0 * acc + (g e 1 * acc) * powB3 e + (g e 2 * acc) * (powB3 e * powB3 e)) (B - 1) := by
    have hstep_eq : (fun e acc => if e == k.val then acc else acc + acc * powB3 e) =
        (fun e acc => g e 0 * acc + (g e 1 * acc) * powB3 e + (g e 2 * acc) * (powB3 e * powB3 e)) := by
      funext e acc
      by_cases he : e = k.val <;> simp [g, he]
    unfold laneMask3; rw [hstep_eq]
  rw [hrew, h]
  apply packVec_congr; intro w _
  by_cases hcond : (∀ e : Fin 7, digit3 w e.val < 2) ∧ digit3 w k.val = 0
  · rw [if_pos hcond]
    have hp1 : ∏ e : Fin 7, g e.val (digit3 w e.val) = 1 := by
      apply Finset.prod_eq_one; intro e _
      have := hcond.1 e
      by_cases he0 : digit3 w e.val = 0
      · simp [g, he0]
      · have he1 : digit3 w e.val = 1 := by omega
        have hne : e.val ≠ k.val := fun h => he0 (h ▸ hcond.2)
        simp [g, he1, hne]
    rw [hp1, mul_one]
  · rw [if_neg hcond]
    have hex : ∃ e : Fin 7, g e.val (digit3 w e.val) = 0 := by
      by_cases hall : ∀ e : Fin 7, digit3 w e.val < 2
      · have hne : digit3 w k.val ≠ 0 := fun h => hcond ⟨hall, h⟩
        refine ⟨k, ?_⟩; simp [g, hne]
      · push Not at hall; obtain ⟨e, he⟩ := hall
        have he2 : digit3 w e.val = 2 := by have := digit3_lt_three w e.val; omega
        refine ⟨e, ?_⟩; simp [g, he2]
    obtain ⟨e, he⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ e) he, mul_zero]

private lemma getMask_eq (k : Fin 7) : getMask k.val = laneMask3 k.val := by
  fin_cases k <;> rfl

private def splitLFun (k : Fin 7) (f : (Fin 7 → Bool) → ℕ) (u : Fin 7 → Bool) : ℕ :=
  if u k then f (Function.update u k false) + f u else 2 * f u

private def splitRFun (k : Fin 7) (f : (Fin 7 → Bool) → ℕ) (u : Fin 7 → Bool) : ℕ :=
  if u k then 2 * f u else f u + f (Function.update u k true)

private lemma splitL_pack1 {k : Fin 7} {f : (Fin 7 → Bool) → ℕ}
    (hf : ∀ u, f u < Tguard) :
    splitL k.val (pack1 f) = pack1 (splitLFun k f) := by
  have hltB : ∀ w < 2187, embed1 f w < B := fun w _ =>
    lt_of_le_of_lt (embed1_le (fun u => (hf u).le) w) (by decide)
  have hmk : getMask k.val = packVec 2187 (fun w =>
      if ((∀ e : Fin 7, digit3 w e.val < 2) && (digit3 w k.val == 0)) then B - 1 else 0) := by
    rw [getMask_eq, laneMask3_eq]
    apply packVec_congr; intro w _; simp
  unfold splitL
  rw [hmk, powB3_eq k, pow3_eq_three_pow k]
  -- Evaluate `a = pack1 f &&& mask`!
  have ha : pack1 f &&& packVec 2187 (fun w =>
      if ((∀ e : Fin 7, digit3 w e.val < 2) && (digit3 w k.val == 0)) then B - 1 else 0) =
      pack1 (fun u => if u k then 0 else f u) := by
    unfold pack1
    rw [packVec_land_mask hltB]
    apply packVec_congr; intro w _
    unfold embed1
    by_cases hall : ∀ e : Fin 7, digit3 w e.val < 2
    · by_cases hk0 : digit3 w k.val = 0
      · have hcond : (decide (∀ e : Fin 7, digit3 w e.val < 2) && (digit3 w k.val == 0)) = true := by
          simp [hall, hk0]
        rw [if_pos hcond, dif_pos hall, dif_pos hall]
        have hk0' : (digit3 w k.val == 1) = false := by rw [hk0]; rfl
        simp [hk0']
      · have hcond : (decide (∀ e : Fin 7, digit3 w e.val < 2) && (digit3 w k.val == 0)) = false := by
          simp [hall, hk0]
        rw [if_neg (by rw [hcond]; decide), dif_pos hall]
        have hk1 : digit3 w k.val = 1 := by have := hall k; omega
        simp [hk1]
    · have hcond : (decide (∀ e : Fin 7, digit3 w e.val < 2) && (digit3 w k.val == 0)) = false := by
        rw [decide_eq_false hall]; rfl
      rw [if_neg (by rw [hcond]; decide), dif_neg hall]
  -- Evaluate `b = (pack1 f >>> (3^k * W)) &&& mask`!
  have hb : (pack1 f / 2 ^ (3 ^ k.val * W)) &&& packVec 2187 (fun w =>
      if ((∀ e : Fin 7, digit3 w e.val < 2) && (digit3 w k.val == 0)) then B - 1 else 0) =
      pack1 (fun u => if u k then 0 else f (Function.update u k true)) := by
    unfold pack1
    rw [packVec_div_pow_shift hltB, packVec_land_mask]
    · apply packVec_congr; intro w hw
      by_cases hcond : (∀ e : Fin 7, digit3 w e.val < 2) ∧ digit3 w k.val = 0
      · have hcondB : ((∀ e : Fin 7, digit3 w e.val < 2) && (digit3 w k.val == 0)) = true := by
          simp [hcond]
        rw [if_pos hcondB]
        have hw_eq := eq_idx3Bool_of_digits_lt_two hw hcond.1
        set u : Fin 7 → Bool := fun e => digit3 w e.val == 1
        have huk : u k = false := by simp [u, hcond.2]
        have hidx_add : w + 3 ^ k.val = idx3Bool (Function.update u k true) := by
          rw [hw_eq]; unfold idx3Bool
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hrest : ∑ x ∈ Finset.univ.erase k, (if Function.update u k true x then 1 else 0) * 3 ^ x.val =
              ∑ x ∈ Finset.univ.erase k, (if u x then 1 else 0) * 3 ^ x.val :=
            Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
          rw [hrest, Function.update_self, huk]; simp; ring
        have hlt_add : w + 3 ^ k.val < 2187 := by
          rw [hidx_add]; exact lt_trans (idx3Bool_lt _) (by decide)
        rw [if_pos hlt_add, hidx_add, embed1_idx3Bool, hw_eq, embed1_idx3Bool]
        simp [huk]
      · have hcondB : ((∀ e : Fin 7, digit3 w e.val < 2) && (digit3 w k.val == 0)) = false := by
          cases hbv : (decide (∀ e : Fin 7, digit3 w e.val < 2) && (digit3 w k.val == 0))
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
  -- Split `Fin 7 → Bool` by `u k = false` vs `u k = true`!
  have hS1 : ∑ u : Fin 7 → Bool, ((if u k then 0 else f u) + (if u k then 0 else f u)) * B ^ idx3Bool u =
      ∑ u : Fin 7 → Bool, if u k then 0 else (2 * f u) * B ^ idx3Bool u := by
    apply Finset.sum_congr rfl; intro u _; cases u k <;> simp [two_mul]
  have hS2 : ∑ u : Fin 7 → Bool, ((if u k then 0 else f u) + (if u k then 0 else f (Function.update u k true))) *
        B ^ idx3Bool u * B ^ 3 ^ k.val =
      ∑ u : Fin 7 → Bool, if u k then (f (Function.update u k false) + f u) * B ^ idx3Bool u else 0 := by
    let fl : (Fin 7 → Bool) ≃ (Fin 7 → Bool) :=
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

private lemma splitR_pack1 {k : Fin 7} {f : (Fin 7 → Bool) → ℕ}
    (hf : ∀ u, f u < Tguard) :
    splitR k.val (pack1 f) = pack1 (splitRFun k f) := by
  have hltB : ∀ w < 2187, embed1 f w < B := fun w _ =>
    lt_of_le_of_lt (embed1_le (fun u => (hf u).le) w) (by decide)
  have hmk : getMask k.val = packVec 2187 (fun w =>
      if ((∀ e : Fin 7, digit3 w e.val < 2) && (digit3 w k.val == 0)) then B - 1 else 0) := by
    rw [getMask_eq, laneMask3_eq]
    apply packVec_congr; intro w _; simp
  unfold splitR
  rw [hmk, powB3_eq k, pow3_eq_three_pow k]
  have ha : pack1 f &&& packVec 2187 (fun w =>
      if ((∀ e : Fin 7, digit3 w e.val < 2) && (digit3 w k.val == 0)) then B - 1 else 0) =
      pack1 (fun u => if u k then 0 else f u) := by
    unfold pack1
    rw [packVec_land_mask hltB]
    apply packVec_congr; intro w _
    unfold embed1
    by_cases hall : ∀ e : Fin 7, digit3 w e.val < 2
    · by_cases hk0 : digit3 w k.val = 0
      · have hcond : (decide (∀ e : Fin 7, digit3 w e.val < 2) && (digit3 w k.val == 0)) = true := by
          simp [hall, hk0]
        rw [if_pos hcond, dif_pos hall, dif_pos hall]
        have hk0' : (digit3 w k.val == 1) = false := by rw [hk0]; rfl
        simp [hk0']
      · have hcond : (decide (∀ e : Fin 7, digit3 w e.val < 2) && (digit3 w k.val == 0)) = false := by
          simp [hall, hk0]
        rw [if_neg (by rw [hcond]; decide), dif_pos hall]
        have hk1 : digit3 w k.val = 1 := by have := hall k; omega
        simp [hk1]
    · have hcond : (decide (∀ e : Fin 7, digit3 w e.val < 2) && (digit3 w k.val == 0)) = false := by
        rw [decide_eq_false hall]; rfl
      rw [if_neg (by rw [hcond]; decide), dif_neg hall]
  have hb : (pack1 f / 2 ^ (3 ^ k.val * W)) &&& packVec 2187 (fun w =>
      if ((∀ e : Fin 7, digit3 w e.val < 2) && (digit3 w k.val == 0)) then B - 1 else 0) =
      pack1 (fun u => if u k then 0 else f (Function.update u k true)) := by
    unfold pack1
    rw [packVec_div_pow_shift hltB, packVec_land_mask]
    · apply packVec_congr; intro w hw
      by_cases hcond : (∀ e : Fin 7, digit3 w e.val < 2) ∧ digit3 w k.val = 0
      · have hcondB : ((∀ e : Fin 7, digit3 w e.val < 2) && (digit3 w k.val == 0)) = true := by
          simp [hcond]
        rw [if_pos hcondB]
        have hw_eq := eq_idx3Bool_of_digits_lt_two hw hcond.1
        set u : Fin 7 → Bool := fun e => digit3 w e.val == 1
        have huk : u k = false := by simp [u, hcond.2]
        have hidx_add : w + 3 ^ k.val = idx3Bool (Function.update u k true) := by
          rw [hw_eq]; unfold idx3Bool
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hrest : ∑ x ∈ Finset.univ.erase k, (if Function.update u k true x then 1 else 0) * 3 ^ x.val =
              ∑ x ∈ Finset.univ.erase k, (if u x then 1 else 0) * 3 ^ x.val :=
            Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
          rw [hrest, Function.update_self, huk]; simp; ring
        have hlt_add : w + 3 ^ k.val < 2187 := by
          rw [hidx_add]; exact lt_trans (idx3Bool_lt _) (by decide)
        rw [if_pos hlt_add, hidx_add, embed1_idx3Bool, hw_eq, embed1_idx3Bool]
        simp [huk]
      · have hcondB : ((∀ e : Fin 7, digit3 w e.val < 2) && (digit3 w k.val == 0)) = false := by
          cases hbv : (decide (∀ e : Fin 7, digit3 w e.val < 2) && (digit3 w k.val == 0))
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
  have hS1 : ∑ u : Fin 7 → Bool, ((if u k then 0 else f u) + (if u k then 0 else f (Function.update u k true))) * B ^ idx3Bool u =
      ∑ u : Fin 7 → Bool, if u k then 0 else (f u + f (Function.update u k true)) * B ^ idx3Bool u := by
    apply Finset.sum_congr rfl; intro u _; cases u k <;> simp
  have hS2 : ∑ u : Fin 7 → Bool, ((if u k then 0 else f (Function.update u k true)) + (if u k then 0 else f (Function.update u k true))) *
        B ^ idx3Bool u * B ^ 3 ^ k.val =
      ∑ u : Fin 7 → Bool, if u k then (2 * f u) * B ^ idx3Bool u else 0 := by
    let fl : (Fin 7 → Bool) ≃ (Fin 7 → Bool) :=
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

private def conv (f g : (Fin 7 → Bool) → ℕ) (w : ℕ) : ℕ :=
  ∑ u : Fin 7 → Bool, ∑ v : Fin 7 → Bool, if idx3Bool u + idx3Bool v = w then f u * g v else 0

private lemma pack1_mul (f g : (Fin 7 → Bool) → ℕ) :
    pack1 f * pack1 g = packVec 2187 (conv f g) := by
  rw [pack1_eq_sum, pack1_eq_sum, Finset.sum_mul_sum]
  unfold packVec conv
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  have h1 : ∀ u : Fin 7 → Bool,
      ∑ w ∈ Finset.range 2187, ∑ v : Fin 7 → Bool, (if idx3Bool u + idx3Bool v = w then f u * g v else 0) * B ^ w =
      ∑ v : Fin 7 → Bool, f u * B ^ idx3Bool u * (g v * B ^ idx3Bool v) := by
    intro u
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    have hlt : idx3Bool u + idx3Bool v ∈ Finset.range 2187 :=
      Finset.mem_range.mpr (by have := idx3Bool_lt u; have := idx3Bool_lt v; omega)
    rw [Finset.sum_eq_single (idx3Bool u + idx3Bool v)]
    · simp only [↓reduceIte, pow_add]; ring
    · intro w _ hne; simp [hne.symm]
    · intro h; exact (h hlt).elim
  exact Finset.sum_congr rfl fun u _ => (h1 u).symm

private lemma conv_le {f g : (Fin 7 → Bool) → ℕ} {Mf Mg : ℕ}
    (hf : ∀ u, f u ≤ Mf) (hg : ∀ v, g v ≤ Mg) (w : ℕ) :
    conv f g w ≤ 128 * (Mf * Mg) := by
  unfold conv
  have hinner (u : Fin 7 → Bool) :
      (∑ v : Fin 7 → Bool, if idx3Bool u + idx3Bool v = w then f u * g v else 0) ≤ Mf * Mg := by
    by_cases hex : ∃ v : Fin 7 → Bool, idx3Bool u + idx3Bool v = w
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
  calc ∑ u : Fin 7 → Bool, ∑ v : Fin 7 → Bool, (if idx3Bool u + idx3Bool v = w then f u * g v else 0)
      ≤ ∑ _u : Fin 7 → Bool, (Mf * Mg) := Finset.sum_le_sum fun u _ => hinner u
    _ = 128 * (Mf * Mg) := by simp

private noncomputable def eval1 (f : (Fin 7 → Bool) → ℕ) (t : Fin 7 → ℝ) : ℝ :=
  ∑ u : Fin 7 → Bool, (∏ e : Fin 7, if u e then t e else 1 - t e) * (f u : ℝ)

private noncomputable def basis2 (w : ℕ) (t : Fin 7 → ℝ) : ℝ :=
  ∏ e : Fin 7,
    if digit3 w e.val = 0 then (1 - t e) ^ 2
    else if digit3 w e.val = 1 then t e * (1 - t e)
    else t e ^ 2

private noncomputable def eval2 (g : ℕ → ℕ) (t : Fin 7 → ℝ) : ℝ :=
  ∑ w ∈ Finset.range 2187, (g w : ℝ) * basis2 w t

private lemma basis2_nonneg {t : Fin 7 → ℝ} (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) (w : ℕ) :
    0 ≤ basis2 w t := by
  unfold basis2
  apply Finset.prod_nonneg; intro e _
  have h0 := (ht e).1; have h1 := sub_nonneg.mpr (ht e).2
  split_ifs <;> positivity

private lemma eval1_le_of_le {f g : (Fin 7 → Bool) → ℕ} {t : Fin 7 → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) (h : ∀ u, f u ≤ g u) :
    eval1 f t ≤ eval1 g t := by
  unfold eval1
  apply Finset.sum_le_sum; intro u _
  apply mul_le_mul_of_nonneg_left (by exact_mod_cast h u)
  exact Finset.prod_nonneg fun e _ => by cases u e; exact sub_nonneg.mpr (ht e).2; exact (ht e).1

private lemma eval1_nonneg (f : (Fin 7 → Bool) → ℕ) {t : Fin 7 → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ eval1 f t := by
  unfold eval1
  apply Finset.sum_nonneg; intro u _
  apply mul_nonneg _ (Nat.cast_nonneg _)
  exact Finset.prod_nonneg fun e _ => by cases u e; exact sub_nonneg.mpr (ht e).2; exact (ht e).1

private lemma eval1_add (f g : (Fin 7 → Bool) → ℕ) (t : Fin 7 → ℝ) :
    eval1 (fun u => f u + g u) t = eval1 f t + eval1 g t := by
  unfold eval1; rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro u _; push_cast; ring

private lemma eval1_mul_left (c : ℕ) (f : (Fin 7 → Bool) → ℕ) (t : Fin 7 → ℝ) :
    eval1 (fun u => c * f u) t = (c : ℝ) * eval1 f t := by
  unfold eval1; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _; push_cast; ring

private lemma eval2_le_of_le {f g : ℕ → ℕ} {t : Fin 7 → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) (h : ∀ w < 2187, f w ≤ g w) :
    eval2 f t ≤ eval2 g t := by
  unfold eval2
  apply Finset.sum_le_sum; intro w hw
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h w (Finset.mem_range.mp hw)) (basis2_nonneg ht w)

private lemma eval2_mul_left (c : ℕ) (g : ℕ → ℕ) (t : Fin 7 → ℝ) :
    eval2 (fun w => c * g w) t = (c : ℝ) * eval2 g t := by
  unfold eval2; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro w _; push_cast; ring

private lemma digit3_idx3Bool_add (u v : Fin 7 → Bool) (e : Fin 7) :
    digit3 (idx3Bool u + idx3Bool v) e.val = (if u e then 1 else 0) + (if v e then 1 else 0) := by
  -- Identical base-3 digit extraction using `d k = u_k + v_k ∈ {0, 1, 2} < 3` (NO CARRY!)!
  let d : ℕ → ℕ := fun k => if h : k < 7 then (if u ⟨k, h⟩ then 1 else 0) + (if v ⟨k, h⟩ then 1 else 0) else 0
  have hsum : idx3Bool u + idx3Bool v = ∑ k ∈ Finset.range 7, d k * 3 ^ k := by
    unfold idx3Bool
    rw [← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range (fun k => d k * 3 ^ k)]
    apply Finset.sum_congr rfl; intro k _
    simp only [d, k.isLt, ↓reduceDIte]; ring
  unfold digit3
  rw [hsum]
  have hd_lt : ∀ k < 7, d k < 3 := fun k hk => by
    simp only [d, dif_pos hk]; cases u ⟨k, hk⟩ <;> cases v ⟨k, hk⟩ <;> decide
  have hrange7 : Finset.range 7 = Finset.range (e.val + (1 + (7 - (e.val + 1)))) := by congr 1; omega
  rw [hrange7, Finset.sum_range_add, Finset.sum_range_add]
  have hlo_all : ∀ m ≤ 7, ∑ x ∈ Finset.range m, d x * 3 ^ x < 3 ^ m := by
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
  have hhi_eq : ∑ x ∈ Finset.range (7 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ (e.val + 1 + x) =
      (∑ x ∈ Finset.range (7 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ x * 3) * 3 ^ e.val := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _
    rw [pow_add, pow_add, pow_one]; ring
  rw [show ∑ x ∈ Finset.range (7 - (e.val + 1)), d (e.val + (1 + x)) * 3 ^ (e.val + (1 + x)) =
      ∑ x ∈ Finset.range (7 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ (e.val + 1 + x) from
      Finset.sum_congr rfl fun x _ => by rw [add_assoc], hhi_eq, ← add_mul,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo_lt, zero_add]
  have h3mul : ∑ x ∈ Finset.range (7 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ x * 3 =
      (∑ x ∈ Finset.range (7 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ x) * 3 := by
    rw [Finset.sum_mul]
  rw [h3mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hd_lt e.val e.isLt)]
  simp [d, e.isLt]

private lemma basis2_idx3Bool_add (u v : Fin 7 → Bool) (t : Fin 7 → ℝ) :
    basis2 (idx3Bool u + idx3Bool v) t =
    (∏ e : Fin 7, if u e then t e else 1 - t e) * (∏ e : Fin 7, if v e then t e else 1 - t e) := by
  unfold basis2
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro e _
  rw [digit3_idx3Bool_add]
  cases u e <;> cases v e <;> simp <;> ring

private lemma eval2_conv (f g : (Fin 7 → Bool) → ℕ) (t : Fin 7 → ℝ) :
    eval2 (conv f g) t = eval1 f t * eval1 g t := by
  unfold eval2 conv eval1
  rw [Finset.sum_mul_sum]
  simp_rw [Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  have hlt : idx3Bool u + idx3Bool v ∈ Finset.range 2187 :=
    Finset.mem_range.mpr (by have := idx3Bool_lt u; have := idx3Bool_lt v; omega)
  rw [Finset.sum_eq_single (idx3Bool u + idx3Bool v)]
  · simp only [↓reduceIte, Nat.cast_mul, basis2_idx3Bool_add]; ring
  · intro w _ hne; simp [hne.symm]
  · intro h; exact (h hlt).elim

private lemma eval2_cweights (t : Fin 7 → ℝ) :
    eval2 (fun w => 2 ^ ones3 w) t = 1 := by
  unfold eval2
  -- Biject `Finset.range 2187` with `Fin 7 → Fin 3`!
  let toW : (Fin 7 → Fin 3) → ℕ := fun d => ∑ e : Fin 7, (d e).val * 3 ^ e.val
  let ofW : ℕ → (Fin 7 → Fin 3) := fun w e => ⟨digit3 w e.val, digit3_lt_three w e.val⟩
  have htoW_lt : ∀ d : Fin 7 → Fin 3, toW d < 2187 := fun d => by
    have hle : toW d ≤ ∑ e : Fin 7, 2 * 3 ^ e.val :=
      Finset.sum_le_sum fun e _ => Nat.mul_le_mul_right _ (by omega)
    have hval : ∑ e : Fin 7, 2 * 3 ^ e.val = 2186 := by decide
    omega
  have hdigit_toW (d : Fin 7 → Fin 3) (e : Fin 7) : digit3 (toW d) e.val = (d e).val := by
    unfold toW digit3
    let dd : ℕ → ℕ := fun k => if h : k < 7 then (d ⟨k, h⟩).val else 0
    have hsum : ∑ k : Fin 7, (d k).val * 3 ^ k.val = ∑ k ∈ Finset.range 7, dd k * 3 ^ k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => dd k * 3 ^ k)]
      apply Finset.sum_congr rfl; intro k _; simp [dd, k.isLt]
    rw [hsum]
    have hd_lt : ∀ k < 7, dd k < 3 := fun k hk => by simp only [dd, dif_pos hk]; exact (d ⟨k, hk⟩).isLt
    have hrange7 : Finset.range 7 = Finset.range (e.val + (1 + (7 - (e.val + 1)))) := by congr 1; omega
    rw [hrange7, Finset.sum_range_add, Finset.sum_range_add]
    have hlo_all : ∀ m ≤ 7, ∑ x ∈ Finset.range m, dd x * 3 ^ x < 3 ^ m := by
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
    have hhi_eq : ∑ x ∈ Finset.range (7 - (e.val + 1)), dd (e.val + 1 + x) * 3 ^ (e.val + 1 + x) =
        (∑ x ∈ Finset.range (7 - (e.val + 1)), dd (e.val + 1 + x) * 3 ^ x * 3) * 3 ^ e.val := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _
      rw [pow_add, pow_add, pow_one]; ring
    rw [show ∑ x ∈ Finset.range (7 - (e.val + 1)), dd (e.val + (1 + x)) * 3 ^ (e.val + (1 + x)) =
        ∑ x ∈ Finset.range (7 - (e.val + 1)), dd (e.val + 1 + x) * 3 ^ (e.val + 1 + x) from
        Finset.sum_congr rfl fun x _ => by rw [add_assoc], hhi_eq, ← add_mul,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo_lt, zero_add]
    have h3mul : ∑ x ∈ Finset.range (7 - (e.val + 1)), dd (e.val + 1 + x) * 3 ^ x * 3 =
        (∑ x ∈ Finset.range (7 - (e.val + 1)), dd (e.val + 1 + x) * 3 ^ x) * 3 := by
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
  have hbij : ∑ w ∈ Finset.range 2187, ((2 ^ ones3 w : ℕ) : ℝ) * basis2 w t =
      ∑ d : Fin 7 → Fin 3, ((2 ^ ones3 (toW d) : ℕ) : ℝ) * basis2 (toW d) t := by
    symm
    refine Finset.sum_bij (fun d _ => toW d)
      (fun d _ => Finset.mem_range.mpr (htoW_lt d))
      (fun d1 _ d2 _ h => funext fun e => Fin.ext (by
        have := congrArg (fun x => digit3 x e.val) h
        rwa [hdigit_toW, hdigit_toW] at this))
      (fun w hw => ⟨ofW w, Finset.mem_univ _, by
        unfold toW ofW; dsimp only
        rw [Fin.sum_univ_eq_sum_range (fun e => digit3 w e * 3 ^ e)]
        exact (hbase3 7 w (Finset.mem_range.mp hw)).symm⟩)
      (fun _ _ => rfl)
  rw [hbij]
  have hterm (d : Fin 7 → Fin 3) :
      ((2 ^ ones3 (toW d) : ℕ) : ℝ) * basis2 (toW d) t =
      ∏ e : Fin 7,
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
  rw [← Fintype.prod_sum (fun (e : Fin 7) (c : Fin 3) =>
    if c.val = 0 then (1 - t e) ^ 2 else if c.val = 1 then 2 * (t e * (1 - t e)) else t e ^ 2)]
  apply Finset.prod_eq_one; intro e _
  rw [Fin.sum_univ_three]; simp; ring

private lemma eval1_splitLFun (k : Fin 7) (f : (Fin 7 → Bool) → ℕ) (t : Fin 7 → ℝ) :
    eval1 (splitLFun k f) (Function.update t k (2 * t k)) = 2 * eval1 f t := by
  unfold eval1 splitLFun
  let fl : (Fin 7 → Bool) ≃ (Fin 7 → Bool) :=
    { toFun := fun u => Function.update u k (!u k)
      invFun := fun u => Function.update u k (!u k)
      left_inv := fun u => by ext i; by_cases hi : i = k <;> simp [hi]
      right_inv := fun u => by ext i; by_cases hi : i = k <;> simp [hi] }
  -- Pair each `u` with `u k = false` and `Function.update u k true`!
  let eSplit : (Bool × (Fin 7 → Bool)) → ℝ := fun _ => 0
  -- Simpler: peel `k` from `Fin 7 → Bool` by splitting `Finset.univ` into `u k = false` and `u k = true`!
  have hprod_rest (u : Fin 7 → Bool) :
      (∏ e ∈ Finset.univ.erase k, if u e then Function.update t k (2 * t k) e else 1 - Function.update t k (2 * t k) e) =
      ∏ e ∈ Finset.univ.erase k, if u e then t e else 1 - t e :=
    Finset.prod_congr rfl fun e he => by rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  have hsplit_sum (g : (Fin 7 → Bool) → ℝ) :
      ∑ u : Fin 7 → Bool, g u =
      ∑ u ∈ Finset.univ.filter (fun u : Fin 7 → Bool => u k = false),
        (g u + g (Function.update u k true)) := by
    have hdisj : Disjoint (Finset.univ.filter (fun u : Fin 7 → Bool => u k = false))
        (Finset.univ.filter (fun u : Fin 7 → Bool => u k = true)) :=
      Finset.disjoint_filter.mpr fun u _ h1 h2 => by rw [h1] at h2; exact Bool.false_ne_true h2
    have hunion : Finset.univ.filter (fun u : Fin 7 → Bool => u k = false) ∪
        Finset.univ.filter (fun u : Fin 7 → Bool => u k = true) = Finset.univ := by
      ext u; simp
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
    congr 1
    have hbij : ∑ u ∈ Finset.univ.filter (fun u : Fin 7 → Bool => u k = false), g (Function.update u k true) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin 7 → Bool => u k = true), g u := by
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

private lemma eval1_splitRFun (k : Fin 7) (f : (Fin 7 → Bool) → ℕ) (t : Fin 7 → ℝ) :
    eval1 (splitRFun k f) (Function.update t k (2 * t k - 1)) = 2 * eval1 f t := by
  unfold eval1 splitRFun
  have hprod_rest (u : Fin 7 → Bool) :
      (∏ e ∈ Finset.univ.erase k, if u e then Function.update t k (2 * t k - 1) e else 1 - Function.update t k (2 * t k - 1) e) =
      ∏ e ∈ Finset.univ.erase k, if u e then t e else 1 - t e :=
    Finset.prod_congr rfl fun e he => by rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  have hsplit_sum (g : (Fin 7 → Bool) → ℝ) :
      ∑ u : Fin 7 → Bool, g u =
      ∑ u ∈ Finset.univ.filter (fun u : Fin 7 → Bool => u k = false),
        (g u + g (Function.update u k true)) := by
    have hdisj : Disjoint (Finset.univ.filter (fun u : Fin 7 → Bool => u k = false))
        (Finset.univ.filter (fun u : Fin 7 → Bool => u k = true)) :=
      Finset.disjoint_filter.mpr fun u _ h1 h2 => by rw [h1] at h2; exact Bool.false_ne_true h2
    have hunion : Finset.univ.filter (fun u : Fin 7 → Bool => u k = false) ∪
        Finset.univ.filter (fun u : Fin 7 → Bool => u k = true) = Finset.univ := by
      ext u; simp
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
    congr 1
    have hbij : ∑ u ∈ Finset.univ.filter (fun u : Fin 7 → Bool => u k = false), g (Function.update u k true) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin 7 → Bool => u k = true), g u := by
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

/-! ## 7. Rank-1 Tensor Soundness, `BoxInv`, `buildK3And`, `buildK3Tri`, `packMask` -/

private def rank1Fun (sc : ℕ) (c : ℕ → ℕ × ℕ) (u : Fin 7 → Bool) : ℕ :=
  sc * ∏ e : Fin 7, if u e then (c e.val).2 else (c e.val).1

private lemma rank1_eq_pack1 (sc : ℕ) (c : ℕ → ℕ × ℕ)
    (hbnd : ∀ u : Fin 7 → Bool, rank1Fun sc c u < B) :
    rank1 sc c = pack1 (rank1Fun sc c) := by
  let g : ℕ → ℕ → ℕ := fun e d => if d = 0 then (c e).1 else if d = 1 then (c e).2 else 0
  have h := kron7_packVec sc g
    (fun w hw => by
      by_cases hall : ∀ e : Fin 7, digit3 w e.val < 2
      · have heq := eq_idx3Bool_of_digits_lt_two hw hall
        set u : Fin 7 → Bool := fun e => digit3 w e.val == 1
        have hprod : sc * ∏ e : Fin 7, g e.val (digit3 w e.val) = rank1Fun sc c u := by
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
      kron7 (fun e acc => g e 0 * acc + (g e 1 * acc) * powB3 e + (g e 2 * acc) * (powB3 e * powB3 e)) sc := by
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

private lemma eval1_rank1Fun (sc : ℕ) (c : ℕ → ℕ × ℕ) (t : Fin 7 → ℝ) :
    eval1 (rank1Fun sc c) t =
    (sc : ℝ) * ∏ e : Fin 7, ((1 - t e) * ((c e.val).1 : ℝ) + t e * ((c e.val).2 : ℝ)) := by
  unfold eval1 rank1Fun
  have hterm (u : Fin 7 → Bool) :
      (∏ e : Fin 7, if u e then t e else 1 - t e) * ((sc * ∏ e : Fin 7, if u e then (c e.val).2 else (c e.val).1 : ℕ) : ℝ) =
      (sc : ℝ) * ∏ e : Fin 7, (if u e then t e * ((c e.val).2 : ℝ) else (1 - t e) * ((c e.val).1 : ℝ)) := by
    push_cast
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1; apply Finset.prod_congr rfl; intro e _
    cases u e <;> simp
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum (fun (e : Fin 7) (b : Bool) =>
    if b then t e * ((c e.val).2 : ℝ) else (1 - t e) * ((c e.val).1 : ℝ))]
  apply Finset.prod_congr rfl; intro e _
  simp [Fintype.sum_bool]; ring

private def BoxInv (b : Box7) : Prop :=
  (∑ e : Fin 7, b.getSh e.val) = b.depth ∧ ∀ e : Fin 7, b.getLo e.val < 2 ^ b.getSh e.val

private lemma rootBox_inv : BoxInv rootBox := by
  constructor
  · decide
  · intro e; fin_cases e <;> decide

private lemma splitBoxL_getSh (b : Box7) (k e : Fin 7) :
    (splitBoxL b k.val).getSh e.val = if e = k then b.getSh e.val + 1 else b.getSh e.val := by
  fin_cases k <;> fin_cases e <;> rfl

private lemma splitBoxL_getLo (b : Box7) (k e : Fin 7) :
    (splitBoxL b k.val).getLo e.val = if e = k then 2 * b.getLo e.val else b.getLo e.val := by
  fin_cases k <;> fin_cases e <;> rfl

private lemma splitBoxR_getSh (b : Box7) (k e : Fin 7) :
    (splitBoxR b k.val).getSh e.val = if e = k then b.getSh e.val + 1 else b.getSh e.val := by
  fin_cases k <;> fin_cases e <;> rfl

private lemma splitBoxR_getLo (b : Box7) (k e : Fin 7) :
    (splitBoxR b k.val).getLo e.val = if e = k then 2 * b.getLo e.val + 1 else b.getLo e.val := by
  fin_cases k <;> fin_cases e <;> rfl

private lemma splitBoxL_depth (b : Box7) (k : Fin 7) :
    (splitBoxL b k.val).depth = b.depth + 1 := by fin_cases k <;> rfl

private lemma splitBoxR_depth (b : Box7) (k : Fin 7) :
    (splitBoxR b k.val).depth = b.depth + 1 := by fin_cases k <;> rfl

private lemma splitBoxL_inv {b : Box7} (hb : BoxInv b) (k : Fin 7) : BoxInv (splitBoxL b k.val) := by
  constructor
  · rw [splitBoxL_depth, ← hb.1]
    simp_rw [splitBoxL_getSh]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ (fun e : Fin 7 => b.getSh e.val) (Finset.mem_univ k)]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ Finset.univ.erase k, (if x = k then b.getSh x.val + 1 else b.getSh x.val) =
        ∑ x ∈ Finset.univ.erase k, b.getSh x.val :=
      Finset.sum_congr rfl fun x hx => if_neg (Finset.ne_of_mem_erase hx)
    rw [hrest]; omega
  · intro e; rw [splitBoxL_getLo, splitBoxL_getSh]
    split_ifs
    · have := hb.2 e; rw [pow_succ]; omega
    · exact hb.2 e

private lemma splitBoxR_inv {b : Box7} (hb : BoxInv b) (k : Fin 7) : BoxInv (splitBoxR b k.val) := by
  constructor
  · rw [splitBoxR_depth, ← hb.1]
    simp_rw [splitBoxR_getSh]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ (fun e : Fin 7 => b.getSh e.val) (Finset.mem_univ k)]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ Finset.univ.erase k, (if x = k then b.getSh x.val + 1 else b.getSh x.val) =
        ∑ x ∈ Finset.univ.erase k, b.getSh x.val :=
      Finset.sum_congr rfl fun x hx => if_neg (Finset.ne_of_mem_erase hx)
    rw [hrest]; omega
  · intro e; rw [splitBoxR_getLo, splitBoxR_getSh]
    split_ifs
    · have := hb.2 e; rw [pow_succ]; omega
    · exact hb.2 e

private noncomputable def boxCoord (b : Box7) (t : Fin 7 → ℝ) (i : Fin 7) : ℝ :=
  ((b.getLo i.val : ℝ) + t i) / (2 : ℝ) ^ (b.getSh i.val)

private lemma boxCoord_mem_Icc {b : Box7} (hb : BoxInv b) {t : Fin 7 → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) (i : Fin 7) :
    boxCoord b t i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold boxCoord
  have hD : (0 : ℝ) < (2 : ℝ) ^ (b.getSh i.val) := by positivity
  have hlo1 : (b.getLo i.val : ℝ) + 1 ≤ (2 : ℝ) ^ (b.getSh i.val) := by
    have : b.getLo i.val + 1 ≤ 2 ^ b.getSh i.val := hb.2 i
    exact_mod_cast this
  constructor
  · exact div_nonneg (by linarith [(ht i).1, (Nat.cast_nonneg (b.getLo i.val) : (0 : ℝ) ≤ _)]) hD.le
  · rw [div_le_one hD]; linarith [(ht i).2]

private lemma witEnds_le {b : Box7} (hb : BoxInv b) (i : Fin 7) (inv : Bool) :
    (witEnds b i.val inv).1 ≤ 2 ^ b.getSh i.val ∧ (witEnds b i.val inv).2 ≤ 2 ^ b.getSh i.val := by
  unfold witEnds
  have hlt := hb.2 i
  cases inv <;> simp <;> omega

private lemma eval_witEnds {b : Box7} (hb : BoxInv b) (i : Fin 7) (inv : Bool) (t : Fin 7 → ℝ) :
    (1 - t i) * ((witEnds b i.val inv).1 : ℝ) + t i * ((witEnds b i.val inv).2 : ℝ) =
    (2 : ℝ) ^ b.getSh i.val * (if inv then 1 - boxCoord b t i else boxCoord b t i) := by
  have hD : (2 : ℝ) ^ b.getSh i.val ≠ 0 := by positivity
  have hlt : b.getLo i.val + 1 ≤ 2 ^ b.getSh i.val := hb.2 i
  unfold witEnds boxCoord
  cases inv
  · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; field_simp [hD]; ring
  · simp only [↓reduceIte]
    have hsub1 : ((2 ^ b.getSh i.val - b.getLo i.val : ℕ) : ℝ) = (2 : ℝ) ^ b.getSh i.val - (b.getLo i.val : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hsub2 : ((2 ^ b.getSh i.val - b.getLo i.val - 1 : ℕ) : ℝ) = (2 : ℝ) ^ b.getSh i.val - (b.getLo i.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hsub1, hsub2]; field_simp [hD]; ring

private lemma sum4_le_depth {b : Box7} (hb : BoxInv b) {w : K3Wit} (hd : w.distinct = true) :
    b.getSh w.a + b.getSh w.x0 + b.getSh w.x1 + b.getSh w.x2 ≤ b.depth := by
  simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hd
  rcases hd with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, h0⟩, h1⟩, h2⟩, h01⟩, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩
  let fa : Fin 7 := ⟨w.a, ha⟩; let f0 : Fin 7 := ⟨w.x0, h0⟩
  let f1 : Fin 7 := ⟨w.x1, h1⟩; let f2 : Fin 7 := ⟨w.x2, h2⟩
  let S : Finset (Fin 7) := {fa, f0, f1, f2}
  have hle : ∑ i ∈ S, b.getSh i.val ≤ ∑ i : Fin 7, b.getSh i.val :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hne (x y : Fin 7) (h : x.val ≠ y.val) : x ≠ y := fun he => h (congrArg Fin.val he)
  have hS : ∑ i ∈ S, b.getSh i.val = b.getSh w.a + b.getSh w.x0 + b.getSh w.x1 + b.getSh w.x2 := by
    simp only [S]
    rw [Finset.sum_insert (by simp [hne fa f0 h01, hne fa f1 h02, hne fa f2 h03]),
        Finset.sum_insert (by simp [hne f0 f1 h12, hne f0 f2 h13]),
        Finset.sum_insert (by simp [hne f1 f2 h23]),
        Finset.sum_singleton]; dsimp only [fa, f0, f1, f2]; omega
  rw [hb.1] at hle; omega

private lemma buildK3And_spec {b : Box7} (hb : BoxInv b) (hd28 : b.depth ≤ 28)
    {w : K3Wit} (hd : w.distinct = true) :
    ∃ fA : (Fin 7 → Bool) → ℕ,
      buildK3And b w = pack1 fA ∧
      (∀ u, fA u ≤ 2 ^ b.depth) ∧
      ∀ t : Fin 7 → ℝ,
        eval1 fA t = (2 : ℝ) ^ b.depth *
          ((if w.ai then 1 - boxCoord b t ⟨w.a, by simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.1.1.1.1.1.1.1.1⟩
            else boxCoord b t ⟨w.a, by simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.1.1.1.1.1.1.1.1⟩) *
           ((if w.x0i then 1 - boxCoord b t ⟨w.x0, by simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.1.1.1.1.1.1.1.2⟩
             else boxCoord b t ⟨w.x0, by simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.1.1.1.1.1.1.1.2⟩) *
            (if w.x1i then 1 - boxCoord b t ⟨w.x1, by simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.1.1.1.1.1.1.2⟩
             else boxCoord b t ⟨w.x1, by simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.1.1.1.1.1.1.2⟩) *
            (if w.x2i then 1 - boxCoord b t ⟨w.x2, by simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.1.1.1.1.1.2⟩
             else boxCoord b t ⟨w.x2, by simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.1.1.1.1.1.2⟩))) := by
  have hsum4 := sum4_le_depth hb hd
  simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hd
  rcases hd with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, h0⟩, h1⟩, h2⟩, h01⟩, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩
  let fa : Fin 7 := ⟨w.a, ha⟩; let f0 : Fin 7 := ⟨w.x0, h0⟩
  let f1 : Fin 7 := ⟨w.x1, h1⟩; let f2 : Fin 7 := ⟨w.x2, h2⟩
  let rem := b.depth - (b.getSh w.a + b.getSh w.x0 + b.getSh w.x1 + b.getSh w.x2)
  let cf : ℕ → ℕ × ℕ := fun e =>
    if e == w.a then witEnds b w.a w.ai
    else if e == w.x0 then witEnds b w.x0 w.x0i
    else if e == w.x1 then witEnds b w.x1 w.x1i
    else if e == w.x2 then witEnds b w.x2 w.x2i
    else (1, 1)
  refine ⟨rank1Fun (2 ^ rem) cf, ?_, ?_, ?_⟩
  · apply rank1_eq_pack1; intro u
    have hle : rank1Fun (2 ^ rem) cf u ≤ 2 ^ b.depth := by
      unfold rank1Fun
      have hprod : ∏ e : Fin 7, (if u e then (cf e.val).2 else (cf e.val).1) ≤
          2 ^ b.getSh w.a * 2 ^ b.getSh w.x0 * 2 ^ b.getSh w.x1 * 2 ^ b.getSh w.x2 := by
        let S : Finset (Fin 7) := {fa, f0, f1, f2}
        have h1' : ∏ e : Fin 7, (if u e then (cf e.val).2 else (cf e.val).1) =
            ∏ e ∈ S, (if u e then (cf e.val).2 else (cf e.val).1) := by
          symm; apply Finset.prod_subset (Finset.subset_univ _)
          intro e _ hnot
          have hna : e.val ≠ w.a := fun h => hnot (by simp [S, fa, Fin.ext_iff, h])
          have hn0 : e.val ≠ w.x0 := fun h => hnot (by simp [S, f0, Fin.ext_iff, h])
          have hn1 : e.val ≠ w.x1 := fun h => hnot (by simp [S, f1, Fin.ext_iff, h])
          have hn2 : e.val ≠ w.x2 := fun h => hnot (by simp [S, f2, Fin.ext_iff, h])
          simp [cf, hna, hn0, hn1, hn2]
        rw [h1']
        have hne (x y : Fin 7) (h : x.val ≠ y.val) : x ≠ y := fun he => h (congrArg Fin.val he)
        simp only [S]
        rw [Finset.prod_insert (by simp [hne fa f0 h01, hne fa f1 h02, hne fa f2 h03]),
            Finset.prod_insert (by simp [hne f0 f1 h12, hne f0 f2 h13]),
            Finset.prod_insert (by simp [hne f1 f2 h23]),
            Finset.prod_singleton]
        have hca : (if u fa then (cf fa.val).2 else (cf fa.val).1) ≤ 2 ^ b.getSh w.a := by
          simp only [cf, fa, beq_self_eq_true, ↓reduceIte]; cases u ⟨w.a, ha⟩
          exact (witEnds_le hb ⟨w.a, ha⟩ w.ai).1; exact (witEnds_le hb ⟨w.a, ha⟩ w.ai).2
        have hc0 : (if u f0 then (cf f0.val).2 else (cf f0.val).1) ≤ 2 ^ b.getSh w.x0 := by
          simp only [cf, f0, beq_iff_eq, h01.symm, ↓reduceIte]; cases u ⟨w.x0, h0⟩
          exact (witEnds_le hb ⟨w.x0, h0⟩ w.x0i).1; exact (witEnds_le hb ⟨w.x0, h0⟩ w.x0i).2
        have hc1 : (if u f1 then (cf f1.val).2 else (cf f1.val).1) ≤ 2 ^ b.getSh w.x1 := by
          simp only [cf, f1, beq_iff_eq, h02.symm, h12.symm, ↓reduceIte]; cases u ⟨w.x1, h1⟩
          exact (witEnds_le hb ⟨w.x1, h1⟩ w.x1i).1; exact (witEnds_le hb ⟨w.x1, h1⟩ w.x1i).2
        have hc2 : (if u f2 then (cf f2.val).2 else (cf f2.val).1) ≤ 2 ^ b.getSh w.x2 := by
          simp only [cf, f2, beq_iff_eq, h03.symm, h13.symm, h23.symm, ↓reduceIte]; cases u ⟨w.x2, h2⟩
          exact (witEnds_le hb ⟨w.x2, h2⟩ w.x2i).1; exact (witEnds_le hb ⟨w.x2, h2⟩ w.x2i).2
        have m1 := Nat.mul_le_mul hca hc0
        have m2 := Nat.mul_le_mul m1 hc1
        have m3 := Nat.mul_le_mul m2 hc2
        linarith
      calc 2 ^ rem * ∏ e : Fin 7, (if u e then (cf e.val).2 else (cf e.val).1)
          ≤ 2 ^ rem * (2 ^ b.getSh w.a * 2 ^ b.getSh w.x0 * 2 ^ b.getSh w.x1 * 2 ^ b.getSh w.x2) :=
            Nat.mul_le_mul_left _ hprod
        _ = 2 ^ b.depth := by
            rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
            congr 1; omega
    exact lt_of_le_of_lt hle (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hd28) (by decide))
  · intro u
    unfold rank1Fun
    have hprod : ∏ e : Fin 7, (if u e then (cf e.val).2 else (cf e.val).1) ≤
        2 ^ b.getSh w.a * 2 ^ b.getSh w.x0 * 2 ^ b.getSh w.x1 * 2 ^ b.getSh w.x2 := by
      let S : Finset (Fin 7) := {fa, f0, f1, f2}
      have h1' : ∏ e : Fin 7, (if u e then (cf e.val).2 else (cf e.val).1) =
          ∏ e ∈ S, (if u e then (cf e.val).2 else (cf e.val).1) := by
        symm; apply Finset.prod_subset (Finset.subset_univ _)
        intro e _ hnot
        have hna : e.val ≠ w.a := fun h => hnot (by simp [S, fa, Fin.ext_iff, h])
        have hn0 : e.val ≠ w.x0 := fun h => hnot (by simp [S, f0, Fin.ext_iff, h])
        have hn1 : e.val ≠ w.x1 := fun h => hnot (by simp [S, f1, Fin.ext_iff, h])
        have hn2 : e.val ≠ w.x2 := fun h => hnot (by simp [S, f2, Fin.ext_iff, h])
        simp [cf, hna, hn0, hn1, hn2]
      rw [h1']
      have hne (x y : Fin 7) (h : x.val ≠ y.val) : x ≠ y := fun he => h (congrArg Fin.val he)
      simp only [S]
      rw [Finset.prod_insert (by simp [hne fa f0 h01, hne fa f1 h02, hne fa f2 h03]),
          Finset.prod_insert (by simp [hne f0 f1 h12, hne f0 f2 h13]),
          Finset.prod_insert (by simp [hne f1 f2 h23]),
          Finset.prod_singleton]
      have hca : (if u fa then (cf fa.val).2 else (cf fa.val).1) ≤ 2 ^ b.getSh w.a := by
        simp only [cf, fa, beq_self_eq_true, ↓reduceIte]; cases u ⟨w.a, ha⟩
        exact (witEnds_le hb ⟨w.a, ha⟩ w.ai).1; exact (witEnds_le hb ⟨w.a, ha⟩ w.ai).2
      have hc0 : (if u f0 then (cf f0.val).2 else (cf f0.val).1) ≤ 2 ^ b.getSh w.x0 := by
        simp only [cf, f0, beq_iff_eq, h01.symm, ↓reduceIte]; cases u ⟨w.x0, h0⟩
        exact (witEnds_le hb ⟨w.x0, h0⟩ w.x0i).1; exact (witEnds_le hb ⟨w.x0, h0⟩ w.x0i).2
      have hc1 : (if u f1 then (cf f1.val).2 else (cf f1.val).1) ≤ 2 ^ b.getSh w.x1 := by
        simp only [cf, f1, beq_iff_eq, h02.symm, h12.symm, ↓reduceIte]; cases u ⟨w.x1, h1⟩
        exact (witEnds_le hb ⟨w.x1, h1⟩ w.x1i).1; exact (witEnds_le hb ⟨w.x1, h1⟩ w.x1i).2
      have hc2 : (if u f2 then (cf f2.val).2 else (cf f2.val).1) ≤ 2 ^ b.getSh w.x2 := by
        simp only [cf, f2, beq_iff_eq, h03.symm, h13.symm, h23.symm, ↓reduceIte]; cases u ⟨w.x2, h2⟩
        exact (witEnds_le hb ⟨w.x2, h2⟩ w.x2i).1; exact (witEnds_le hb ⟨w.x2, h2⟩ w.x2i).2
      have m1 := Nat.mul_le_mul hca hc0
      have m2 := Nat.mul_le_mul m1 hc1
      have m3 := Nat.mul_le_mul m2 hc2
      linarith
    calc 2 ^ rem * ∏ e : Fin 7, (if u e then (cf e.val).2 else (cf e.val).1)
        ≤ 2 ^ rem * (2 ^ b.getSh w.a * 2 ^ b.getSh w.x0 * 2 ^ b.getSh w.x1 * 2 ^ b.getSh w.x2) :=
          Nat.mul_le_mul_left _ hprod
      _ = 2 ^ b.depth := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
          congr 1; omega
  · intro t
    rw [eval1_rank1Fun]
    have hsc : ((2 ^ rem : ℕ) : ℝ) = (2 : ℝ) ^ rem := by push_cast; rfl
    rw [hsc]
    let S : Finset (Fin 7) := {fa, f0, f1, f2}
    have h1' : ∏ e : Fin 7, ((1 - t e) * ((cf e.val).1 : ℝ) + t e * ((cf e.val).2 : ℝ)) =
        ∏ e ∈ S, ((1 - t e) * ((cf e.val).1 : ℝ) + t e * ((cf e.val).2 : ℝ)) := by
      symm; apply Finset.prod_subset (Finset.subset_univ _)
      intro e _ hnot
      have hna : e.val ≠ w.a := fun h => hnot (by simp [S, fa, Fin.ext_iff, h])
      have hn0 : e.val ≠ w.x0 := fun h => hnot (by simp [S, f0, Fin.ext_iff, h])
      have hn1 : e.val ≠ w.x1 := fun h => hnot (by simp [S, f1, Fin.ext_iff, h])
      have hn2 : e.val ≠ w.x2 := fun h => hnot (by simp [S, f2, Fin.ext_iff, h])
      simp [cf, hna, hn0, hn1, hn2]
    rw [h1']
    have hne (x y : Fin 7) (h : x.val ≠ y.val) : x ≠ y := fun he => h (congrArg Fin.val he)
    simp only [S]
    rw [Finset.prod_insert (by simp [hne fa f0 h01, hne fa f1 h02, hne fa f2 h03]),
        Finset.prod_insert (by simp [hne f0 f1 h12, hne f0 f2 h13]),
        Finset.prod_insert (by simp [hne f1 f2 h23]),
        Finset.prod_singleton]
    have ea : (1 - t fa) * ((cf fa.val).1 : ℝ) + t fa * ((cf fa.val).2 : ℝ) =
        (2 : ℝ) ^ b.getSh w.a * (if w.ai then 1 - boxCoord b t fa else boxCoord b t fa) := by
      simp only [cf, fa, beq_self_eq_true, ↓reduceIte]; exact eval_witEnds hb fa w.ai t
    have e0 : (1 - t f0) * ((cf f0.val).1 : ℝ) + t f0 * ((cf f0.val).2 : ℝ) =
        (2 : ℝ) ^ b.getSh w.x0 * (if w.x0i then 1 - boxCoord b t f0 else boxCoord b t f0) := by
      simp only [cf, f0, beq_iff_eq, h01.symm, ↓reduceIte]; exact eval_witEnds hb f0 w.x0i t
    have e1 : (1 - t f1) * ((cf f1.val).1 : ℝ) + t f1 * ((cf f1.val).2 : ℝ) =
        (2 : ℝ) ^ b.getSh w.x1 * (if w.x1i then 1 - boxCoord b t f1 else boxCoord b t f1) := by
      simp only [cf, f1, beq_iff_eq, h02.symm, h12.symm, ↓reduceIte]; exact eval_witEnds hb f1 w.x1i t
    have e2 : (1 - t f2) * ((cf f2.val).1 : ℝ) + t f2 * ((cf f2.val).2 : ℝ) =
        (2 : ℝ) ^ b.getSh w.x2 * (if w.x2i then 1 - boxCoord b t f2 else boxCoord b t f2) := by
      simp only [cf, f2, beq_iff_eq, h03.symm, h13.symm, h23.symm, ↓reduceIte]; exact eval_witEnds hb f2 w.x2i t
    rw [ea, e0, e1, e2]
    have hpow : (2 : ℝ) ^ rem * (2 : ℝ) ^ b.getSh w.a * (2 : ℝ) ^ b.getSh w.x0 *
        (2 : ℝ) ^ b.getSh w.x1 * (2 : ℝ) ^ b.getSh w.x2 = (2 : ℝ) ^ b.depth := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    rw [← hpow]; ring

private lemma buildK3Tri_spec {b : Box7} (hb : BoxInv b) (hd28 : b.depth ≤ 28)
    {w : K3Wit} (hd : w.distinct = true) :
    ∃ fT : (Fin 7 → Bool) → ℕ,
      buildK3Tri b w = pack1 fT ∧
      (∀ u, fT u ≤ 3 * 2 ^ b.depth) ∧
      ∀ t : Fin 7 → ℝ,
        eval1 fT t = (2 : ℝ) ^ b.depth *
          ((1 - (if w.ai then 1 - boxCoord b t ⟨w.a, by simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.1.1.1.1.1.1.1.1⟩
                 else boxCoord b t ⟨w.a, by simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.1.1.1.1.1.1.1.1⟩)) *
           triT (if w.x0i then 1 - boxCoord b t ⟨w.x0, by simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.1.1.1.1.1.1.1.2⟩
                 else boxCoord b t ⟨w.x0, by simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.1.1.1.1.1.1.1.2⟩)
                (if w.x1i then 1 - boxCoord b t ⟨w.x1, by simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.1.1.1.1.1.1.2⟩
                 else boxCoord b t ⟨w.x1, by simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.1.1.1.1.1.1.2⟩)
                (if w.x2i then 1 - boxCoord b t ⟨w.x2, by simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.1.1.1.1.1.2⟩
                 else boxCoord b t ⟨w.x2, by simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.1.1.1.1.1.2⟩)) := by
  have hsum4 := sum4_le_depth hb hd
  simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hd
  rcases hd with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, h0⟩, h1⟩, h2⟩, h01⟩, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩
  let fa : Fin 7 := ⟨w.a, ha⟩; let f0 : Fin 7 := ⟨w.x0, h0⟩
  let f1 : Fin 7 := ⟨w.x1, h1⟩; let f2 : Fin 7 := ⟨w.x2, h2⟩
  let rem := b.depth - (b.getSh w.a + b.getSh w.x0 + b.getSh w.x1 + b.getSh w.x2)
  let Da := 2 ^ b.getSh w.a
  let D0 := 2 ^ b.getSh w.x0
  let D1 := 2 ^ b.getSh w.x1
  let D2 := 2 ^ b.getSh w.x2
  let wa := witEnds b w.a w.ai
  let w0 := witEnds b w.x0 w.x0i
  let w1 := witEnds b w.x1 w.x1i
  let w2 := witEnds b w.x2 w.x2i
  let qa := (Da - wa.1, Da - wa.2)
  let q0 := (D0 - w0.1, D0 - w0.2)
  let q1 := (D1 - w1.1, D1 - w1.2)
  let q2 := (D2 - w2.1, D2 - w2.2)
  let sc := 2 ^ rem
  let c1 : ℕ → ℕ × ℕ := fun e =>
    if e == w.a then qa else if e == w.x0 then (D0, D0) else if e == w.x1 then q1 else if e == w.x2 then q2 else (1, 1)
  let c2 : ℕ → ℕ × ℕ := fun e =>
    if e == w.a then qa else if e == w.x0 then q0 else if e == w.x1 then w1 else if e == w.x2 then q2 else (1, 1)
  let c3 : ℕ → ℕ × ℕ := fun e =>
    if e == w.a then qa else if e == w.x0 then q0 else if e == w.x1 then q1 else if e == w.x2 then w2 else (1, 1)
  have hD_eq (i : ℕ) : (2 ^ b.getSh i : ℕ) = 2 ^ b.getSh i := rfl
  have hbound_c (cf : ℕ → ℕ × ℕ)
      (hca : (cf w.a).1 ≤ 2 ^ b.getSh w.a ∧ (cf w.a).2 ≤ 2 ^ b.getSh w.a)
      (hc0 : (cf w.x0).1 ≤ 2 ^ b.getSh w.x0 ∧ (cf w.x0).2 ≤ 2 ^ b.getSh w.x0)
      (hc1 : (cf w.x1).1 ≤ 2 ^ b.getSh w.x1 ∧ (cf w.x1).2 ≤ 2 ^ b.getSh w.x1)
      (hc2 : (cf w.x2).1 ≤ 2 ^ b.getSh w.x2 ∧ (cf w.x2).2 ≤ 2 ^ b.getSh w.x2)
      (hrest : ∀ e : Fin 7, e.val ≠ w.a → e.val ≠ w.x0 → e.val ≠ w.x1 → e.val ≠ w.x2 → cf e.val = (1, 1))
      (u : Fin 7 → Bool) :
      rank1Fun sc cf u ≤ 2 ^ b.depth := by
    unfold rank1Fun
    have hsc : sc = 2 ^ rem := rfl
    rw [hsc]
    let S : Finset (Fin 7) := {fa, f0, f1, f2}
    have h1' : ∏ e : Fin 7, (if u e then (cf e.val).2 else (cf e.val).1) =
        ∏ e ∈ S, (if u e then (cf e.val).2 else (cf e.val).1) := by
      symm; apply Finset.prod_subset (Finset.subset_univ _)
      intro e _ hnot
      have hna : e.val ≠ w.a := fun h => hnot (by simp [S, fa, Fin.ext_iff, h])
      have hn0 : e.val ≠ w.x0 := fun h => hnot (by simp [S, f0, Fin.ext_iff, h])
      have hn1 : e.val ≠ w.x1 := fun h => hnot (by simp [S, f1, Fin.ext_iff, h])
      have hn2 : e.val ≠ w.x2 := fun h => hnot (by simp [S, f2, Fin.ext_iff, h])
      rw [hrest e hna hn0 hn1 hn2]; simp
    rw [h1']
    have hne (x y : Fin 7) (h : x.val ≠ y.val) : x ≠ y := fun he => h (congrArg Fin.val he)
    simp only [S]
    rw [Finset.prod_insert (by simp [hne fa f0 h01, hne fa f1 h02, hne fa f2 h03]),
        Finset.prod_insert (by simp [hne f0 f1 h12, hne f0 f2 h13]),
        Finset.prod_insert (by simp [hne f1 f2 h23]),
        Finset.prod_singleton]
    have pa : (if u fa then (cf fa.val).2 else (cf fa.val).1) ≤ 2 ^ b.getSh w.a := by
      cases u fa; exact hca.1; exact hca.2
    have p0 : (if u f0 then (cf f0.val).2 else (cf f0.val).1) ≤ 2 ^ b.getSh w.x0 := by
      cases u f0; exact hc0.1; exact hc0.2
    have p1 : (if u f1 then (cf f1.val).2 else (cf f1.val).1) ≤ 2 ^ b.getSh w.x1 := by
      cases u f1; exact hc1.1; exact hc1.2
    have p2 : (if u f2 then (cf f2.val).2 else (cf f2.val).1) ≤ 2 ^ b.getSh w.x2 := by
      cases u f2; exact hc2.1; exact hc2.2
    have hprod : (if u fa then (cf fa.val).2 else (cf fa.val).1) *
        ((if u f0 then (cf f0.val).2 else (cf f0.val).1) *
         ((if u f1 then (cf f1.val).2 else (cf f1.val).1) *
          (if u f2 then (cf f2.val).2 else (cf f2.val).1))) ≤
        2 ^ b.getSh w.a * (2 ^ b.getSh w.x0 * (2 ^ b.getSh w.x1 * 2 ^ b.getSh w.x2)) :=
      Nat.mul_le_mul pa (Nat.mul_le_mul p0 (Nat.mul_le_mul p1 p2))
    calc 2 ^ rem * _ ≤ 2 ^ rem * (2 ^ b.getSh w.a * (2 ^ b.getSh w.x0 * (2 ^ b.getSh w.x1 * 2 ^ b.getSh w.x2))) :=
          Nat.mul_le_mul_left _ hprod
      _ = 2 ^ b.depth := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
          congr 1; omega
  have hqa_le : qa.1 ≤ 2 ^ b.getSh w.a ∧ qa.2 ≤ 2 ^ b.getSh w.a := by
    simp only [qa, Da, hD_eq]; exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
  have hq0_le : q0.1 ≤ 2 ^ b.getSh w.x0 ∧ q0.2 ≤ 2 ^ b.getSh w.x0 := by
    simp only [q0, D0, hD_eq]; exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
  have hq1_le : q1.1 ≤ 2 ^ b.getSh w.x1 ∧ q1.2 ≤ 2 ^ b.getSh w.x1 := by
    simp only [q1, D1, hD_eq]; exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
  have hq2_le : q2.1 ≤ 2 ^ b.getSh w.x2 ∧ q2.2 ≤ 2 ^ b.getSh w.x2 := by
    simp only [q2, D2, hD_eq]; exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
  have hb1 : ∀ u, rank1Fun sc c1 u ≤ 2 ^ b.depth := hbound_c c1
    (by simp [c1, hqa_le]) (by simp [c1, h01.symm, D0, hD_eq])
    (by simp [c1, h02.symm, h12.symm, hq1_le]) (by simp [c1, h03.symm, h13.symm, h23.symm, hq2_le])
    (fun e hna hn0 hn1 hn2 => by simp [c1, hna, hn0, hn1, hn2])
  have hb2 : ∀ u, rank1Fun sc c2 u ≤ 2 ^ b.depth := hbound_c c2
    (by simp [c2, hqa_le]) (by simp [c2, h01.symm, hq0_le])
    (by simp only [c2, h02.symm, h12.symm, beq_iff_eq, beq_self_eq_true, ↓reduceIte]; simpa [w1, f1] using witEnds_le hb f1 w.x1i)
    (by simp [c2, h03.symm, h13.symm, h23.symm, hq2_le])
    (fun e hna hn0 hn1 hn2 => by simp [c2, hna, hn0, hn1, hn2])
  have hb3 : ∀ u, rank1Fun sc c3 u ≤ 2 ^ b.depth := hbound_c c3
    (by simp [c3, hqa_le]) (by simp [c3, h01.symm, hq0_le])
    (by simp [c3, h02.symm, h12.symm, hq1_le])
    (by simp only [c3, h03.symm, h13.symm, h23.symm, beq_iff_eq, beq_self_eq_true, ↓reduceIte]; simpa [w2, f2] using witEnds_le hb f2 w.x2i)
    (fun e hna hn0 hn1 hn2 => by simp [c3, hna, hn0, hn1, hn2])
  have hltB_of (m : ℕ) (hm : m ≤ 2 ^ b.depth) : m < B :=
    lt_of_le_of_lt hm (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hd28) (by decide))
  refine ⟨fun u => rank1Fun sc c1 u + rank1Fun sc c2 u + rank1Fun sc c3 u, ?_, ?_, ?_⟩
  · unfold buildK3Tri; dsimp only
    rw [rank1_eq_pack1 sc c1 (fun u => hltB_of _ (hb1 u)),
        rank1_eq_pack1 sc c2 (fun u => hltB_of _ (hb2 u)),
        rank1_eq_pack1 sc c3 (fun u => hltB_of _ (hb3 u)),
        pack1_add, pack1_add]
  · intro u; dsimp only; have := hb1 u; have := hb2 u; have := hb3 u; omega
  · intro t
    rw [eval1_add, eval1_add, eval1_rank1Fun, eval1_rank1Fun, eval1_rank1Fun]
    have hsc : (sc : ℝ) = (2 : ℝ) ^ rem := by simp only [sc]; push_cast; rfl
    have heval_q (i : Fin 7) (inv : Bool) :
        ((1 : ℝ) - t i) * ((2 ^ b.getSh i.val - (witEnds b i.val inv).1 : ℕ) : ℝ) +
        t i * ((2 ^ b.getSh i.val - (witEnds b i.val inv).2 : ℕ) : ℝ) =
        (2 : ℝ) ^ b.getSh i.val * ((1 : ℝ) - (if inv then (1 : ℝ) - boxCoord b t i else boxCoord b t i)) := by
      have hle := witEnds_le hb i inv
      rw [hD_eq, Nat.cast_sub hle.1, Nat.cast_sub hle.2]
      push_cast
      have hw := eval_witEnds hb i inv t
      linarith
    have heval_term (cf : ℕ → ℕ × ℕ)
        (hrest : ∀ e : Fin 7, e.val ≠ w.a → e.val ≠ w.x0 → e.val ≠ w.x1 → e.val ≠ w.x2 → cf e.val = (1, 1)) :
        ∏ e : Fin 7, ((1 - t e) * ((cf e.val).1 : ℝ) + t e * ((cf e.val).2 : ℝ)) =
        ((1 - t fa) * ((cf fa.val).1 : ℝ) + t fa * ((cf fa.val).2 : ℝ)) *
        ((1 - t f0) * ((cf f0.val).1 : ℝ) + t f0 * ((cf f0.val).2 : ℝ)) *
        ((1 - t f1) * ((cf f1.val).1 : ℝ) + t f1 * ((cf f1.val).2 : ℝ)) *
        ((1 - t f2) * ((cf f2.val).1 : ℝ) + t f2 * ((cf f2.val).2 : ℝ)) := by
      let S : Finset (Fin 7) := {fa, f0, f1, f2}
      have h1' : ∏ e : Fin 7, ((1 - t e) * ((cf e.val).1 : ℝ) + t e * ((cf e.val).2 : ℝ)) =
          ∏ e ∈ S, ((1 - t e) * ((cf e.val).1 : ℝ) + t e * ((cf e.val).2 : ℝ)) := by
        symm; apply Finset.prod_subset (Finset.subset_univ _)
        intro e _ hnot
        have hna : e.val ≠ w.a := fun h => hnot (by simp [S, fa, Fin.ext_iff, h])
        have hn0 : e.val ≠ w.x0 := fun h => hnot (by simp [S, f0, Fin.ext_iff, h])
        have hn1 : e.val ≠ w.x1 := fun h => hnot (by simp [S, f1, Fin.ext_iff, h])
        have hn2 : e.val ≠ w.x2 := fun h => hnot (by simp [S, f2, Fin.ext_iff, h])
        rw [hrest e hna hn0 hn1 hn2]; simp
      rw [h1']
      have hne (x y : Fin 7) (h : x.val ≠ y.val) : x ≠ y := fun he => h (congrArg Fin.val he)
      simp only [S]
      rw [Finset.prod_insert (by simp [hne fa f0 h01, hne fa f1 h02, hne fa f2 h03]),
          Finset.prod_insert (by simp [hne f0 f1 h12, hne f0 f2 h13]),
          Finset.prod_insert (by simp [hne f1 f2 h23]),
          Finset.prod_singleton]; ring
    rw [hsc,
        heval_term c1 (fun e hna hn0 hn1 hn2 => by simp [c1, hna, hn0, hn1, hn2]),
        heval_term c2 (fun e hna hn0 hn1 hn2 => by simp [c2, hna, hn0, hn1, hn2]),
        heval_term c3 (fun e hna hn0 hn1 hn2 => by simp [c3, hna, hn0, hn1, hn2])]
    have ea := heval_q fa w.ai
    have e0q := heval_q f0 w.x0i
    have e1q := heval_q f1 w.x1i
    have e2q := heval_q f2 w.x2i
    have e1w := eval_witEnds hb f1 w.x1i t
    have e2w := eval_witEnds hb f2 w.x2i t
    have e0d : (1 - t f0) * (D0 : ℝ) + t f0 * (D0 : ℝ) = (2 : ℝ) ^ b.getSh w.x0 := by
      simp only [D0, hD_eq]; push_cast; ring
    simp only [c1, c2, c3, fa, f0, f1, f2, qa, q0, q1, q2, wa, w0, w1, w2, Da, D0, D1, D2,
      beq_iff_eq, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm, ↓reduceIte]
    dsimp only [fa, f0, f1, f2] at ea e0q e1q e2q e1w e2w
    rw [ea, e0q, e1q, e2q, e1w, e2w, e0d]
    have hpow : (2 : ℝ) ^ rem * (2 : ℝ) ^ b.getSh w.a * (2 : ℝ) ^ b.getSh w.x0 *
        (2 : ℝ) ^ b.getSh w.x1 * (2 : ℝ) ^ b.getSh w.x2 = (2 : ℝ) ^ b.depth := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    rw [triT_eq_alt, ← hpow]; ring

/-! ## 8. Connecting `packMask m` to Truth-Table Functions -/

def bits7 (u : Fin 7 → Bool) : ℕ :=
  (if u 0 then 1 else 0) + (if u 1 then 2 else 0) + (if u 2 then 4 else 0) +
  (if u 3 then 8 else 0) + (if u 4 then 16 else 0) + (if u 5 then 32 else 0) +
  (if u 6 then 64 else 0)

def maskFun (m : ℕ) (u : Fin 7 → Bool) : ℕ :=
  if m.testBit (bits7 u) then 1 else 0

noncomputable def evalMask (m : ℕ) (p : Fin 7 → ℝ) : ℝ :=
  ∑ u : Fin 7 → Bool, (∏ e : Fin 7, if u e then p e else 1 - p e) *
    (if m.testBit (bits7 u) then (1 : ℝ) else 0)

private lemma eval1_maskFun (m : ℕ) (p : Fin 7 → ℝ) :
    eval1 (maskFun m) p = evalMask m p := by
  unfold eval1 evalMask maskFun
  apply Finset.sum_congr rfl; intro u _; cases m.testBit (bits7 u) <;> simp

private lemma packMask_eq_pack1 (m : ℕ) : packMask m = pack1 (maskFun m) := by
  -- Prove general inductive form for `packAux n m idx (2^(7-n))`!
  have haux : ∀ (n : ℕ) (hn : n ≤ 7) (idx : ℕ),
      packAux n m idx (2 ^ (7 - n)) =
      ∑ v : Fin n → Bool,
        (if m.testBit (idx + ∑ i : Fin n, (if v i then 2 ^ (7 - n + i.val) else 0)) then 1 else 0) *
        B ^ (∑ i : Fin n, (if v i then 3 ^ (7 - n + i.val) else 0)) := by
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
      have hstr : 2 ^ (7 - (n + 1)) + 2 ^ (7 - (n + 1)) = 2 ^ (7 - n) := by
        rw [show 7 - n = (7 - (n + 1)) + 1 by omega, pow_succ]; ring
      rw [hstr, ih (by omega) idx, ih (by omega) (idx + 2 ^ (7 - (n + 1)))]
      dsimp only
      rw [powB3_eq ⟨6 - n, by omega⟩]
      have hp3 : pow3 (6 - n) = 3 ^ (6 - n) := pow3_eq_three_pow ⟨6 - n, by omega⟩
      have hB : 2 ^ (pow3 (6 - n) * W) = B ^ (3 ^ (7 - (n + 1))) := by
        rw [hp3, show 7 - (n + 1) = 6 - n by omega, mul_comm, pow_mul]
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
        have hidx : ∀ i : Fin n, 7 - (n + 1) + i.succ.val = 7 - n + i.val := fun i => by simp; omega
        simp_rw [hidx]
      · apply Finset.sum_congr rfl; intro t _
        simp only [e, Equiv.coe_fn_mk]
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, ↓reduceIte, Fin.val_zero, add_zero]
        have hidx : ∀ i : Fin n, 7 - (n + 1) + i.succ.val = 7 - n + i.val := fun i => by simp; omega
        simp_rw [hidx]
        rw [add_assoc, add_comm (3 ^ (7 - (n + 1))), pow_add, mul_assoc]
  unfold packMask
  rw [show (1 : ℕ) = 2 ^ (7 - 7) by rfl, haux 7 le_rfl 0, pack1_eq_sum]
  apply Finset.sum_congr rfl; intro u _
  have hb : 0 + ∑ i : Fin 7, (if u i then 2 ^ (7 - 7 + i.val) else 0) = bits7 u := by
    rw [zero_add, Fin.sum_univ_seven]; unfold bits7; simp
  have h3 : ∑ i : Fin 7, (if u i then 3 ^ (7 - 7 + i.val) else 0) = idx3Bool u := by
    unfold idx3Bool; apply Finset.sum_congr rfl; intro i _; cases u i <;> simp
  rw [hb, h3]; rfl

/-! ## 9. Master Pure-Kernel Soundness Theorem -/

private lemma checkTree_sound_aux :
    ∀ (tr : CertTree) (box : Box7) (fH fT : (Fin 7 → Bool) → ℕ),
      BoxInv box →
      (∀ u, fH u ≤ 2 ^ box.depth) →
      (∀ u, fT u ≤ 2 ^ box.depth) →
      checkTree tr box (pack1 fH) (pack1 fT) = true →
      ∀ (t : Fin 7 → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ {m k : ℕ} (_hmk : m = k + 1) (_hm : 0 < m) {w : ℝ} {b : I},
        IsGreatest (groupPairsValues m) w →
        min ((b : ℝ) ^ k * (eval1 fH t / (2 : ℝ) ^ box.depth))
            ((1 - (b : ℝ)) ^ k * (eval1 fT t / (2 : ℝ) ^ box.depth)) ≤ w
  | .split ax L R, box, fH, fT, hinv, hbH, hbT, hchk, t, ht, m, k, hmk, hm, w, b, hw => by
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hax7, hd28⟩, hL⟩, hR⟩
    let fax : Fin 7 := ⟨ax, hax7⟩
    have hHlt : ∀ u, fH u < Tguard := fun u =>
      lt_of_le_of_lt (hbH u) (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hd28.le) (by decide))
    have hTlt : ∀ u, fT u < Tguard := fun u =>
      lt_of_le_of_lt (hbT u) (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hd28.le) (by decide))
    by_cases hhalf : t fax ≤ 1 / 2
    · let tL := Function.update t fax (2 * t fax)
      have htL : ∀ i, tL i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
        by_cases hi : i = fax
        · subst hi; simp only [tL, Function.update_self]; constructor <;> linarith [(ht fax).1]
        · simp only [tL, Function.update_of_ne hi]; exact ht i
      rw [splitL_pack1 (k := fax) hHlt, splitL_pack1 (k := fax) hTlt] at hL
      have hbHL : ∀ u, splitLFun fax fH u ≤ 2 ^ (splitBoxL box fax.val).depth := fun u => by
        rw [splitBoxL_depth, pow_succ]; unfold splitLFun
        split_ifs <;> have := hbH u <;> have := hbH (Function.update u fax false) <;> omega
      have hbTL : ∀ u, splitLFun fax fT u ≤ 2 ^ (splitBoxL box fax.val).depth := fun u => by
        rw [splitBoxL_depth, pow_succ]; unfold splitLFun
        split_ifs <;> have := hbT u <;> have := hbT (Function.update u fax false) <;> omega
      have hrec := checkTree_sound_aux L (splitBoxL box fax.val) (splitLFun fax fH) (splitLFun fax fT)
        (splitBoxL_inv hinv fax) hbHL hbTL hL tL htL hmk hm (b := b) hw
      have hd : (2 : ℝ) ^ (splitBoxL box fax.val).depth = 2 * (2 : ℝ) ^ box.depth := by
        rw [splitBoxL_depth, pow_succ, mul_comm]
      rw [eval1_splitLFun, eval1_splitLFun, hd] at hrec
      rwa [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
           mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at hrec
    · push Not at hhalf
      let tR := Function.update t fax (2 * t fax - 1)
      have htR : ∀ i, tR i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
        by_cases hi : i = fax
        · subst hi; simp only [tR, Function.update_self]; constructor <;> linarith [(ht fax).2]
        · simp only [tR, Function.update_of_ne hi]; exact ht i
      rw [splitR_pack1 (k := fax) hHlt, splitR_pack1 (k := fax) hTlt] at hR
      have hbHR : ∀ u, splitRFun fax fH u ≤ 2 ^ (splitBoxR box fax.val).depth := fun u => by
        rw [splitBoxR_depth, pow_succ]; unfold splitRFun
        split_ifs <;> have := hbH u <;> have := hbH (Function.update u fax true) <;> omega
      have hbTR : ∀ u, splitRFun fax fT u ≤ 2 ^ (splitBoxR box fax.val).depth := fun u => by
        rw [splitBoxR_depth, pow_succ]; unfold splitRFun
        split_ifs <;> have := hbT u <;> have := hbT (Function.update u fax true) <;> omega
      have hrec := checkTree_sound_aux R (splitBoxR box fax.val) (splitRFun fax fH) (splitRFun fax fT)
        (splitBoxR_inv hinv fax) hbHR hbTR hR tR htR hmk hm (b := b) hw
      have hd : (2 : ℝ) ^ (splitBoxR box fax.val).depth = 2 * (2 : ℝ) ^ box.depth := by
        rw [splitBoxR_depth, pow_succ, mul_comm]
      rw [eval1_splitRFun, eval1_splitRFun, hd] at hrec
      rwa [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
           mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at hrec
  | .fastHT, _, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _ => by simp [checkTree] at hchk
  | .deg2HT, box, fH, fT, _, hbH, hbT, hchk, t, ht, m, k, hmk, _, w, b, hw => by
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hd28, hle_raw⟩
    rw [pack1_mul, cweights2187_eq, packVec_mul_left, packVec_mul_left] at hle_raw
    have hL_lt : ∀ i < 2187, 1000000 * conv fH fT i < Tguard := fun i _ => by
      have hc := conv_le hbH hbT i
      have hp : 2 ^ box.depth ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hd28
      have h1 : 1000000 * conv fH fT i ≤ 1000000 * (128 * (2 ^ 28 * 2 ^ 28)) :=
        Nat.mul_le_mul_left _ (le_trans hc (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hp)))
      exact lt_of_le_of_lt h1 (by decide)
    have hR_lt : ∀ i < 2187, 19329 * 4 ^ box.depth * 2 ^ ones3 i < Tguard := fun i _ => by
      have ho : ones3 i ≤ 7 := by
        unfold ones3
        calc ∑ e : Fin 7, (if digit3 i e.val = 1 then 1 else 0) ≤ ∑ _e : Fin 7, 1 :=
              Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          _ = 7 := by simp
      have hp4 : 4 ^ box.depth ≤ 4 ^ 28 := Nat.pow_le_pow_right (by decide) hd28
      have hp2 : 2 ^ ones3 i ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) ho
      have h1 : 19329 * 4 ^ box.depth * 2 ^ ones3 i ≤ 19329 * 4 ^ 28 * 2 ^ 7 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hp4) hp2
      exact lt_of_le_of_lt h1 (by decide)
    have hpt := allLe2187_sound hL_lt hR_lt hle_raw
    have hev := eval2_le_of_le ht hpt
    rw [eval2_mul_left, eval2_mul_left, eval2_conv, eval2_cweights, mul_one] at hev
    have hD : (0 : ℝ) < (2 : ℝ) ^ box.depth := by positivity
    have h4 : ((19329 * 4 ^ box.depth : ℕ) : ℝ) = 19329 * ((2 : ℝ) ^ box.depth) ^ 2 := by
      push_cast; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 box.depth, pow_mul]
    rw [h4] at hev
    push_cast at hev
    have hHT : (eval1 fH t / (2 : ℝ) ^ box.depth) * (eval1 fT t / (2 : ℝ) ^ box.depth) ≤ 19329 / 1000000 := by
      rw [div_mul_div_comm, ← sq, div_le_iff₀ (sq_pos_of_pos hD)]; linarith
    exact (mul_le_19329_lt hmk hw
      (div_nonneg (eval1_nonneg fH ht) hD.le) (div_nonneg (eval1_nonneg fT ht) hD.le) hHT).le
  | .strict wit, box, fH, fT, hinv, hbH, hbT, hchk, t, ht, m, k, hmk, hm, w, b, hw => by
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hd28, hdist⟩, hside_raw, hHT_raw⟩
    obtain ⟨fA, hfA_eq, hfA_le, hfA_ev⟩ := buildK3And_spec hinv hd28 hdist
    obtain ⟨fK, hfK_eq, hfK_le, hfK_ev⟩ := buildK3Tri_spec hinv hd28 hdist
    rw [hfA_eq] at hside_raw
    rw [hfA_eq, hfK_eq] at hHT_raw
    have hD : (0 : ℝ) < (2 : ℝ) ^ box.depth := by positivity
    have hD2 : (0 : ℝ) < ((2 : ℝ) ^ box.depth) ^ 2 := sq_pos_of_pos hD
    have hdist' := hdist
    simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hdist'
    let fa : Fin 7 := ⟨wit.a, hdist'.1.1.1.1.1.1.1.1.1⟩
    let f0 : Fin 7 := ⟨wit.x0, hdist'.1.1.1.1.1.1.1.1.2⟩
    let f1 : Fin 7 := ⟨wit.x1, hdist'.1.1.1.1.1.1.1.2⟩
    let f2 : Fin 7 := ⟨wit.x2, hdist'.1.1.1.1.1.1.2⟩
    set ya := if wit.ai then 1 - boxCoord box t fa else boxCoord box t fa
    set y0 := if wit.x0i then 1 - boxCoord box t f0 else boxCoord box t f0
    set y1 := if wit.x1i then 1 - boxCoord box t f1 else boxCoord box t f1
    set y2 := if wit.x2i then 1 - boxCoord box t f2 else boxCoord box t f2
    have hmem (i : Fin 7) (inv : Bool) : (if inv then 1 - boxCoord box t i else boxCoord box t i) ∈ Set.Icc (0 : ℝ) 1 := by
      have h := boxCoord_mem_Icc hinv ht i
      cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact h
      · exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
    have hya := hmem fa wit.ai; have hy0 := hmem f0 wit.x0i
    have hy1 := hmem f1 wit.x1i; have hy2 := hmem f2 wit.x2i
    -- Soundness of `H * T ≤ kA * kT`
    rw [pack1_mul, pack1_mul] at hHT_raw
    have hHT_L : ∀ i < 2187, conv fH fT i < Tguard := fun i _ => by
      have hp : 2 ^ box.depth ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hd28
      exact lt_of_le_of_lt (le_trans (conv_le hbH hbT i) (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hp))) (by decide)
    have hHT_R : ∀ i < 2187, conv fA fK i < Tguard := fun i _ => by
      have hp : 2 ^ box.depth ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hd28
      have hp3 : 3 * 2 ^ box.depth ≤ 3 * 2 ^ 28 := Nat.mul_le_mul_left _ hp
      exact lt_of_le_of_lt (le_trans (conv_le hfA_le hfK_le i) (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hp3))) (by decide)
    have hHT_ev := eval2_le_of_le ht (allLe2187_sound hHT_L hHT_R hHT_raw)
    rw [eval2_conv, eval2_conv, hfA_ev t, hfK_ev t] at hHT_ev
    have hHT : (eval1 fH t / (2 : ℝ) ^ box.depth) * (eval1 fT t / (2 : ℝ) ^ box.depth) ≤
        (ya * (y0 * y1 * y2)) * ((1 - ya) * triT y0 y1 y2) := by
      rw [div_mul_div_comm, ← sq, div_le_iff₀ hD2]
      have heq : (2 : ℝ) ^ box.depth * (ya * (y0 * y1 * y2)) *
          ((2 : ℝ) ^ box.depth * ((1 - ya) * triT y0 y1 y2)) =
          (ya * (y0 * y1 * y2)) * ((1 - ya) * triT y0 y1 y2) * ((2 : ℝ) ^ box.depth) ^ 2 := by ring
      linarith
    have hlt_em (g : (Fin 7 → Bool) → ℕ) (hg : ∀ u, g u ≤ 2 ^ box.depth) :
        ∀ i < 2187, embed1 g i < Tguard := fun i _ =>
      lt_of_le_of_lt (embed1_le hg i) (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hd28) (by decide))
    cases hisT : wit.isT
    · simp only [hisT, Bool.false_eq_true, ↓reduceIte] at hside_raw
      have hpt := allLe2187_sound (hlt_em fH hbH) (hlt_em fA hfA_le) hside_raw
      have hdom_raw : eval1 fH t ≤ eval1 fA t := eval1_le_of_le ht fun u => by
        have := hpt (idx3Bool u) (lt_trans (idx3Bool_lt u) (by decide))
        rwa [embed1_idx3Bool, embed1_idx3Bool] at this
      rw [hfA_ev t] at hdom_raw
      have hdomH : eval1 fH t / (2 : ℝ) ^ box.depth ≤ ya * (y0 * y1 * y2) := by
        rw [div_le_iff₀ hD]; linarith
      exact wgm_dom_floorPay_le hmk hm hw
        (div_nonneg (eval1_nonneg fH ht) hD.le) (div_nonneg (eval1_nonneg fT ht) hD.le)
        hya hy0 hy1 hy2 hdomH hHT
    · simp only [hisT, ↓reduceIte] at hside_raw
      have hpt := allLe2187_sound (hlt_em fT hbT) (hlt_em fA hfA_le) hside_raw
      have hdom_raw : eval1 fT t ≤ eval1 fA t := eval1_le_of_le ht fun u => by
        have := hpt (idx3Bool u) (lt_trans (idx3Bool_lt u) (by decide))
        rwa [embed1_idx3Bool, embed1_idx3Bool] at this
      rw [hfA_ev t] at hdom_raw
      have hdomT : eval1 fT t / (2 : ℝ) ^ box.depth ≤ ya * (y0 * y1 * y2) := by
        rw [div_le_iff₀ hD]; linarith
      let b' : I := ⟨1 - (b : ℝ), sub_nonneg.mpr b.property.2, sub_le_self _ b.property.1⟩
      have hsw := wgm_dom_floorPay_le hmk hm hw (b := b')
        (div_nonneg (eval1_nonneg fT ht) hD.le) (div_nonneg (eval1_nonneg fH ht) hD.le)
        hya hy0 hy1 hy2 hdomT (by linarith)
      have hrew : min ((b' : ℝ) ^ k * (eval1 fT t / (2 : ℝ) ^ box.depth))
          ((1 - (b' : ℝ)) ^ k * (eval1 fH t / (2 : ℝ) ^ box.depth)) =
          min ((b : ℝ) ^ k * (eval1 fH t / (2 : ℝ) ^ box.depth))
          ((1 - (b : ℝ)) ^ k * (eval1 fT t / (2 : ℝ) ^ box.depth)) := by
        dsimp only [b']; rw [show (1 : ℝ) - (1 - (b : ℝ)) = (b : ℝ) by ring, min_comm]
      rwa [hrew] at hsw
  | .secant wit, box, fH, fT, hinv, hbH, hbT, hchk, t, ht, m, k, hmk, hm, w, b, hw => by
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hd28, hdist⟩, ⟨hlo_raw, hHT_raw⟩, hSec_raw⟩
    obtain ⟨fA, hfA_eq, hfA_le, hfA_ev⟩ := buildK3And_spec hinv hd28 hdist
    obtain ⟨fK, hfK_eq, hfK_le, hfK_ev⟩ := buildK3Tri_spec hinv hd28 hdist
    rw [hfK_eq] at hlo_raw
    rw [hfA_eq, hfK_eq] at hHT_raw hSec_raw
    have hD : (0 : ℝ) < (2 : ℝ) ^ box.depth := by positivity
    have hD2 : (0 : ℝ) < ((2 : ℝ) ^ box.depth) ^ 2 := sq_pos_of_pos hD
    have hdist' := hdist
    simp only [K3Wit.distinct, Bool.and_eq_true, decide_eq_true_eq] at hdist'
    let fa : Fin 7 := ⟨wit.a, hdist'.1.1.1.1.1.1.1.1.1⟩
    let f0 : Fin 7 := ⟨wit.x0, hdist'.1.1.1.1.1.1.1.1.2⟩
    let f1 : Fin 7 := ⟨wit.x1, hdist'.1.1.1.1.1.1.1.2⟩
    let f2 : Fin 7 := ⟨wit.x2, hdist'.1.1.1.1.1.1.2⟩
    set ya := if wit.ai then 1 - boxCoord box t fa else boxCoord box t fa
    set y0 := if wit.x0i then 1 - boxCoord box t f0 else boxCoord box t f0
    set y1 := if wit.x1i then 1 - boxCoord box t f1 else boxCoord box t f1
    set y2 := if wit.x2i then 1 - boxCoord box t f2 else boxCoord box t f2
    have hmem (i : Fin 7) (inv : Bool) : (if inv then 1 - boxCoord box t i else boxCoord box t i) ∈ Set.Icc (0 : ℝ) 1 := by
      have h := boxCoord_mem_Icc hinv ht i
      cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact h
      · exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
    have hya := hmem fa wit.ai; have hy0 := hmem f0 wit.x0i
    have hy1 := hmem f1 wit.x1i; have hy2 := hmem f2 wit.x2i
    have hp : 2 ^ box.depth ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hd28
    have hp3 : 3 * 2 ^ box.depth ≤ 3 * 2 ^ 28 := Nat.mul_le_mul_left _ hp
    -- Soundness of `H * T ≤ kA * kT`
    rw [pack1_mul, pack1_mul] at hHT_raw
    have hHT_L : ∀ i < 2187, conv fH fT i < Tguard := fun i _ =>
      lt_of_le_of_lt (le_trans (conv_le hbH hbT i) (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hp))) (by decide)
    have hHT_R : ∀ i < 2187, conv fA fK i < Tguard := fun i _ =>
      lt_of_le_of_lt (le_trans (conv_le hfA_le hfK_le i) (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hp3))) (by decide)
    have hHT_ev := eval2_le_of_le ht (allLe2187_sound hHT_L hHT_R hHT_raw)
    rw [eval2_conv, eval2_conv, hfA_ev t, hfK_ev t] at hHT_ev
    have hHT : (eval1 fH t / (2 : ℝ) ^ box.depth) * (eval1 fT t / (2 : ℝ) ^ box.depth) ≤
        (ya * (y0 * y1 * y2)) * ((1 - ya) * triT y0 y1 y2) := by
      rw [div_mul_div_comm, ← sq, div_le_iff₀ hD2]
      have heq : (2 : ℝ) ^ box.depth * (ya * (y0 * y1 * y2)) *
          ((2 : ℝ) ^ box.depth * ((1 - ya) * triT y0 y1 y2)) =
          (ya * (y0 * y1 * y2)) * ((1 - ya) * triT y0 y1 y2) * ((2 : ℝ) ^ box.depth) ^ 2 := by ring
      linarith
    have hK_lt : ∀ i < 2187, embed1 fK i < Tguard := fun i _ =>
      lt_of_le_of_lt (embed1_le hfK_le i) (lt_of_le_of_lt hp3 (by decide))
    have h2_lt (g : (Fin 7 → Bool) → ℕ) (hg : ∀ u, g u ≤ 2 ^ box.depth) :
        ∀ i < 2187, embed1 (fun u => 2 * g u) i < Tguard := fun i _ =>
      lt_of_le_of_lt (embed1_le (fun u => Nat.mul_le_mul_left 2 (hg u)) i)
        (lt_of_le_of_lt (Nat.mul_le_mul_left 2 hp) (by decide))
    have h16_L : ∀ i < 2187, 16 * conv fH fT i < Tguard := fun i _ =>
      lt_of_le_of_lt (Nat.mul_le_mul_left 16 (le_trans (conv_le hbH hbT i) (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hp)))) (by decide)
    cases hisT : wit.isT
    · simp only [hisT, Bool.false_eq_true, ↓reduceIte] at hlo_raw hSec_raw
      rw [pack1_mul_left] at hlo_raw
      have hlo_ev : eval1 fK t ≤ eval1 (fun u => 2 * fT u) t := eval1_le_of_le ht fun u => by
        have := allLe2187_sound hK_lt (h2_lt fT hbT) hlo_raw (idx3Bool u) (lt_trans (idx3Bool_lt u) (by decide))
        rwa [embed1_idx3Bool, embed1_idx3Bool] at this
      rw [hfK_ev t, eval1_mul_left] at hlo_ev
      have hlo' : (1 - ya) * triT y0 y1 y2 ≤ 2 * (eval1 fT t / (2 : ℝ) ^ box.depth) := by
        rw [← mul_div_assoc, le_div_iff₀ hD]; push_cast at hlo_ev; linarith
      rw [pack1_mul_left 15 fK, pack1_add, pack1_mul, pack1_mul, packVec_mul_left] at hSec_raw
      have hSec_R : ∀ i < 2187, conv fA (fun u => 15 * fK u + fT u) i < Tguard := fun i _ => by
        have hcomb : ∀ u, 15 * fK u + fT u ≤ 46 * 2 ^ box.depth := fun u => by
          have := hfK_le u; have := hbT u; omega
        exact lt_of_le_of_lt (le_trans (conv_le hfA_le hcomb i)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp (Nat.mul_le_mul_left 46 hp)))) (by decide)
      have hSec_ev := eval2_le_of_le ht (allLe2187_sound h16_L hSec_R hSec_raw)
      rw [eval2_mul_left, eval2_conv, eval2_conv, eval1_add, eval1_mul_left, hfA_ev t, hfK_ev t] at hSec_ev
      push_cast at hSec_ev
      have hsec' : 16 * ((eval1 fH t / (2 : ℝ) ^ box.depth) * (eval1 fT t / (2 : ℝ) ^ box.depth)) ≤
          (ya * (y0 * y1 * y2)) * (15 * ((1 - ya) * triT y0 y1 y2) + eval1 fT t / (2 : ℝ) ^ box.depth) := by
        have hmul : 16 * ((eval1 fH t / (2 : ℝ) ^ box.depth) * (eval1 fT t / (2 : ℝ) ^ box.depth)) *
            ((2 : ℝ) ^ box.depth) ^ 2 = 16 * (eval1 fH t * eval1 fT t) := by
          field_simp [hD.ne']
        have hrhs : (ya * (y0 * y1 * y2)) * (15 * ((1 - ya) * triT y0 y1 y2) + eval1 fT t / (2 : ℝ) ^ box.depth) *
            ((2 : ℝ) ^ box.depth) ^ 2 =
            (2 : ℝ) ^ box.depth * (ya * (y0 * y1 * y2)) *
              (15 * ((2 : ℝ) ^ box.depth * ((1 - ya) * triT y0 y1 y2)) + eval1 fT t) := by
          field_simp [hD.ne']
        exact le_of_mul_le_mul_right (by rw [hmul, hrhs]; exact hSec_ev) hD2
      exact wgm_secant_floorPay_le hmk hm hw
        (div_nonneg (eval1_nonneg fH ht) hD.le) (div_nonneg (eval1_nonneg fT ht) hD.le)
        hya hy0 hy1 hy2 hlo' hHT hsec'
    · simp only [hisT, ↓reduceIte] at hlo_raw hSec_raw
      rw [pack1_mul_left] at hlo_raw
      have hlo_ev : eval1 fK t ≤ eval1 (fun u => 2 * fH u) t := eval1_le_of_le ht fun u => by
        have := allLe2187_sound hK_lt (h2_lt fH hbH) hlo_raw (idx3Bool u) (lt_trans (idx3Bool_lt u) (by decide))
        rwa [embed1_idx3Bool, embed1_idx3Bool] at this
      rw [hfK_ev t, eval1_mul_left] at hlo_ev
      have hlo' : (1 - ya) * triT y0 y1 y2 ≤ 2 * (eval1 fH t / (2 : ℝ) ^ box.depth) := by
        rw [← mul_div_assoc, le_div_iff₀ hD]; push_cast at hlo_ev; linarith
      rw [pack1_mul_left 15 fK, pack1_add, pack1_mul, pack1_mul, packVec_mul_left] at hSec_raw
      have hSec_R : ∀ i < 2187, conv fA (fun u => 15 * fK u + fH u) i < Tguard := fun i _ => by
        have hcomb : ∀ u, 15 * fK u + fH u ≤ 46 * 2 ^ box.depth := fun u => by
          have := hfK_le u; have := hbH u; omega
        exact lt_of_le_of_lt (le_trans (conv_le hfA_le hcomb i)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp (Nat.mul_le_mul_left 46 hp)))) (by decide)
      have hSec_ev := eval2_le_of_le ht (allLe2187_sound h16_L hSec_R hSec_raw)
      rw [eval2_mul_left, eval2_conv, eval2_conv, eval1_add, eval1_mul_left, hfA_ev t, hfK_ev t] at hSec_ev
      push_cast at hSec_ev
      have hsec' : 16 * ((eval1 fH t / (2 : ℝ) ^ box.depth) * (eval1 fT t / (2 : ℝ) ^ box.depth)) ≤
          (ya * (y0 * y1 * y2)) * (15 * ((1 - ya) * triT y0 y1 y2) + eval1 fH t / (2 : ℝ) ^ box.depth) := by
        have hmul : 16 * ((eval1 fH t / (2 : ℝ) ^ box.depth) * (eval1 fT t / (2 : ℝ) ^ box.depth)) *
            ((2 : ℝ) ^ box.depth) ^ 2 = 16 * (eval1 fH t * eval1 fT t) := by
          field_simp [hD.ne']
        have hrhs : (ya * (y0 * y1 * y2)) * (15 * ((1 - ya) * triT y0 y1 y2) + eval1 fH t / (2 : ℝ) ^ box.depth) *
            ((2 : ℝ) ^ box.depth) ^ 2 =
            (2 : ℝ) ^ box.depth * (ya * (y0 * y1 * y2)) *
              (15 * ((2 : ℝ) ^ box.depth * ((1 - ya) * triT y0 y1 y2)) + eval1 fH t) := by
          field_simp [hD.ne']
        exact le_of_mul_le_mul_right (by rw [hmul, hrhs]; exact hSec_ev) hD2
      exact wgm_secant_floorPay_le_swap hmk hm hw
        (div_nonneg (eval1_nonneg fH ht) hD.le) (div_nonneg (eval1_nonneg fT ht) hD.le)
        hya hy0 hy1 hy2 hlo' hHT hsec'

/-- **Master Pure-Kernel Soundness Theorem** for the Kronecker Base-3 SWAR Engine:
if `checkTree tr rootBox (packMask mH) (packMask mT) = true`, then for ALL `p ∈ [0, 1]^7`,
ALL `m = k + 1 ≥ 1`, and ALL `b ∈ [0, 1]`,
`min (b^k * evalMask mH p) ((1 - b)^k * evalMask mT p) ≤ w_m`. -/
theorem checkTree_sound (tr : CertTree) (mH mT : ℕ)
    (hchk : checkTree tr rootBox (packMask mH) (packMask mT) = true)
    (p : Fin 7 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {m k : ℕ} (hmk : m = k + 1) (hm : 0 < m) {w : ℝ} {b : I}
    (hw : IsGreatest (groupPairsValues m) w) :
    min ((b : ℝ) ^ k * evalMask mH p) ((1 - (b : ℝ)) ^ k * evalMask mT p) ≤ w := by
  rw [packMask_eq_pack1, packMask_eq_pack1] at hchk
  have hbH : ∀ u, maskFun mH u ≤ 2 ^ rootBox.depth := fun u => by
    unfold maskFun rootBox; split_ifs <;> decide
  have hbT : ∀ u, maskFun mT u ≤ 2 ^ rootBox.depth := fun u => by
    unfold maskFun rootBox; split_ifs <;> decide
  have h := checkTree_sound_aux tr rootBox (maskFun mH) (maskFun mT)
    rootBox_inv hbH hbT hchk p hp hmk hm (b := b) hw
  simpa [rootBox, eval1_maskFun] using h

end Theory

end OMA.S_matching_pennies_pairwise_shared_dice.SevenEdgeKron
