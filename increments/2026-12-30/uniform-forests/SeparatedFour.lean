import ThreeTermMain

/-!
# Titov #1032 / Schubr Theorem 2 in Lean 4: Four-terminal partition algebra & composition

Formalizes D. Titov's exact 4-terminal partition algebra (`physics-commons#1068`, §§1–3)
and couples it with our verified real-stability 3-terminal theorem `threeTerminal_linear`
to prove `Δ = S(E₁₂ P) S(E₃₄ P) - S(P) S(R₀ P) ≥ 0` for any finite parallel mixture of:
1. pieces touching at most 3 of the 4 terminals `{0, 1, 2, 3}` (all 4 triples, 2-terminal
   edges, and 0/1-terminal pieces),
2. private-vertex joins of a `(0, 1, h)`-network and a `(2, 3, h)`-network (with `h`
   private to the piece).

Prepared by Liuning Peng (@Magicalliuning) with Antigravity.
Method follows D. Titov (physics-commons #1068, §§1–3) and S. Schubr (Zenodo 25646400).
-/

namespace ForestStability

/-- The 15-dimensional commutative nilpotent-augmented partition algebra on 4 terminals
    `{0, 1, 2, 3}` (written `1, 2, 3, 4` in field names to match Titov §1):
    - rank 0: `c1` (`1|2|3|4`)
    - rank 1: `e12, e34, e13, e14, e23, e24`
    - rank 2 (triples, indexed by missing terminal): `t1, t2, t3, t4`
    - rank 2 (two-pairs): `r0` (`12|34`), `rp` (`13|24`), `rm` (`14|23`)
    - rank 3: `u` (`1234`). -/
@[ext]
structure Part4 where
  c1  : ℝ := 0
  e12 : ℝ := 0
  e34 : ℝ := 0
  e13 : ℝ := 0
  e14 : ℝ := 0
  e23 : ℝ := 0
  e24 : ℝ := 0
  t1  : ℝ := 0
  t2  : ℝ := 0
  t3  : ℝ := 0
  t4  : ℝ := 0
  r0  : ℝ := 0
  rp  : ℝ := 0
  rm  : ℝ := 0
  u   : ℝ := 0

namespace Part4

noncomputable section

def zero : Part4 := {}
def one  : Part4 := { c1 := 1 }
def E12  : Part4 := { e12 := 1 }
def E34  : Part4 := { e34 := 1 }
def R0   : Part4 := { r0 := 1 }

def add (a b : Part4) : Part4 where
  c1  := a.c1  + b.c1
  e12 := a.e12 + b.e12
  e34 := a.e34 + b.e34
  e13 := a.e13 + b.e13
  e14 := a.e14 + b.e14
  e23 := a.e23 + b.e23
  e24 := a.e24 + b.e24
  t1  := a.t1  + b.t1
  t2  := a.t2  + b.t2
  t3  := a.t3  + b.t3
  t4  := a.t4  + b.t4
  r0  := a.r0  + b.r0
  rp  := a.rp  + b.rp
  rm  := a.rm  + b.rm
  u   := a.u   + b.u

def sub (a b : Part4) : Part4 where
  c1  := a.c1  - b.c1
  e12 := a.e12 - b.e12
  e34 := a.e34 - b.e34
  e13 := a.e13 - b.e13
  e14 := a.e14 - b.e14
  e23 := a.e23 - b.e23
  e24 := a.e24 - b.e24
  t1  := a.t1  - b.t1
  t2  := a.t2  - b.t2
  t3  := a.t3  - b.t3
  t4  := a.t4  - b.t4
  r0  := a.r0  - b.r0
  rp  := a.rp  - b.rp
  rm  := a.rm  - b.rm
  u   := a.u   - b.u

def smul (s : ℝ) (a : Part4) : Part4 where
  c1  := s * a.c1
  e12 := s * a.e12
  e34 := s * a.e34
  e13 := s * a.e13
  e14 := s * a.e14
  e23 := s * a.e23
  e24 := s * a.e24
  t1  := s * a.t1
  t2  := s * a.t2
  t3  := s * a.t3
  t4  := s * a.t4
  r0  := s * a.r0
  rp  := s * a.rp
  rm  := s * a.rm
  u   := s * a.u

/-- Rank-additive forest-gluing multiplication on `Part4`:
    two partitions multiply to their join if ranks add, else `0`. -/
def mul (a b : Part4) : Part4 where
  c1  := a.c1 * b.c1
  e12 := a.c1 * b.e12 + a.e12 * b.c1
  e34 := a.c1 * b.e34 + a.e34 * b.c1
  e13 := a.c1 * b.e13 + a.e13 * b.c1
  e14 := a.c1 * b.e14 + a.e14 * b.c1
  e23 := a.c1 * b.e23 + a.e23 * b.c1
  e24 := a.c1 * b.e24 + a.e24 * b.c1
  t1  := a.c1 * b.t1 + a.t1 * b.c1 +
         a.e23 * b.e24 + a.e24 * b.e23 +
         a.e23 * b.e34 + a.e34 * b.e23 +
         a.e24 * b.e34 + a.e34 * b.e24
  t2  := a.c1 * b.t2 + a.t2 * b.c1 +
         a.e13 * b.e14 + a.e14 * b.e13 +
         a.e13 * b.e34 + a.e34 * b.e13 +
         a.e14 * b.e34 + a.e34 * b.e14
  t3  := a.c1 * b.t3 + a.t3 * b.c1 +
         a.e12 * b.e14 + a.e14 * b.e12 +
         a.e12 * b.e24 + a.e24 * b.e12 +
         a.e14 * b.e24 + a.e24 * b.e14
  t4  := a.c1 * b.t4 + a.t4 * b.c1 +
         a.e12 * b.e13 + a.e13 * b.e12 +
         a.e12 * b.e23 + a.e23 * b.e12 +
         a.e13 * b.e23 + a.e23 * b.e13
  r0  := a.c1 * b.r0 + a.r0 * b.c1 + a.e12 * b.e34 + a.e34 * b.e12
  rp  := a.c1 * b.rp + a.rp * b.c1 + a.e13 * b.e24 + a.e24 * b.e13
  rm  := a.c1 * b.rm + a.rm * b.c1 + a.e14 * b.e23 + a.e23 * b.e14
  u   := a.c1 * b.u + a.u * b.c1 +
         a.e12 * (b.t1 + b.t2 + b.rp + b.rm) + (a.t1 + a.t2 + a.rp + a.rm) * b.e12 +
         a.e34 * (b.t3 + b.t4 + b.rp + b.rm) + (a.t3 + a.t4 + a.rp + a.rm) * b.e34 +
         a.e13 * (b.t1 + b.t3 + b.r0 + b.rm) + (a.t1 + a.t3 + a.r0 + a.rm) * b.e13 +
         a.e14 * (b.t1 + b.t4 + b.r0 + b.rp) + (a.t1 + a.t4 + a.r0 + a.rp) * b.e14 +
         a.e23 * (b.t2 + b.t3 + b.r0 + b.rp) + (a.t2 + a.t3 + a.r0 + a.rp) * b.e23 +
         a.e24 * (b.t2 + b.t4 + b.r0 + b.rm) + (a.t2 + a.t4 + a.r0 + a.rm) * b.e24

def S (a : Part4) : ℝ :=
  a.c1 + a.e12 + a.e34 + a.e13 + a.e14 + a.e23 + a.e24 +
  a.t1 + a.t2 + a.t3 + a.t4 + a.r0 + a.rp + a.rm + a.u

/-- Negative-correlation functional: `S(E₁₂ P) S(E₃₄ P) - S(P) S(R₀ P)`. -/
def Delta (p : Part4) : ℝ :=
  S (mul E12 p) * S (mul E34 p) - S p * S (mul R0 p)

lemma mul_comm (a b : Part4) : mul a b = mul b a := by
  ext <;> dsimp [mul] <;> ring

lemma one_mul (a : Part4) : mul one a = a := by
  ext <;> dsimp [mul, one] <;> ring

lemma mul_one (a : Part4) : mul a one = a := by
  rw [mul_comm, one_mul]

/-- Truncated exponential on the nilpotent augmentation ideal (`L.c1 = 0`). -/
def expA (L : Part4) : Part4 :=
  add (add one L) (add (smul (1 / 2) (mul L L)) (smul (1 / 6) (mul (mul L L) L)))

/-- Truncated logarithm on normalized elements (`P.c1 = 1`). -/
def logA (P : Part4) : Part4 :=
  let N := sub P one
  add (add N (smul (-1 / 2) (mul N N))) (smul (1 / 3) (mul (mul N N) N))

lemma expA_zero : expA zero = one := by
  ext <;> dsimp [expA, zero, add, smul, mul, one] <;> ring

/-- Componentwise finite sum in `Part4`. -/
def sumA {ι : Type*} (s : Finset ι) (L : ι → Part4) : Part4 where
  c1  := ∑ i ∈ s, (L i).c1
  e12 := ∑ i ∈ s, (L i).e12
  e34 := ∑ i ∈ s, (L i).e34
  e13 := ∑ i ∈ s, (L i).e13
  e14 := ∑ i ∈ s, (L i).e14
  e23 := ∑ i ∈ s, (L i).e23
  e24 := ∑ i ∈ s, (L i).e24
  t1  := ∑ i ∈ s, (L i).t1
  t2  := ∑ i ∈ s, (L i).t2
  t3  := ∑ i ∈ s, (L i).t3
  t4  := ∑ i ∈ s, (L i).t4
  r0  := ∑ i ∈ s, (L i).r0
  rp  := ∑ i ∈ s, (L i).rp
  rm  := ∑ i ∈ s, (L i).rm
  u   := ∑ i ∈ s, (L i).u

private lemma add_comm_P4 (a b : Part4) : add a b = add b a := by
  ext <;> dsimp [add] <;> ring

private lemma add_assoc_P4 (a b c : Part4) : add (add a b) c = add a (add b c) := by
  ext <;> dsimp [add] <;> ring

private lemma add_zero_P4 (a : Part4) : add a zero = a := by
  ext <;> dsimp [add, zero] <;> ring

private lemma zero_add_P4 (a : Part4) : add zero a = a := by
  ext <;> dsimp [add, zero] <;> ring

private lemma mul_zero_P4 (a : Part4) : mul a zero = zero := by
  ext <;> dsimp [mul, zero] <;> ring

private lemma zero_mul_P4 (a : Part4) : mul zero a = zero := by
  rw [mul_comm, mul_zero_P4]

private lemma mul_add_P4 (a b c : Part4) : mul a (add b c) = add (mul a b) (mul a c) := by
  ext <;> dsimp [mul, add] <;> ring

private lemma add_mul_P4 (a b c : Part4) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, mul_add_P4, mul_comm c a, mul_comm c b]

private lemma mul_smul_P4 (s : ℝ) (a b : Part4) : mul a (smul s b) = smul s (mul a b) := by
  ext <;> dsimp [mul, smul] <;> ring

private lemma smul_mul_P4 (s : ℝ) (a b : Part4) : mul (smul s a) b = smul s (mul a b) := by
  rw [mul_comm, mul_smul_P4, mul_comm b a]

private lemma smul_add_P4 (s : ℝ) (a b : Part4) : smul s (add a b) = add (smul s a) (smul s b) := by
  ext <;> dsimp [smul, add] <;> ring

private lemma add_smul_P4 (s t : ℝ) (a : Part4) : add (smul s a) (smul t a) = smul (s + t) a := by
  ext <;> dsimp [smul, add] <;> ring

private lemma smul_smul_P4 (s t : ℝ) (a : Part4) : smul s (smul t a) = smul (s * t) a := by
  ext <;> dsimp [smul] <;> ring

private lemma smul_zero_P4 (s : ℝ) : smul s zero = zero := by
  ext <;> dsimp [smul, zero] <;> ring

private lemma smul_one_P4 (a : Part4) : smul 1 a = a := by
  ext <;> dsimp [smul] <;> ring

private lemma smul_neg_zero (a : Part4) : add a (smul (-1) a) = zero := by
  ext <;> dsimp [add, smul, zero] <;> ring

/-- Ideal predicates for rank `≥ 2` and rank `≥ 3` nilpotency proofs. -/
private def rk2 (a : Part4) : Prop :=
  a.c1 = 0 ∧ a.e12 = 0 ∧ a.e34 = 0 ∧ a.e13 = 0 ∧ a.e14 = 0 ∧ a.e23 = 0 ∧ a.e24 = 0

private def rk3 (a : Part4) : Prop :=
  rk2 a ∧ a.t1 = 0 ∧ a.t2 = 0 ∧ a.t3 = 0 ∧ a.t4 = 0 ∧ a.r0 = 0 ∧ a.rp = 0 ∧ a.rm = 0

private lemma mul_rk2 {a b : Part4} (ha : a.c1 = 0) (hb : b.c1 = 0) : rk2 (mul a b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [mul] <;> simp [ha, hb]

private lemma mul_rk3 {a b : Part4} (ha : a.c1 = 0) (hb : rk2 b) : rk3 (mul a b) := by
  rcases hb with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp [mul] <;> simp [ha, h0, h1, h2, h3, h4, h5, h6]

private lemma mul_rk4_zero {a b : Part4} (ha : a.c1 = 0) (hb : rk3 b) : mul a b = zero := by
  rcases hb with ⟨⟨h0, h1, h2, h3, h4, h5, h6⟩, h7, h8, h9, h10, h11, h12, h13⟩
  ext <;> dsimp [mul, zero] <;> simp [ha, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private lemma mul_rk2_rk2 {a b : Part4} (ha : rk2 a) (hb : rk2 b) : mul a b = zero := by
  rcases ha with ⟨a0, a1, a2, a3, a4, a5, a6⟩
  rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6⟩
  ext <;> dsimp [mul, zero] <;> simp [a0, a1, a2, a3, a4, a5, a6, b0, b1, b2, b3, b4, b5, b6]

private def p1Part (a : Part4) : Part4 :=
  { e12 := a.e12, e34 := a.e34, e13 := a.e13, e14 := a.e14, e23 := a.e23, e24 := a.e24 }

private def p2Part (a : Part4) : Part4 :=
  { t1 := a.t1, t2 := a.t2, t3 := a.t3, t4 := a.t4, r0 := a.r0, rp := a.rp, rm := a.rm, u := a.u }

private lemma mul_assoc_111 (a b c : Part4) :
    mul (mul (p1Part a) (p1Part b)) (p1Part c) = mul (p1Part a) (mul (p1Part b) (p1Part c)) := by
  ext <;> dsimp [mul, p1Part] <;> ring

private lemma mul_assoc_rk2_l {x y z : Part4} (hx : rk2 x) (hy : y.c1 = 0) (hz : z.c1 = 0) :
    mul (mul x y) z = mul x (mul y z) := by
  have h1 : mul (mul x y) z = zero := by
    rw [mul_comm (mul x y) z]; exact mul_rk4_zero hz (by rw [mul_comm]; exact mul_rk3 hy hx)
  have h2 : mul x (mul y z) = zero := mul_rk2_rk2 hx (mul_rk2 hy hz)
  rw [h1, h2]

private lemma mul_assoc_rk2_m {x y z : Part4} (hx : x.c1 = 0) (hy : rk2 y) (hz : z.c1 = 0) :
    mul (mul x y) z = mul x (mul y z) := by
  have h1 : mul (mul x y) z = zero := by
    rw [mul_comm (mul x y) z]; exact mul_rk4_zero hz (mul_rk3 hx hy)
  have h2 : mul x (mul y z) = zero := mul_rk4_zero hx (by rw [mul_comm]; exact mul_rk3 hz hy)
  rw [h1, h2]

private lemma mul_assoc_rk2_r {x y z : Part4} (hx : x.c1 = 0) (hy : y.c1 = 0) (hz : rk2 z) :
    mul (mul x y) z = mul x (mul y z) := by
  have h1 : mul (mul x y) z = zero := mul_rk2_rk2 (mul_rk2 hx hy) hz
  have h2 : mul x (mul y z) = zero := mul_rk4_zero hx (mul_rk3 hy hz)
  rw [h1, h2]

lemma mul_assoc (a b c : Part4) : mul (mul a b) c = mul a (mul b c) := by
  have h0l (s : ℝ) (y z : Part4) : mul (mul (smul s one) y) z = mul (smul s one) (mul y z) := by
    rw [smul_mul_P4, one_mul, smul_mul_P4, smul_mul_P4, one_mul]
  have h0m (s : ℝ) (x z : Part4) : mul (mul x (smul s one)) z = mul x (mul (smul s one) z) := by
    rw [mul_smul_P4, mul_one, smul_mul_P4, smul_mul_P4, one_mul, mul_smul_P4]
  have h0r (s : ℝ) (x y : Part4) : mul (mul x y) (smul s one) = mul x (mul y (smul s one)) := by
    rw [mul_smul_P4, mul_one, mul_smul_P4, mul_one, mul_smul_P4]
  have htail : mul (mul (add (p1Part a) (p2Part a)) (add (p1Part b) (p2Part b))) (add (p1Part c) (p2Part c)) =
      mul (add (p1Part a) (p2Part a)) (mul (add (p1Part b) (p2Part b)) (add (p1Part c) (p2Part c))) := by
    have h1a : (p1Part a).c1 = 0 := rfl
    have h1b : (p1Part b).c1 = 0 := rfl
    have h1c : (p1Part c).c1 = 0 := rfl
    have h2a : rk2 (p2Part a) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have h2b : rk2 (p2Part b) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have h2c : rk2 (p2Part c) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [add_mul_P4, mul_add_P4]
    rw [mul_assoc_111,
        mul_assoc_rk2_r h1a h1b h2c, mul_assoc_rk2_m h1a h2b h1c, mul_assoc_rk2_m h1a h2b h2c.1,
        mul_assoc_rk2_l h2a h1b h1c, mul_assoc_rk2_l h2a h1b h2c.1,
        mul_assoc_rk2_l h2a h2b.1 h1c, mul_assoc_rk2_l h2a h2b.1 h2c.1]
  have ha : a = add (smul a.c1 one) (add (p1Part a) (p2Part a)) := by
    ext <;> dsimp [p1Part, p2Part, add, smul, one] <;> ring
  have hb : b = add (smul b.c1 one) (add (p1Part b) (p2Part b)) := by
    ext <;> dsimp [p1Part, p2Part, add, smul, one] <;> ring
  have hc : c = add (smul c.c1 one) (add (p1Part c) (p2Part c)) := by
    ext <;> dsimp [p1Part, p2Part, add, smul, one] <;> ring
  have hcombine (x1 x2 y1 y2 z1 z2 : Part4)
      (h111 : mul (mul x1 y1) z1 = mul x1 (mul y1 z1))
      (h112 : mul (mul x1 y1) z2 = mul x1 (mul y1 z2))
      (h121 : mul (mul x1 y2) z1 = mul x1 (mul y2 z1))
      (h122 : mul (mul x1 y2) z2 = mul x1 (mul y2 z2))
      (h211 : mul (mul x2 y1) z1 = mul x2 (mul y1 z1))
      (h212 : mul (mul x2 y1) z2 = mul x2 (mul y1 z2))
      (h221 : mul (mul x2 y2) z1 = mul x2 (mul y2 z1))
      (h222 : mul (mul x2 y2) z2 = mul x2 (mul y2 z2)) :
      mul (mul (add x1 x2) (add y1 y2)) (add z1 z2) =
        mul (add x1 x2) (mul (add y1 y2) (add z1 z2)) := by
    simp only [add_mul_P4, mul_add_P4, h111, h112, h121, h122, h211, h212, h221, h222]
  conv_lhs => rw [ha, hb, hc]
  conv_rhs => rw [ha, hb, hc]
  exact hcombine _ _ _ _ _ _ (h0l _ _ _) (h0l _ _ _) (h0l _ _ _) (h0l _ _ _)
    (h0m _ _ _) (h0m _ _ _) (h0r _ _ _) htail

private lemma mul4_eq_zero {a b c d : Part4} (ha : a.c1 = 0) (hb : b.c1 = 0)
    (hc : c.c1 = 0) (hd : d.c1 = 0) : mul (mul (mul a b) c) d = zero := by
  rw [mul_comm _ d]
  refine mul_rk4_zero hd ?_
  rw [mul_comm _ c]
  exact mul_rk3 hc (mul_rk2 ha hb)

private lemma mul_c1_zero_l {a b : Part4} (ha : a.c1 = 0) : (mul a b).c1 = 0 := by
  dsimp [mul]; simp [ha]

private lemma add_c1_zero {a b : Part4} (ha : a.c1 = 0) (hb : b.c1 = 0) : (add a b).c1 = 0 := by
  dsimp [add]; simp [ha, hb]

private lemma smul_c1_zero (s : ℝ) {a : Part4} (ha : a.c1 = 0) : (smul s a).c1 = 0 := by
  dsimp [smul]; simp [ha]

lemma expA_add {a b : Part4} (ha : a.c1 = 0) (hb : b.c1 = 0) :
    expA (add a b) = mul (expA a) (expA b) := by
  have hsq : mul (add a b) (add a b) = add (add (mul a a) (smul 2 (mul a b))) (mul b b) := by
    simp only [add_mul_P4, mul_add_P4, mul_comm b a]
    ext <;> dsimp [add, smul] <;> ring
  have hcb : mul (mul (add a b) (add a b)) (add a b) =
      add (add (mul (mul a a) a) (smul 3 (mul (mul a a) b)))
          (add (smul 3 (mul (mul a b) b)) (mul (mul b b) b)) := by
    rw [hsq]
    simp only [add_mul_P4, mul_add_P4, smul_mul_P4, mul_assoc, mul_comm b a]
    have hc1 : mul a (mul a b) = mul (mul a a) b := (mul_assoc a a b).symm
    have hc2 : mul b (mul a b) = mul (mul a b) b := mul_comm b _
    have hc3 : mul b (mul a a) = mul (mul a a) b := mul_comm b _
    have hc4 : mul a (mul b b) = mul (mul a b) b := (mul_assoc a b b).symm
    ext <;> dsimp [add, smul] <;> simp only [hc1, hc2, hc3, hc4] <;> ring
  have h0 (x y : Part4) (hx : x.c1 = 0) (hy : y.c1 = 0) :
      mul (mul (mul a x) y) b = zero := mul4_eq_zero ha hx hy hb
  -- Expand RHS directly using distributivity & kill all degree ≥ 4 terms with `mul4_eq_zero`!
  have hr : mul (expA a) (expA b) =
      add (add (add one (add a b))
               (add (smul (1 / 2) (mul a a)) (add (mul a b) (smul (1 / 2) (mul b b)))))
          (add (smul (1 / 6) (mul (mul a a) a))
               (add (smul (1 / 2) (mul (mul a a) b))
                    (add (smul (1 / 2) (mul (mul a b) b)) (smul (1 / 6) (mul (mul b b) b))))) := by
    have ha2 : (mul a a).c1 = 0 := mul_c1_zero_l ha
    have hb2 : (mul b b).c1 = 0 := mul_c1_zero_l hb
    have hkill_a2b2 : mul (mul a a) (mul b b) = zero := by
      rw [← mul_assoc]; exact mul4_eq_zero ha ha hb hb
    have hkill_a3b : mul (mul (mul a a) a) b = zero := mul4_eq_zero ha ha ha hb
    have hkill_a3b2 : mul (mul (mul a a) a) (mul b b) = zero :=
      mul4_eq_zero ha ha ha hb2
    have hkill_a3b3 : mul (mul (mul a a) a) (mul (mul b b) b) = zero :=
      mul4_eq_zero ha ha ha (mul_c1_zero_l hb2)
    have hkill_a2b3 : mul (mul a a) (mul (mul b b) b) = zero := by
      rw [← mul_assoc]; exact mul4_eq_zero ha ha hb2 hb
    have hkill_ab3 : mul a (mul (mul b b) b) = zero := by
      rw [mul_comm, mul4_eq_zero hb hb hb ha]
    have hkill_ab2 : mul (mul a b) b = mul a (mul b b) := mul_assoc a b b
    have hkill_a2b : mul (mul a a) b = mul a (mul a b) := mul_assoc a a b
    dsimp [expA]
    simp only [add_mul_P4, mul_add_P4, smul_mul_P4, mul_smul_P4, one_mul, mul_one,
      hkill_a2b2, hkill_a3b, hkill_a3b2, hkill_a3b3, hkill_a2b3, hkill_ab3,
      smul_zero_P4, add_zero_P4, zero_add_P4, smul_smul_P4, mul_comm (mul b b) a,
      mul_comm b (mul a a), mul_comm b a]
    ext <;> dsimp [add, smul] <;> simp only [hkill_ab2, hkill_a2b] <;> ring
  rw [hr]; dsimp [expA]; rw [hcb, hsq]
  ext <;> dsimp [add, smul] <;> ring

lemma expA_logA {P : Part4} (hP : P.c1 = 1) : expA (logA P) = P := by
  set x := sub P one
  have hx : x.c1 = 0 := by dsimp [x, sub, one]; linarith
  have hP_eq : P = add one x := by ext <;> dsimp [x, add, sub, one] <;> ring
  set x2 := mul x x
  set x3 := mul x2 x
  have hx2 : x2.c1 = 0 := mul_c1_zero_l hx
  have hx3 : x3.c1 = 0 := mul_c1_zero_l hx2
  have hx4 : mul x3 x = zero := mul4_eq_zero hx hx hx hx
  have hx22 : mul x2 x2 = zero := by dsimp [x2]; rw [← mul_assoc]; exact hx4
  have hx23 : mul x2 x3 = zero := by rw [← mul_assoc, hx22, zero_mul_P4]
  have hx32 : mul x3 x2 = zero := by rw [mul_comm, hx23]
  have hx33 : mul x3 x3 = zero := by dsimp [x3]; rw [← mul_assoc, hx32, zero_mul_P4]
  have hx_x2 : mul x x2 = x3 := by dsimp [x3, x2]; rw [mul_comm x (mul x x)]
  have hx_x3 : mul x x3 = zero := by rw [mul_comm, hx4]
  have hx2_x : mul x2 x = x3 := rfl
  have hL : logA P = add (add x (smul (-1 / 2) x2)) (smul (1 / 3) x3) := rfl
  have hL2 : mul (logA P) (logA P) = add x2 (smul (-1) x3) := by
    rw [hL]
    simp only [add_mul_P4, mul_add_P4, smul_mul_P4, mul_smul_P4,
      hx_x2, hx2_x, hx_x3, hx4, hx22, hx23, hx32, hx33,
      smul_zero_P4, add_zero_P4, zero_add_P4, smul_smul_P4]
    ext <;> dsimp [add, smul, zero] <;> ring
  have hL3 : mul (mul (logA P) (logA P)) (logA P) = x3 := by
    rw [hL2, hL]
    simp only [add_mul_P4, mul_add_P4, smul_mul_P4, mul_smul_P4,
      hx2_x, hx22, hx23, hx4, hx32, hx33,
      smul_zero_P4, add_zero_P4, zero_add_P4, smul_smul_P4]
  dsimp [expA]; rw [hL3, hL2, hL, hP_eq]
  ext <;> dsimp [add, smul] <;> ring

lemma logA_mul {a b : Part4} (ha : a.c1 = 1) (hb : b.c1 = 1) :
    logA (mul a b) = add (logA a) (logA b) := by
  set x := sub a one
  set y := sub b one
  have hx : x.c1 = 0 := by dsimp [x, sub, one]; linarith
  have hy : y.c1 = 0 := by dsimp [y, sub, one]; linarith
  have ha_eq : a = add one x := by ext <;> dsimp [x, add, sub, one] <;> ring
  have hb_eq : b = add one y := by ext <;> dsimp [y, add, sub, one] <;> ring
  have hsub : sub (mul a b) one = add (add x y) (mul x y) := by
    rw [ha_eq, hb_eq]
    simp only [add_mul_P4, mul_add_P4, one_mul, mul_one]
    ext <;> dsimp [sub, add, one] <;> ring
  set x2 := mul x x; set y2 := mul y y; set xy := mul x y
  set x3 := mul x2 x; set y3 := mul y2 y; set x2y := mul x2 y; set xy2 := mul x y2
  have hx2 : x2.c1 = 0 := mul_c1_zero_l hx
  have hy2 : y2.c1 = 0 := mul_c1_zero_l hy
  have hxy : xy.c1 = 0 := mul_c1_zero_l hx
  have hre_x2y : mul xy x = x2y := by dsimp [xy, x2y, x2]; rw [mul_assoc, mul_comm y x, ← mul_assoc]
  have hre_xy2 : mul xy y = xy2 := by dsimp [xy, xy2, y2]; rw [mul_assoc]
  have hre_xx2 : mul x x2 = x3 := mul_comm x x2
  have hre_yy2 : mul y y2 = y3 := mul_comm y y2
  have hre_xxy : mul x xy = x2y := by dsimp [xy, x2y, x2]; rw [← mul_assoc]
  have hre_yxy : mul y xy = xy2 := by dsimp [xy, xy2, y2]; rw [mul_comm y _, mul_assoc]
  have hre_y2x : mul y2 x = xy2 := mul_comm y2 x
  have hre_yx2 : mul y x2 = x2y := mul_comm y x2
  have hz_eq (p q r s : Part4) (hp : p.c1 = 0) (hq : q.c1 = 0) (hr : r.c1 = 0) (hs : s.c1 = 0) :
      mul (mul p q) (mul r s) = zero := by rw [← mul_assoc]; exact mul4_eq_zero hp hq hr hs
  have hz2 : mul (sub (mul a b) one) (sub (mul a b) one) =
      add (add x2 (smul 2 xy)) (add y2 (add (smul 2 x2y) (smul 2 xy2))) := by
    rw [hsub]
    have hxy2 : mul xy xy = zero := hz_eq x y x y hx hy hx hy
    simp only [add_mul_P4, mul_add_P4, mul_comm y x, hre_x2y, hre_xy2, hre_xxy, hre_yxy, hxy2,
      add_zero_P4]
    ext <;> dsimp [add, smul] <;> ring
  have hz3 : mul (mul (sub (mul a b) one) (sub (mul a b) one)) (sub (mul a b) one) =
      add (add x3 (smul 3 x2y)) (add (smul 3 xy2) y3) := by
    rw [hz2, hsub]
    have hk1 : mul x2 xy = zero := by dsimp [x2, xy]; rw [← mul_assoc]; exact mul4_eq_zero hx hx hx hy
    have hk2 : mul y2 xy = zero := by dsimp [y2, xy]; rw [← mul_assoc]; exact mul4_eq_zero hy hy hx hy
    have hk3 : mul xy xy = zero := hz_eq x y x y hx hy hx hy
    have hk4 : mul x2y x = zero := by dsimp [x2y, x2]; exact mul4_eq_zero hx hx hy hx
    have hk5 : mul x2y y = zero := by dsimp [x2y, x2]; exact mul4_eq_zero hx hx hy hy
    have hk6 : mul xy2 x = zero := by dsimp [xy2, y2]; rw [← mul_assoc]; exact mul4_eq_zero hx hy hy hx
    have hk7 : mul xy2 y = zero := by dsimp [xy2, y2]; rw [← mul_assoc]; exact mul4_eq_zero hx hy hy hy
    have hk8 : mul x2y xy = zero := by dsimp [x2y, x2]; exact mul4_eq_zero hx hx hy hxy
    have hk9 : mul xy2 xy = zero := by dsimp [xy2, y2]; rw [← mul_assoc x y y]; exact mul4_eq_zero hx hy hy hxy
    simp only [add_mul_P4, mul_add_P4, smul_mul_P4, mul_smul_P4,
      hre_x2y, hre_xy2, hre_xx2, hre_yy2, hre_y2x, hre_yx2,
      hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9,
      smul_zero_P4, add_zero_P4, zero_add_P4]
    ext <;> dsimp [add, smul] <;> ring
  dsimp [logA]; rw [hz3, hz2, hsub]
  ext <;> dsimp [add, smul] <;> ring

lemma logA_c1 {P : Part4} (hP : P.c1 = 1) : (logA P).c1 = 0 := by
  dsimp [logA, add, sub, smul, mul, one]; simp only [hP]; ring

lemma Delta_smul (s : ℝ) (p : Part4) : Delta (smul s p) = s ^ 2 * Delta p := by
  dsimp [Delta, S, mul, smul, E12, E34, R0]; ring

lemma Delta_mul_E12 (r : ℝ) (p : Part4) :
    Delta (mul (add one (smul r E12)) p) = Delta p := by
  dsimp [Delta, S, mul, add, smul, one, E12, E34, R0]; ring

lemma Delta_mul_E34 (r : ℝ) (p : Part4) :
    Delta (mul (add one (smul r E34)) p) = Delta p := by
  dsimp [Delta, S, mul, add, smul, one, E12, E34, R0]; ring

lemma expA_smul_E12 (r : ℝ) : expA (smul r E12) = add one (smul r E12) := by
  ext <;> dsimp [expA, mul, add, smul, one, E12] <;> ring

lemma expA_smul_E34 (r : ℝ) : expA (smul r E34) = add one (smul r E34) := by
  ext <;> dsimp [expA, mul, add, smul, one, E34] <;> ring

lemma Delta_expA_ignore_marks (L : Part4) (hc : L.c1 = 0) :
    Delta (expA L) = Delta (expA { L with e12 := 0, e34 := 0 }) := by
  set L0 : Part4 := { L with e12 := 0, e34 := 0 }
  have hsplit : L = add (smul L.e12 E12) (add (smul L.e34 E34) L0) := by
    ext <;> dsimp [L0, add, smul, E12, E34] <;> ring
  have h1 : (smul L.e12 E12).c1 = 0 := by dsimp [smul, E12]; ring
  have h2 : (smul L.e34 E34).c1 = 0 := by dsimp [smul, E34]; ring
  have h3 : L0.c1 = 0 := hc
  rw [hsplit, expA_add h1 (add_c1_zero h2 h3), expA_add h2 h3,
      expA_smul_E12, expA_smul_E34, Delta_mul_E12, Delta_mul_E34]

/-- Terminal symmetries preserving `Delta` and `GoodPiece`. -/
def swap12 (a : Part4) : Part4 where
  c1 := a.c1; e12 := a.e12; e34 := a.e34
  e13 := a.e23; e14 := a.e24; e23 := a.e13; e24 := a.e14
  t1 := a.t2; t2 := a.t1; t3 := a.t3; t4 := a.t4
  r0 := a.r0; rp := a.rm; rm := a.rp; u := a.u

def swap34 (a : Part4) : Part4 where
  c1 := a.c1; e12 := a.e12; e34 := a.e34
  e13 := a.e14; e14 := a.e13; e23 := a.e24; e24 := a.e23
  t1 := a.t1; t2 := a.t2; t3 := a.t4; t4 := a.t3
  r0 := a.r0; rp := a.rm; rm := a.rp; u := a.u

def swapSide (a : Part4) : Part4 where
  c1 := a.c1; e12 := a.e34; e34 := a.e12
  e13 := a.e13; e14 := a.e23; e23 := a.e14; e24 := a.e24
  t1 := a.t3; t2 := a.t4; t3 := a.t1; t4 := a.t2
  r0 := a.r0; rp := a.rp; rm := a.rm; u := a.u

/-- Summary statistics of a log-coordinate vector `L` (with `L.c1 = 0`). -/
def crossMass (L : Part4) : ℝ := L.e13 + L.e14 + L.e23 + L.e24
def G1 (L : Part4) : ℝ := L.t1 + (L.rp + L.rm) / 2
def G2 (L : Part4) : ℝ := L.t2 + (L.rp + L.rm) / 2
def G3 (L : Part4) : ℝ := L.t3 + (L.rp + L.rm) / 2
def G4 (L : Part4) : ℝ := L.t4 + (L.rp + L.rm) / 2
def Hc (L : Part4) : ℝ := L.rp + L.rm - 2 * L.r0
def hc (L : Part4) : ℝ := L.rp - L.rm
def kappa (L : Part4) : ℝ := L.u + L.r0 - L.rp - L.rm

def Bpoly (L : Part4) (s t : ℝ) : ℝ :=
  L.e13 * (1 - s) ^ 2 * (1 - t) ^ 2 +
  L.e14 * (1 - s) ^ 2 * t ^ 2 +
  L.e23 * s ^ 2 * (1 - t) ^ 2 +
  L.e24 * s ^ 2 * t ^ 2 -
  G1 L * s ^ 2 - G2 L * (1 - s) ^ 2 -
  G3 L * t ^ 2 - G4 L * (1 - t) ^ 2 +
  (Hc L + hc L * (2 * s - 1) * (2 * t - 1)) / 2

def Vx (L : Part4) : ℝ :=
  let M := crossMass L
  if M = 0 then -(G3 L + G4 L)
  else (L.e13 + L.e14) * (L.e23 + L.e24) / M - (G3 L + G4 L)

def Vy (L : Part4) : ℝ :=
  let M := crossMass L
  if M = 0 then -(G1 L + G2 L)
  else (L.e13 + L.e23) * (L.e14 + L.e24) / M - (G1 L + G2 L)

set_option maxHeartbeats 1600000 in
/-- Titov's exact identity (1) for arbitrary `L : Part4` with `L.c1 = 0` and `crossMass L ≠ 0`. -/
theorem identity1 (L : Part4) (hc1 : L.c1 = 0) (hM : crossMass L ≠ 0) :
    let M := crossMass L
    let x := (L.e13 + L.e14) / M
    let y := (L.e13 + L.e23) / M
    let C := L.e13 - M * x * y
    Delta (expA L) =
      Vx L * Vy L + (1 + M) * (M * Bpoly L x y + (2 + M) * C ^ 2 + 2 * hc L * C - kappa L) := by
  intro M x y C
  rw [Delta_expA_ignore_marks L hc1]
  set L0 : Part4 := { L with e12 := 0, e34 := 0 }
  have hL02 : mul L0 L0 = {
      t1 := 2 * (L.e23 * L.e24), t2 := 2 * (L.e13 * L.e14),
      t3 := 2 * (L.e14 * L.e24), t4 := 2 * (L.e13 * L.e23),
      rp := 2 * (L.e13 * L.e24), rm := 2 * (L.e14 * L.e23),
      u  := 2 * (L.e13 * L.t1 + L.e13 * L.t3 + L.e14 * L.t1 + L.e14 * L.t4 +
                 L.e23 * L.t2 + L.e23 * L.t3 + L.e24 * L.t2 + L.e24 * L.t4 +
                 L.e13 * L.r0 + L.e13 * L.rm + L.e14 * L.r0 + L.e14 * L.rp +
                 L.e23 * L.r0 + L.e23 * L.rp + L.e24 * L.r0 + L.e24 * L.rm) } := by
    ext <;> dsimp [mul, L0] <;> (try simp only [hc1]) <;> ring
  have hL03 : mul (mul L0 L0) L0 = {
      u := 6 * (L.e13 * L.e14 * L.e23 + L.e13 * L.e14 * L.e24 +
                L.e13 * L.e23 * L.e24 + L.e14 * L.e23 * L.e24) } := by
    rw [hL02]; ext <;> dsimp [mul, L0] <;> (try simp only [hc1]) <;> ring
  have hE : expA L0 = {
      c1 := 1, e13 := L.e13, e14 := L.e14, e23 := L.e23, e24 := L.e24,
      t1 := L.t1 + L.e23 * L.e24, t2 := L.t2 + L.e13 * L.e14,
      t3 := L.t3 + L.e14 * L.e24, t4 := L.t4 + L.e13 * L.e23,
      r0 := L.r0, rp := L.rp + L.e13 * L.e24, rm := L.rm + L.e14 * L.e23,
      u  := L.u +
            (L.e13 * L.t1 + L.e13 * L.t3 + L.e14 * L.t1 + L.e14 * L.t4 +
             L.e23 * L.t2 + L.e23 * L.t3 + L.e24 * L.t2 + L.e24 * L.t4 +
             L.e13 * L.r0 + L.e13 * L.rm + L.e14 * L.r0 + L.e14 * L.rp +
             L.e23 * L.r0 + L.e23 * L.rp + L.e24 * L.r0 + L.e24 * L.rm) +
            (L.e13 * L.e14 * L.e23 + L.e13 * L.e14 * L.e24 +
             L.e13 * L.e23 * L.e24 + L.e14 * L.e23 * L.e24) } := by
    dsimp only [expA]; rw [hL03, hL02]; ext <;> dsimp [add, smul, one, L0] <;> (try simp only [hc1]) <;> ring
  have h1 : S (mul R0 (expA L0)) = 1 + M := by
    rw [hE]; dsimp [S, mul, R0, M, crossMass]; ring
  have h2 : S (mul E12 (expA L0)) =
      1 + M + (L.e13 + L.e23) * (L.e14 + L.e24) + G1 L + G2 L := by
    rw [hE]; dsimp [S, mul, E12, M, crossMass, G1, G2]; ring
  have h3 : S (mul E34 (expA L0)) =
      1 + M + (L.e13 + L.e14) * (L.e23 + L.e24) + G3 L + G4 L := by
    rw [hE]; dsimp [S, mul, E34, M, crossMass, G3, G4]; ring
  have h4 : S (expA L0) =
      1 + M +
      (L.e13 * L.e14 + L.e13 * L.e23 + L.e13 * L.e24 +
        L.e14 * L.e23 + L.e14 * L.e24 + L.e23 * L.e24) +
      (L.e13 * L.e14 * L.e23 + L.e13 * L.e14 * L.e24 +
        L.e13 * L.e23 * L.e24 + L.e14 * L.e23 * L.e24) +
      G1 L * (1 + L.e13 + L.e14) + G2 L * (1 + L.e23 + L.e24) +
      G3 L * (1 + L.e13 + L.e23) + G4 L * (1 + L.e14 + L.e24) +
      kappa L - (M * Hc L + (L.e13 + L.e24 - L.e14 - L.e23) * hc L) / 2 := by
    rw [hE]; dsimp [S, M, crossMass, G1, G2, G3, G4, Hc, hc, kappa]; ring
  dsimp only [Delta]
  rw [h1, h2, h3, h4]
  dsimp only [Vx, Vy, Bpoly, x, y, C]
  rw [if_neg hM, if_neg hM]
  change _ = _
  dsimp only [M, crossMass] at hM ⊢
  field_simp [hM]
  ring

/-- Exact zero-cross-mass case of identity (1). -/
theorem identity1_zero (L : Part4) (hc1 : L.c1 = 0)
    (he13 : L.e13 = 0) (he14 : L.e14 = 0) (he23 : L.e23 = 0) (he24 : L.e24 = 0) :
    Delta (expA L) = Vx L * Vy L - kappa L := by
  rw [Delta_expA_ignore_marks L hc1]
  have hM : crossMass L = 0 := by dsimp [crossMass]; linarith
  set L0 : Part4 := { L with e12 := 0, e34 := 0 }
  have hL02 : mul L0 L0 = zero := by
    ext <;> dsimp [mul, zero, L0] <;> simp only [hc1, he13, he14, he23, he24] <;> ring
  have hL03 : mul (mul L0 L0) L0 = zero := by rw [hL02, zero_mul_P4]
  have hE : expA L0 = add one L0 := by
    dsimp only [expA]; rw [hL03, hL02, smul_zero_P4, smul_zero_P4, add_zero_P4, add_zero_P4]
  rw [hE]
  dsimp only [Delta, S, mul, add, one, E12, E34, R0, Vx, Vy, G1, G2, G3, G4, kappa, L0]
  rw [if_pos hM, if_pos hM]
  simp only [hc1, he13, he14, he23, he24]
  ring

/-- A `Part4` log-piece satisfies Titov's sufficient condition (2). -/
def GoodPiece (L : Part4) : Prop :=
  L.c1 = 0 ∧
  0 ≤ L.e13 ∧ 0 ≤ L.e14 ∧ 0 ≤ L.e23 ∧ 0 ≤ L.e24 ∧
  ∃ vx vy : ℝ, 0 ≤ vx ∧ 0 ≤ vy ∧
    (crossMass L = 0 → vx = 0 ∧ vy = 0 ∧ 0 ≤ -(G3 L + G4 L) ∧ 0 ≤ -(G1 L + G2 L) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → 0 ≤ Bpoly L s t) ∧
      hc L = 0 ∧ kappa L ≤ 0) ∧
    (0 < crossMass L →
      let μ := crossMass L
      vx ≤ Vx L ∧ vy ≤ Vy L ∧
      ∀ z s t : ℝ, μ ≤ z → 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
        0 ≤ vx * vy / (1 + z) + z * Bpoly L s t - kappa L - (hc L) ^ 2 / μ)

lemma GoodPiece_zero : GoodPiece zero := by
  refine ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl, 0, 0, le_rfl, le_rfl, ?_, ?_⟩
  · intro _
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [G3, G4, zero]; norm_num
    · dsimp [G1, G2, zero]; norm_num
    · intro s t _ _ _ _; dsimp [Bpoly, G1, G2, G3, G4, Hc, hc, zero]; norm_num
    · dsimp [hc, zero]; norm_num
    · dsimp [kappa, zero]; norm_num
  · intro h; dsimp [crossMass, zero] at h; linarith

lemma GoodPiece.swap12 {L : Part4} (hL : GoodPiece L) : GoodPiece (swap12 L) := by
  obtain ⟨hc1, h13, h14, h23, h24, vx, vy, hvx, hvy, hz, hp⟩ := hL
  refine ⟨hc1, h23, h24, h13, h14, vx, vy, hvx, hvy, ?_, ?_⟩
  · intro hM
    have hM' : crossMass L = 0 := by dsimp [crossMass, Part4.swap12] at hM ⊢; linarith
    obtain ⟨e1, e2, g34, g12, hB, hhc, hk⟩ := hz hM'
    refine ⟨e1, e2, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [G3, G4, Part4.swap12] at g34 ⊢; linarith
    · dsimp [G1, G2, Part4.swap12] at g12 ⊢; linarith
    · intro s t hs0 hs1 ht0 ht1
      have := hB (1 - s) t (by linarith) (by linarith) ht0 ht1
      have heq : Bpoly (Part4.swap12 L) s t = Bpoly L (1 - s) t := by
        dsimp [Bpoly, G1, G2, G3, G4, Hc, hc, Part4.swap12]; ring
      linarith
    · dsimp [hc, Part4.swap12] at hhc ⊢; linarith
    · dsimp [kappa, Part4.swap12] at hk ⊢; linarith
  · intro hM
    have hM_eq : crossMass (Part4.swap12 L) = crossMass L := by
      dsimp [crossMass, Part4.swap12]; ring
    rw [hM_eq] at hM ⊢
    obtain ⟨hvx', hvy', hineq⟩ := hp hM
    have hVx_eq : Vx (Part4.swap12 L) = Vx L := by
      have hm : crossMass (Part4.swap12 L) = crossMass L := by dsimp [Part4.swap12, crossMass]; ring
      dsimp [Vx, G3, G4]; rw [hm]
      dsimp [Part4.swap12]
      by_cases h0 : crossMass L = 0 <;> simp [h0] <;> ring
    have hVy_eq : Vy (Part4.swap12 L) = Vy L := by
      have hm : crossMass (Part4.swap12 L) = crossMass L := by dsimp [Part4.swap12, crossMass]; ring
      dsimp [Vy, G1, G2]; rw [hm]
      dsimp [Part4.swap12]
      by_cases h0 : crossMass L = 0 <;> simp [h0] <;> ring
    refine ⟨hVx_eq ▸ hvx', hVy_eq ▸ hvy', fun z s t hz' hs0 hs1 ht0 ht1 => ?_⟩
    have := hineq z (1 - s) t hz' (by linarith) (by linarith) ht0 ht1
    have hBeq : Bpoly (Part4.swap12 L) s t = Bpoly L (1 - s) t := by
      dsimp [Bpoly, G1, G2, G3, G4, Hc, hc, Part4.swap12]; ring
    have hheq : (hc (Part4.swap12 L)) ^ 2 = (hc L) ^ 2 := by
      dsimp [hc, Part4.swap12]; ring
    have hkeq : kappa (Part4.swap12 L) = kappa L := by
      dsimp [kappa, Part4.swap12]; ring
    rw [hBeq, hheq, hkeq]; exact this

lemma GoodPiece.swap34 {L : Part4} (hL : GoodPiece L) : GoodPiece (swap34 L) := by
  obtain ⟨hc1, h13, h14, h23, h24, vx, vy, hvx, hvy, hz, hp⟩ := hL
  refine ⟨hc1, h14, h13, h24, h23, vx, vy, hvx, hvy, ?_, ?_⟩
  · intro hM
    have hM' : crossMass L = 0 := by dsimp [crossMass, Part4.swap34] at hM ⊢; linarith
    obtain ⟨e1, e2, g34, g12, hB, hhc, hk⟩ := hz hM'
    refine ⟨e1, e2, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [G3, G4, Part4.swap34] at g34 ⊢; linarith
    · dsimp [G1, G2, Part4.swap34] at g12 ⊢; linarith
    · intro s t hs0 hs1 ht0 ht1
      have := hB s (1 - t) hs0 hs1 (by linarith) (by linarith)
      have heq : Bpoly (Part4.swap34 L) s t = Bpoly L s (1 - t) := by
        dsimp [Bpoly, G1, G2, G3, G4, Hc, hc, Part4.swap34]; ring
      linarith
    · dsimp [hc, Part4.swap34] at hhc ⊢; linarith
    · dsimp [kappa, Part4.swap34] at hk ⊢; linarith
  · intro hM
    have hM_eq : crossMass (Part4.swap34 L) = crossMass L := by
      dsimp [crossMass, Part4.swap34]; ring
    rw [hM_eq] at hM ⊢
    obtain ⟨hvx', hvy', hineq⟩ := hp hM
    have hVx_eq : Vx (Part4.swap34 L) = Vx L := by
      have hm : crossMass (Part4.swap34 L) = crossMass L := by dsimp [Part4.swap34, crossMass]; ring
      dsimp [Vx, G3, G4]; rw [hm]
      dsimp [Part4.swap34]
      by_cases h0 : crossMass L = 0 <;> simp [h0] <;> ring
    have hVy_eq : Vy (Part4.swap34 L) = Vy L := by
      have hm : crossMass (Part4.swap34 L) = crossMass L := by dsimp [Part4.swap34, crossMass]; ring
      dsimp [Vy, G1, G2]; rw [hm]
      dsimp [Part4.swap34]
      by_cases h0 : crossMass L = 0 <;> simp [h0] <;> ring
    refine ⟨hVx_eq ▸ hvx', hVy_eq ▸ hvy', fun z s t hz' hs0 hs1 ht0 ht1 => ?_⟩
    have := hineq z s (1 - t) hz' hs0 hs1 (by linarith) (by linarith)
    have hBeq : Bpoly (Part4.swap34 L) s t = Bpoly L s (1 - t) := by
      dsimp [Bpoly, G1, G2, G3, G4, Hc, hc, Part4.swap34]; ring
    have hheq : (hc (Part4.swap34 L)) ^ 2 = (hc L) ^ 2 := by
      dsimp [hc, Part4.swap34]; ring
    have hkeq : kappa (Part4.swap34 L) = kappa L := by
      dsimp [kappa, Part4.swap34]; ring
    rw [hBeq, hheq, hkeq]; exact this

lemma GoodPiece.swapSide {L : Part4} (hL : GoodPiece L) : GoodPiece (swapSide L) := by
  obtain ⟨hc1, h13, h14, h23, h24, vx, vy, hvx, hvy, hz, hp⟩ := hL
  refine ⟨hc1, h13, h23, h14, h24, vy, vx, hvy, hvx, ?_, ?_⟩
  · intro hM
    have hM' : crossMass L = 0 := by dsimp [crossMass, Part4.swapSide] at hM ⊢; linarith
    obtain ⟨e1, e2, g34, g12, hB, hhc, hk⟩ := hz hM'
    refine ⟨e2, e1, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [G3, G4, G1, G2, Part4.swapSide] at g12 ⊢; linarith
    · dsimp [G1, G2, G3, G4, Part4.swapSide] at g34 ⊢; linarith
    · intro s t hs0 hs1 ht0 ht1
      have := hB t s ht0 ht1 hs0 hs1
      have heq : Bpoly (Part4.swapSide L) s t = Bpoly L t s := by
        dsimp [Bpoly, G1, G2, G3, G4, Hc, hc, Part4.swapSide]; ring
      linarith
    · dsimp [hc, Part4.swapSide] at hhc ⊢; linarith
    · dsimp [kappa, Part4.swapSide] at hk ⊢; linarith
  · intro hM
    have hM_eq : crossMass (Part4.swapSide L) = crossMass L := by
      dsimp [crossMass, Part4.swapSide]; ring
    rw [hM_eq] at hM ⊢
    obtain ⟨hvx', hvy', hineq⟩ := hp hM
    have hVx_eq : Vx (Part4.swapSide L) = Vy L := by
      have hm : crossMass (Part4.swapSide L) = crossMass L := by dsimp [Part4.swapSide, crossMass]; ring
      dsimp [Vx, Vy, G1, G2, G3, G4]; rw [hm, if_neg hM.ne', if_neg hM.ne']
      dsimp [Part4.swapSide]
    have hVy_eq : Vy (Part4.swapSide L) = Vx L := by
      have hm : crossMass (Part4.swapSide L) = crossMass L := by dsimp [Part4.swapSide, crossMass]; ring
      dsimp [Vx, Vy, G1, G2, G3, G4]; rw [hm, if_neg hM.ne', if_neg hM.ne']
      dsimp [Part4.swapSide]
    refine ⟨hVx_eq ▸ hvy', hVy_eq ▸ hvx', fun z s t hz' hs0 hs1 ht0 ht1 => ?_⟩
    have := hineq z t s hz' ht0 ht1 hs0 hs1
    have hBeq : Bpoly (Part4.swapSide L) s t = Bpoly L t s := by
      dsimp [Bpoly, G1, G2, G3, G4, Hc, hc, Part4.swapSide]; ring
    have hheq : (hc (Part4.swapSide L)) ^ 2 = (hc L) ^ 2 := by
      dsimp [hc, Part4.swapSide]
    have hkeq : kappa (Part4.swapSide L) = kappa L := by
      dsimp [kappa, Part4.swapSide]
    rw [hBeq, hheq, hkeq, show vy * vx = vx * vy from _root_.mul_comm vy vx]; exact this

set_option maxHeartbeats 800000 in
/-- **Titov's composition theorem (§2)**: any finite sum of `GoodPiece` log-vectors
    satisfies `Delta (expA (∑ Lᵢ)) ≥ 0`. -/
theorem Delta_prod_good {ι : Type*} (s : Finset ι) (L : ι → Part4)
    (hgood : ∀ i ∈ s, GoodPiece (L i)) :
    0 ≤ Delta (expA (sumA s L)) := by
  classical
  set Ltot := sumA s L
  have hsum_c1 : Ltot.c1 = 0 := Finset.sum_eq_zero fun i hi => (hgood i hi).1
  have hM_eq : crossMass Ltot = ∑ i ∈ s, crossMass (L i) := by
    dsimp [Ltot, sumA, crossMass]; simp_rw [Finset.sum_add_distrib]
  have hG1_eq : G1 Ltot = ∑ i ∈ s, G1 (L i) := by
    dsimp [Ltot, sumA, G1]
    rw [div_eq_mul_inv, ← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]
  have hG2_eq : G2 Ltot = ∑ i ∈ s, G2 (L i) := by
    dsimp [Ltot, sumA, G2]
    rw [div_eq_mul_inv, ← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]
  have hG3_eq : G3 Ltot = ∑ i ∈ s, G3 (L i) := by
    dsimp [Ltot, sumA, G3]
    rw [div_eq_mul_inv, ← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]
  have hG4_eq : G4 Ltot = ∑ i ∈ s, G4 (L i) := by
    dsimp [Ltot, sumA, G4]
    rw [div_eq_mul_inv, ← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]
  have hHc_eq : Hc Ltot = ∑ i ∈ s, Hc (L i) := by
    dsimp [Ltot, sumA, Hc]; simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hhc_eq : hc Ltot = ∑ i ∈ s, hc (L i) := by
    dsimp [Ltot, sumA, hc]; rw [Finset.sum_sub_distrib]
  have hB_eq (x y : ℝ) : Bpoly Ltot x y = ∑ i ∈ s, Bpoly (L i) x y := by
    have hlin : ∀ t : Finset ι, Bpoly (sumA t L) x y = ∑ i ∈ t, Bpoly (L i) x y := by
      intro t
      induction t using Finset.induction_on with
      | empty => dsimp [Bpoly, sumA, G1, G2, G3, G4, Hc, hc]; simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, ← ih]
        dsimp [Bpoly, sumA, G1, G2, G3, G4, Hc, hc]
        simp only [Finset.sum_insert ha]
        ring
    exact hlin s
  have hkap_eq : kappa Ltot = ∑ i ∈ s, kappa (L i) := by
    dsimp [Ltot, sumA, kappa]; simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hr1_eq : Ltot.e13 + Ltot.e14 = ∑ i ∈ s, ((L i).e13 + (L i).e14) := by
    dsimp [Ltot, sumA]; rw [Finset.sum_add_distrib]
  have hr2_eq : Ltot.e23 + Ltot.e24 = ∑ i ∈ s, ((L i).e23 + (L i).e24) := by
    dsimp [Ltot, sumA]; rw [Finset.sum_add_distrib]
  have hr3_eq : Ltot.e13 + Ltot.e23 = ∑ i ∈ s, ((L i).e13 + (L i).e23) := by
    dsimp [Ltot, sumA]; rw [Finset.sum_add_distrib]
  have hr4_eq : Ltot.e14 + Ltot.e24 = ∑ i ∈ s, ((L i).e14 + (L i).e24) := by
    dsimp [Ltot, sumA]; rw [Finset.sum_add_distrib]
  have he13_eq : Ltot.e13 = ∑ i ∈ s, (L i).e13 := rfl
  have he14_eq : Ltot.e14 = ∑ i ∈ s, (L i).e14 := rfl
  have he23_eq : Ltot.e23 = ∑ i ∈ s, (L i).e23 := rfl
  have he24_eq : Ltot.e24 = ∑ i ∈ s, (L i).e24 := rfl
  have hM_nn (i : ι) (hi : i ∈ s) : 0 ≤ crossMass (L i) := by
    obtain ⟨_, h1, h2, h3, h4, _⟩ := hgood i hi
    dsimp [crossMass]; linarith
  have hMtot_nn : 0 ≤ crossMass Ltot := hM_eq ▸ Finset.sum_nonneg hM_nn
  -- Choose witness `(vx i, vy i)` for each piece
  choose vx vy hvx_nn hvy_nn hzero hpos using fun i (hi : i ∈ s) => (hgood i hi).2.2.2.2.2
  let vxF : ι → ℝ := fun i => if hi : i ∈ s then vx i hi else 0
  let vyF : ι → ℝ := fun i => if hi : i ∈ s then vy i hi else 0
  have hvxF_nn (i : ι) (hi : i ∈ s) : 0 ≤ vxF i := by simp [vxF, hi, hvx_nn i hi]
  have hvyF_nn (i : ι) (hi : i ∈ s) : 0 ≤ vyF i := by simp [vyF, hi, hvy_nn i hi]
  -- Variance superadditivity
  have hvar_super (r₁ r₂ m : ι → ℝ)
      (hr1 : ∀ i ∈ s, 0 ≤ r₁ i) (hr2 : ∀ i ∈ s, 0 ≤ r₂ i)
      (hsum_r : ∀ i ∈ s, r₁ i + r₂ i = m i)
      (hMpos : 0 < ∑ i ∈ s, m i) :
      (∑ i ∈ s, if 0 < m i then r₁ i * r₂ i / m i else 0) ≤
        (∑ i ∈ s, r₁ i) * (∑ i ∈ s, r₂ i) / (∑ i ∈ s, m i) := by
    set M := ∑ i ∈ s, m i
    set x := (∑ i ∈ s, r₁ i) / M
    have hxM : x * M = ∑ i ∈ s, r₁ i := div_mul_cancel₀ _ hMpos.ne'
    have hsum_eq : ∑ i ∈ s, r₁ i + ∑ i ∈ s, r₂ i = M := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hsum_r
    have hnonneg : 0 ≤ ∑ i ∈ s, if 0 < m i then m i * (r₁ i / m i - x) ^ 2 else 0 :=
      Finset.sum_nonneg fun i _ => by split_ifs with hp; positivity; exact le_rfl
    have hterm (i : ι) (hi : i ∈ s) :
        (if 0 < m i then m i * (r₁ i / m i - x) ^ 2 else 0) =
        r₁ i - 2 * x * r₁ i + x ^ 2 * m i - (if 0 < m i then r₁ i * r₂ i / m i else 0) := by
      have hs := hsum_r i hi
      by_cases hp : 0 < m i
      · have hr2_eq : r₂ i = m i - r₁ i := by linarith
        rw [if_pos hp, if_pos hp, hr2_eq]; field_simp [hp.ne']; ring
      · have hm0 : m i = 0 := le_antisymm (not_lt.mp hp) (by linarith [hr1 i hi, hr2 i hi])
        have h10 : r₁ i = 0 := by linarith [hr1 i hi, hr2 i hi]
        rw [if_neg hp, if_neg hp, hm0, h10]; ring
    have hexp :
        (∑ i ∈ s, if 0 < m i then m i * (r₁ i / m i - x) ^ 2 else 0) =
        (∑ i ∈ s, r₁ i) * (∑ i ∈ s, r₂ i) / M -
          (∑ i ∈ s, if 0 < m i then r₁ i * r₂ i / m i else 0) := by
      rw [Finset.sum_congr rfl hterm]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsq : (∑ i ∈ s, r₁ i) - 2 * x * (∑ i ∈ s, r₁ i) + x ^ 2 * M =
          (∑ i ∈ s, r₁ i) * (∑ i ∈ s, r₂ i) / M := by
        have hS2 : ∑ i ∈ s, r₂ i = M - ∑ i ∈ s, r₁ i := by linarith
        rw [hS2]; dsimp only [x]; field_simp [hMpos.ne']; ring
      have hM_def : ∑ i ∈ s, m i = M := rfl
      rw [hM_def, Finset.sum_sub_distrib, ← Finset.mul_sum, hsq]
    linarith
  -- Cauchy-Schwarz helper: `(∑ hᵢ)² / M ≤ ∑_{mᵢ > 0} hᵢ² / mᵢ`
  have hcs (hv m : ι → ℝ) (hm : ∀ i ∈ s, 0 ≤ m i)
      (hzv : ∀ i ∈ s, m i = 0 → hv i = 0)
      (hMpos : 0 < ∑ i ∈ s, m i) :
      (∑ i ∈ s, hv i) ^ 2 / (∑ i ∈ s, m i) ≤
        ∑ i ∈ s, if 0 < m i then (hv i) ^ 2 / m i else 0 := by
    set M := ∑ i ∈ s, m i
    set c := (∑ i ∈ s, hv i) / M
    have hnonneg : 0 ≤ ∑ i ∈ s, if 0 < m i then m i * (hv i / m i - c) ^ 2 else 0 :=
      Finset.sum_nonneg fun i _ => by split_ifs with hp; positivity; exact le_rfl
    have hterm (i : ι) (hi : i ∈ s) :
        (if 0 < m i then m i * (hv i / m i - c) ^ 2 else 0) =
        (if 0 < m i then (hv i) ^ 2 / m i else 0) - 2 * c * hv i + c ^ 2 * m i := by
      by_cases hp : 0 < m i
      · rw [if_pos hp, if_pos hp]; field_simp [hp.ne']; ring
      · have hm0 : m i = 0 := le_antisymm (not_lt.mp hp) (hm i hi)
        rw [if_neg hp, if_neg hp, hm0, hzv i hi hm0]; ring
    have hexp :
        (∑ i ∈ s, if 0 < m i then m i * (hv i / m i - c) ^ 2 else 0) =
        (∑ i ∈ s, if 0 < m i then (hv i) ^ 2 / m i else 0) - (∑ i ∈ s, hv i) ^ 2 / M := by
      rw [Finset.sum_congr rfl hterm]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp only [c]; field_simp [hMpos.ne']; ring
    linarith
  by_cases hM0 : crossMass Ltot = 0
  · have hMi0 (i : ι) (hi : i ∈ s) : crossMass (L i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hM_nn).mp (hM_eq.symm.trans hM0) i hi
    have h13_0 : Ltot.e13 = 0 := by
      rw [he13_eq]; exact Finset.sum_eq_zero fun i hi => by
        obtain ⟨_, h1, h2, h3, h4, _⟩ := hgood i hi
        have := hMi0 i hi; dsimp [crossMass] at this; linarith
    have h14_0 : Ltot.e14 = 0 := by
      rw [he14_eq]; exact Finset.sum_eq_zero fun i hi => by
        obtain ⟨_, h1, h2, h3, h4, _⟩ := hgood i hi
        have := hMi0 i hi; dsimp [crossMass] at this; linarith
    have h23_0 : Ltot.e23 = 0 := by
      rw [he23_eq]; exact Finset.sum_eq_zero fun i hi => by
        obtain ⟨_, h1, h2, h3, h4, _⟩ := hgood i hi
        have := hMi0 i hi; dsimp [crossMass] at this; linarith
    have h24_0 : Ltot.e24 = 0 := by
      rw [he24_eq]; exact Finset.sum_eq_zero fun i hi => by
        obtain ⟨_, h1, h2, h3, h4, _⟩ := hgood i hi
        have := hMi0 i hi; dsimp [crossMass] at this; linarith
    rw [identity1_zero Ltot hsum_c1 h13_0 h14_0 h23_0 h24_0]
    have hVx_nn : 0 ≤ Vx Ltot := by
      dsimp [Vx]; rw [if_pos hM0, hG3_eq, hG4_eq, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_nonneg fun i hi => (hzero i hi (hMi0 i hi)).2.2.1
    have hVy_nn : 0 ≤ Vy Ltot := by
      dsimp [Vy]; rw [if_pos hM0, hG1_eq, hG2_eq, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_nonneg fun i hi => (hzero i hi (hMi0 i hi)).2.2.2.1
    have hk_le : kappa Ltot ≤ 0 := by
      rw [hkap_eq]
      exact Finset.sum_nonpos fun i hi => (hzero i hi (hMi0 i hi)).2.2.2.2.2.2
    nlinarith [mul_nonneg hVx_nn hVy_nn]
  · have hMpos : 0 < crossMass Ltot := lt_of_le_of_ne hMtot_nn (Ne.symm hM0)
    set M := crossMass Ltot
    set x := (Ltot.e13 + Ltot.e14) / M
    set y := (Ltot.e13 + Ltot.e23) / M
    set C := Ltot.e13 - M * x * y
    have h13_nn : 0 ≤ Ltot.e13 := he13_eq ▸ Finset.sum_nonneg fun i hi => (hgood i hi).2.1
    have h14_nn : 0 ≤ Ltot.e14 := he14_eq ▸ Finset.sum_nonneg fun i hi => (hgood i hi).2.2.1
    have h23_nn : 0 ≤ Ltot.e23 := he23_eq ▸ Finset.sum_nonneg fun i hi => (hgood i hi).2.2.2.1
    have h24_nn : 0 ≤ Ltot.e24 := he24_eq ▸ Finset.sum_nonneg fun i hi => (hgood i hi).2.2.2.2.1
    have hx0 : 0 ≤ x := div_nonneg (by linarith) hMpos.le
    have hx1 : x ≤ 1 := (div_le_one hMpos).mpr (by dsimp [M, crossMass]; linarith)
    have hy0 : 0 ≤ y := div_nonneg (by linarith) hMpos.le
    have hy1 : y ≤ 1 := (div_le_one hMpos).mpr (by dsimp [M, crossMass]; linarith)
    have hVx_ge : ∑ i ∈ s, vxF i ≤ Vx Ltot := by
      have hvx_i (i : ι) (hi : i ∈ s) :
          vxF i ≤ (if 0 < crossMass (L i) then
            ((L i).e13 + (L i).e14) * ((L i).e23 + (L i).e24) / crossMass (L i) else 0) -
            (G3 (L i) + G4 (L i)) := by
        by_cases hp : 0 < crossMass (L i)
        · have := (hpos i hi hp).1
          dsimp [Vx] at this; rw [if_neg hp.ne'] at this
          simpa [vxF, hi, hp] using this
        · have hm0 : crossMass (L i) = 0 := le_antisymm (not_lt.mp hp) (hM_nn i hi)
          obtain ⟨e1, _, g34, _⟩ := hzero i hi hm0
          simp only [vxF, hi, ↓reduceDIte, hp, ↓reduceIte, e1, zero_sub]
          linarith
      have hsup := hvar_super (fun i => (L i).e13 + (L i).e14) (fun i => (L i).e23 + (L i).e24)
        (fun i => crossMass (L i))
        (fun i hi => by obtain ⟨_, h1, h2, _⟩ := hgood i hi; linarith)
        (fun i hi => by obtain ⟨_, _, _, h3, h4, _⟩ := hgood i hi; linarith)
        (fun i _ => by dsimp [crossMass]; ring)
        (by rwa [← hM_eq])
      calc ∑ i ∈ s, vxF i
          ≤ ∑ i ∈ s, ((if 0 < crossMass (L i) then
              ((L i).e13 + (L i).e14) * ((L i).e23 + (L i).e24) / crossMass (L i) else 0) -
              (G3 (L i) + G4 (L i))) := Finset.sum_le_sum hvx_i
        _ = (∑ i ∈ s, if 0 < crossMass (L i) then
              ((L i).e13 + (L i).e14) * ((L i).e23 + (L i).e24) / crossMass (L i) else 0) -
              (G3 Ltot + G4 Ltot) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hG3_eq, hG4_eq]
        _ ≤ (Ltot.e13 + Ltot.e14) * (Ltot.e23 + Ltot.e24) / M - (G3 Ltot + G4 Ltot) := by
            rw [← hr1_eq, ← hr2_eq, ← hM_eq] at hsup; linarith
        _ = Vx Ltot := by dsimp [Vx]; rw [if_neg hM0]
    have hVy_ge : ∑ i ∈ s, vyF i ≤ Vy Ltot := by
      have hvy_i (i : ι) (hi : i ∈ s) :
          vyF i ≤ (if 0 < crossMass (L i) then
            ((L i).e13 + (L i).e23) * ((L i).e14 + (L i).e24) / crossMass (L i) else 0) -
            (G1 (L i) + G2 (L i)) := by
        by_cases hp : 0 < crossMass (L i)
        · have := (hpos i hi hp).2.1
          dsimp [Vy] at this; rw [if_neg hp.ne'] at this
          simpa [vyF, hi, hp] using this
        · have hm0 : crossMass (L i) = 0 := le_antisymm (not_lt.mp hp) (hM_nn i hi)
          obtain ⟨_, e2, _, g12, _⟩ := hzero i hi hm0
          simp only [vyF, hi, ↓reduceDIte, hp, ↓reduceIte, e2, zero_sub]
          linarith
      have hsup := hvar_super (fun i => (L i).e13 + (L i).e23) (fun i => (L i).e14 + (L i).e24)
        (fun i => crossMass (L i))
        (fun i hi => by obtain ⟨_, h1, _, h3, _⟩ := hgood i hi; linarith)
        (fun i hi => by obtain ⟨_, _, h2, _, h4, _⟩ := hgood i hi; linarith)
        (fun i _ => by dsimp [crossMass]; ring)
        (by rwa [← hM_eq])
      calc ∑ i ∈ s, vyF i
          ≤ ∑ i ∈ s, ((if 0 < crossMass (L i) then
              ((L i).e13 + (L i).e23) * ((L i).e14 + (L i).e24) / crossMass (L i) else 0) -
              (G1 (L i) + G2 (L i))) := Finset.sum_le_sum hvy_i
        _ = (∑ i ∈ s, if 0 < crossMass (L i) then
              ((L i).e13 + (L i).e23) * ((L i).e14 + (L i).e24) / crossMass (L i) else 0) -
              (G1 Ltot + G2 Ltot) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hG1_eq, hG2_eq]
        _ ≤ (Ltot.e13 + Ltot.e23) * (Ltot.e14 + Ltot.e24) / M - (G1 Ltot + G2 Ltot) := by
            rw [← hr3_eq, ← hr4_eq, ← hM_eq] at hsup; linarith
        _ = Vy Ltot := by dsimp [Vy]; rw [if_neg hM0]
    have hVprod_ge : ∑ i ∈ s, vxF i * vyF i ≤ Vx Ltot * Vy Ltot := by
      have hsum_nn_x : 0 ≤ ∑ i ∈ s, vxF i := Finset.sum_nonneg hvxF_nn
      have hsum_nn_y : 0 ≤ ∑ i ∈ s, vyF i := Finset.sum_nonneg hvyF_nn
      have hsum_mul : ∑ i ∈ s, vxF i * vyF i ≤ (∑ i ∈ s, vxF i) * (∑ i ∈ s, vyF i) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j hj => hvyF_nn j hj) hi) (hvxF_nn i hi)
      exact hsum_mul.trans (mul_le_mul hVx_ge hVy_ge hsum_nn_y (hsum_nn_x.trans hVx_ge))
    have hC_ge : -(∑ i ∈ s, if 0 < crossMass (L i) then (hc (L i)) ^ 2 / crossMass (L i) else 0) ≤
        (2 + M) * C ^ 2 + 2 * hc Ltot * C := by
      have hsq : -((hc Ltot) ^ 2 / M) ≤ M * C ^ 2 + 2 * hc Ltot * C := by
        have hpos_sq : 0 ≤ M * (C + hc Ltot / M) ^ 2 := by positivity
        have heq : M * (C + hc Ltot / M) ^ 2 - (hc Ltot) ^ 2 / M = M * C ^ 2 + 2 * hc Ltot * C := by
          field_simp [hMpos.ne']; ring
        linarith
      have hcs' := hcs (fun i => hc (L i)) (fun i => crossMass (L i)) hM_nn
        (fun i hi hm0 => (hzero i hi hm0).2.2.2.2.2.1) (by rwa [← hM_eq])
      rw [← hhc_eq, ← hM_eq] at hcs'
      have h2C : 0 ≤ 2 * C ^ 2 := by positivity
      linarith
    have hpiece_sum : 0 ≤ ∑ i ∈ s,
        (vxF i * vyF i / (1 + M) + M * Bpoly (L i) x y - kappa (L i) -
          if 0 < crossMass (L i) then (hc (L i)) ^ 2 / crossMass (L i) else 0) := by
      refine Finset.sum_nonneg fun i hi => ?_
      by_cases hp : 0 < crossMass (L i)
      · have hle_M : crossMass (L i) ≤ M :=
          hM_eq ▸ Finset.single_le_sum hM_nn hi
        have := (hpos i hi hp).2.2 M x y hle_M hx0 hx1 hy0 hy1
        simpa [vxF, vyF, hi, hp] using this
      · have hm0 : crossMass (L i) = 0 := le_antisymm (not_lt.mp hp) (hM_nn i hi)
        obtain ⟨e1, e2, _, _, hB, _, hk⟩ := hzero i hi hm0
        simp only [vxF, vyF, hi, ↓reduceDIte, hp, ↓reduceIte, e1, e2, zero_mul, zero_div, sub_zero,
          zero_add]
        nlinarith [hB x y hx0 hx1 hy0 hy1]
    have hsum_expand :
        (∑ i ∈ s, (vxF i * vyF i / (1 + M) + M * Bpoly (L i) x y - kappa (L i) -
          if 0 < crossMass (L i) then (hc (L i)) ^ 2 / crossMass (L i) else 0)) =
        (∑ i ∈ s, vxF i * vyF i) / (1 + M) + M * Bpoly Ltot x y - kappa Ltot -
          ∑ i ∈ s, if 0 < crossMass (L i) then (hc (L i)) ^ 2 / crossMass (L i) else 0 := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        div_eq_mul_inv, ← Finset.sum_mul]
      rw [hB_eq, hkap_eq]
    rw [identity1 Ltot hsum_c1 hM0]
    have h1M : 0 < 1 + M := by linarith
    have hcomb : 0 ≤ (∑ i ∈ s, vxF i * vyF i) +
        (1 + M) * (M * Bpoly Ltot x y - kappa Ltot -
          ∑ i ∈ s, if 0 < crossMass (L i) then (hc (L i)) ^ 2 / crossMass (L i) else 0) := by
      have hm := mul_nonneg h1M.le (hsum_expand ▸ hpiece_sum)
      have heq : (1 + M) * ((∑ i ∈ s, vxF i * vyF i) / (1 + M) + M * Bpoly Ltot x y - kappa Ltot -
          ∑ i ∈ s, if 0 < crossMass (L i) then (hc (L i)) ^ 2 / crossMass (L i) else 0) =
        (∑ i ∈ s, vxF i * vyF i) +
        (1 + M) * (M * Bpoly Ltot x y - kappa Ltot -
          ∑ i ∈ s, if 0 < crossMass (L i) then (hc (L i)) ^ 2 / crossMass (L i) else 0) := by
        field_simp [h1M.ne']; ring
      linarith
    nlinarith

/-- Normalized Titov §3 core element for a private-vertex join `(1,2,h)+(3,4,h)`
    with `μ = L * R / (1 + L + R)`, `p = l₁/L`, `q = r₁/R`, `u = (T₁ - A₁*L)/(L*(1+L))`,
    `v = (T₂ - A₂*R)/(R*(1+R))`. -/
def joinNormP (μ p q u v : ℝ) : Part4 where
  c1  := 1
  e12 := -μ * u
  e34 := -μ * v
  e13 := μ * p * q
  e14 := μ * p * (1 - q)
  e23 := μ * (1 - p) * q
  e24 := μ * (1 - p) * (1 - q)
  t1  := μ * v * (1 - p)
  t2  := μ * v * p
  t3  := μ * u * (1 - q)
  t4  := μ * u * q
  r0  := -μ * u * v
  u   := μ * u * v

set_option maxHeartbeats 1200000 in
/-- **Titov §3 theorem**: the log of `joinNormP` is a `GoodPiece` whenever `0 ≤ μ`,
    `0 ≤ p, q ≤ 1`, and `U_x = p(1-p) - u ≥ 0`, `U_y = q(1-q) - v ≥ 0`. -/
theorem GoodPiece_joinNorm (μ p q u v : ℝ) (hμ : 0 ≤ μ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hUx : 0 ≤ p * (1 - p) - u) (hUy : 0 ≤ q * (1 - q) - v) :
    GoodPiece (logA (joinNormP μ p q u v)) := by
  set L := logA (joinNormP μ p q u v)
  set Ux := p * (1 - p) - u
  set Uy := q * (1 - q) - v
  set N := sub (joinNormP μ p q u v) one
  have hN : N = {
      e12 := -μ * u, e34 := -μ * v,
      e13 := μ * p * q, e14 := μ * p * (1 - q),
      e23 := μ * (1 - p) * q, e24 := μ * (1 - p) * (1 - q),
      t1 := μ * v * (1 - p), t2 := μ * v * p,
      t3 := μ * u * (1 - q), t4 := μ * u * q,
      r0 := -μ * u * v, u := μ * u * v } := by
    ext <;> dsimp [N, sub, joinNormP, one] <;> ring
  have hN2 : mul N N = {
      t1 := 2 * μ ^ 2 * (1 - p) * (q * (1 - q) * (1 - p) - v),
      t2 := 2 * μ ^ 2 * p * (q * (1 - q) * p - v),
      t3 := 2 * μ ^ 2 * (1 - q) * (p * (1 - p) * (1 - q) - u),
      t4 := 2 * μ ^ 2 * q * (p * (1 - p) * q - u),
      r0 := 2 * μ ^ 2 * u * v,
      rp := 2 * μ ^ 2 * p * (1 - p) * q * (1 - q),
      rm := 2 * μ ^ 2 * p * (1 - p) * q * (1 - q),
      u  := -2 * μ ^ 2 * (3 * u * v - 2 * u * q * (1 - q) - 2 * v * p * (1 - p)) } := by
    rw [hN]; ext <;> dsimp [mul] <;> ring
  have hN3 : mul (mul N N) N = { u := 6 * μ ^ 3 * Ux * Uy } := by
    rw [hN2, hN]; ext <;> dsimp [mul, Ux, Uy] <;> ring
  have hL_eq : L = {
      e12 := -μ * u, e34 := -μ * v,
      e13 := μ * p * q, e14 := μ * p * (1 - q),
      e23 := μ * (1 - p) * q, e24 := μ * (1 - p) * (1 - q),
      t1 := μ * (1 - p) * (v - μ * Uy) + μ ^ 2 * p * (1 - p) * q * (1 - q),
      t2 := μ * p * (v - μ * Uy) + μ ^ 2 * p * (1 - p) * q * (1 - q),
      t3 := μ * (1 - q) * (u - μ * Ux) + μ ^ 2 * p * (1 - p) * q * (1 - q),
      t4 := μ * q * (u - μ * Ux) + μ ^ 2 * p * (1 - p) * q * (1 - q),
      r0 := -μ * (1 + μ) * u * v,
      rp := -μ ^ 2 * p * (1 - p) * q * (1 - q),
      rm := -μ ^ 2 * p * (1 - p) * q * (1 - q),
      u  := μ * (1 + μ) * u * v + 2 * μ ^ 2 * ((1 + μ) * Ux * Uy - p * (1 - p) * q * (1 - q)) } := by
    change add (add N (smul (-1 / 2) (mul N N))) (smul (1 / 3) (mul (mul N N) N)) = _
    rw [hN3, hN2, hN]; ext <;> dsimp [add, smul, Ux, Uy] <;> ring
  have hc1 : L.c1 = 0 := logA_c1 rfl
  have he13 : L.e13 = μ * p * q := by rw [hL_eq]
  have he14 : L.e14 = μ * p * (1 - q) := by rw [hL_eq]
  have he23 : L.e23 = μ * (1 - p) * q := by rw [hL_eq]
  have he24 : L.e24 = μ * (1 - p) * (1 - q) := by rw [hL_eq]
  have hM : crossMass L = μ := by dsimp [crossMass]; rw [he13, he14, he23, he24]; ring
  have hhc : hc L = 0 := by dsimp [hc]; rw [hL_eq]; ring
  have hVx : Vx L = μ * (1 + μ) * Ux := by
    dsimp [Vx]; rw [hM]
    by_cases h0 : μ = 0
    · rw [if_pos h0]; dsimp [G3, G4]; rw [hL_eq, h0]; ring
    · rw [if_neg h0, he13, he14, he23, he24]
      dsimp [G3, G4, Ux]; rw [hL_eq]; dsimp [Ux]
      field_simp [h0]; ring
  have hVy : Vy L = μ * (1 + μ) * Uy := by
    dsimp [Vy]; rw [hM]
    by_cases h0 : μ = 0
    · rw [if_pos h0]; dsimp [G1, G2]; rw [hL_eq, h0]; ring
    · rw [if_neg h0, he13, he14, he23, he24]
      dsimp [G1, G2, Uy]; rw [hL_eq]; dsimp [Uy]
      field_simp [h0]; ring
  have hkap : kappa L = 2 * μ ^ 2 * (1 + μ) * Ux * Uy := by
    dsimp [kappa]; rw [hL_eq]; ring
  have hB (s t : ℝ) : Bpoly L s t =
      μ * ((s - p) ^ 2 * (t - q) ^ 2 +
        (1 + μ) * (Ux * (t - q) ^ 2 + Uy * (s - p) ^ 2 + Ux * Uy)) := by
    dsimp [Bpoly, G1, G2, G3, G4, Hc, hc]; rw [hL_eq]; dsimp [Ux, Uy]; ring
  refine ⟨hc1, by rw [he13]; positivity,
    by rw [he14]; exact mul_nonneg (mul_nonneg hμ hp0) (by linarith),
    by rw [he23]; exact mul_nonneg (mul_nonneg hμ (by linarith)) hq0,
    by rw [he24]; exact mul_nonneg (mul_nonneg hμ (by linarith)) (by linarith),
    μ * (1 + μ) * Ux, μ * (1 + μ) * Uy, by positivity, by positivity, ?_, ?_⟩
  · intro hM0
    rw [hM] at hM0
    refine ⟨by rw [hM0]; ring, by rw [hM0]; ring,
      by dsimp [G3, G4]; rw [hL_eq, hM0]; norm_num,
      by dsimp [G1, G2]; rw [hL_eq, hM0]; norm_num,
      fun s t _ _ _ _ => by rw [hB, hM0]; norm_num, hhc, by rw [hkap, hM0]; norm_num⟩
  · intro hMpos
    rw [hM] at hMpos ⊢
    refine ⟨hVx.ge, hVy.ge, fun z s t hz _ _ _ _ => ?_⟩
    rw [hB, hkap, hhc]
    have h1z : 0 < 1 + z := by linarith
    have hB_lb : μ * (1 + μ) * Ux * Uy ≤
        μ * ((s - p) ^ 2 * (t - q) ^ 2 +
          (1 + μ) * (Ux * (t - q) ^ 2 + Uy * (s - p) ^ 2 + Ux * Uy)) := by
      have : 0 ≤ (s - p) ^ 2 * (t - q) ^ 2 +
          (1 + μ) * (Ux * (t - q) ^ 2 + Uy * (s - p) ^ 2) := by positivity
      nlinarith
    have hz_term : z * (μ * (1 + μ) * Ux * Uy) ≤
        z * (μ * ((s - p) ^ 2 * (t - q) ^ 2 +
          (1 + μ) * (Ux * (t - q) ^ 2 + Uy * (s - p) ^ 2 + Ux * Uy))) :=
      mul_le_mul_of_nonneg_left hB_lb (by linarith)
    have hcore : 0 ≤ (μ * (1 + μ) * Ux) * (μ * (1 + μ) * Uy) / (1 + z) +
        z * (μ * (1 + μ) * Ux * Uy) - 2 * μ ^ 2 * (1 + μ) * Ux * Uy := by
      have heq : (μ * (1 + μ) * Ux) * (μ * (1 + μ) * Uy) / (1 + z) +
          z * (μ * (1 + μ) * Ux * Uy) - 2 * μ ^ 2 * (1 + μ) * Ux * Uy =
          μ * (1 + μ) * Ux * Uy * (z - μ) * (1 + z - μ) / (1 + z) := by
        field_simp [h1z.ne']; ring
      rw [heq]
      have hnum : 0 ≤ μ * (1 + μ) * Ux * Uy * (z - μ) * (1 + z - μ) := by
        have h1 : 0 ≤ z - μ := by linarith
        have h2 : 0 ≤ 1 + z - μ := by linarith
        positivity
      exact div_nonneg hnum h1z.le
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero] at *
    linarith

/-- Exact factorization of the raw private-vertex join of two normalized 3-terminal
    networks `(1, A₁, l₁, l₂, T₁)` on `(1,2,h)` and `(1, A₂, r₁, r₂, T₂)` on `(3,4,h)`. -/
def rawJoin (A₁ l₁ l₂ T₁ A₂ r₁ r₂ T₂ : ℝ) : Part4 where
  c1  := 1 + l₁ + l₂ + r₁ + r₂
  e12 := A₁ * (1 + r₁ + r₂) + T₁
  e34 := A₂ * (1 + l₁ + l₂) + T₂
  e13 := l₁ * r₁
  e14 := l₁ * r₂
  e23 := l₂ * r₁
  e24 := l₂ * r₂
  t1  := l₂ * T₂
  t2  := l₁ * T₂
  t3  := r₂ * T₁
  t4  := r₁ * T₁
  r0  := A₁ * A₂ + A₁ * T₂ + T₁ * A₂
  u   := T₁ * T₂

set_option maxHeartbeats 1600000 in
theorem rawJoin_factor (A₁ l₁ l₂ T₁ A₂ r₁ r₂ T₂ : ℝ)
    (hL : l₁ + l₂ ≠ 0) (hR : r₁ + r₂ ≠ 0)
    (h1L : 1 + (l₁ + l₂) ≠ 0) (h1R : 1 + (r₁ + r₂) ≠ 0)
    (hZ : 1 + (l₁ + l₂) + (r₁ + r₂) ≠ 0) :
    let L := l₁ + l₂
    let R := r₁ + r₂
    let Z := 1 + L + R
    let c₁ := (T₁ - A₁ * L) / (1 + L)
    let c₂ := (T₂ - A₂ * R) / (1 + R)
    let μ := L * R / Z
    rawJoin A₁ l₁ l₂ T₁ A₂ r₁ r₂ T₂ =
      smul Z (mul (mul (add one (smul (A₁ + c₁) E12)) (add one (smul (A₂ + c₂) E34)))
        (joinNormP μ (l₁ / L) (r₁ / R) (c₁ / L) (c₂ / R))) := by
  intro L R Z c₁ c₂ μ
  ext <;> dsimp [rawJoin, joinNormP, smul, mul, add, one, E12, E34, μ, c₁, c₂, L, R, Z] <;>
    field_simp [hL, hR, hZ, h1L, h1R] <;> ring

/-- Exact `GoodPiece` theorem for a 3-terminal graph on `(a, b, h)` joined at a private
    vertex `h` to a 3-terminal graph on `(c, d, h)` — directly consuming `threeTerminal_linear`! -/
theorem GoodPiece_of_graph_join {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    (E₁ : List (WEdge V₁)) (hc₁ : cleanW E₁) (hw₁ : ∀ e ∈ E₁, 0 ≤ e.2.2)
    {a b h₁ : V₁} (hab : a ≠ b) (hah : a ≠ h₁) (hbh : b ≠ h₁)
    (E₂ : List (WEdge V₂)) (hc₂ : cleanW E₂) (hw₂ : ∀ e ∈ E₂, 0 ≤ e.2.2)
    {c d h₂ : V₂} (hcd : c ≠ d) (hch : c ≠ h₂) (hdh : d ≠ h₂) :
    let d₁  := threeMass E₁ a b h₁ (fun G => ¬ G.Reachable a b ∧ ¬ G.Reachable a h₁ ∧ ¬ G.Reachable b h₁)
    let A₁  := threeMass E₁ a b h₁ (fun G =>   G.Reachable a b ∧ ¬ G.Reachable a h₁)
    let l₁  := threeMass E₁ a b h₁ (fun G => ¬ G.Reachable a b ∧   G.Reachable a h₁)
    let l₂  := threeMass E₁ a b h₁ (fun G => ¬ G.Reachable a b ∧   G.Reachable b h₁)
    let T₁  := threeMass E₁ a b h₁ (fun G =>   G.Reachable a b ∧   G.Reachable a h₁)
    let d₂  := threeMass E₂ c d h₂ (fun G => ¬ G.Reachable c d ∧ ¬ G.Reachable c h₂ ∧ ¬ G.Reachable d h₂)
    let A₂  := threeMass E₂ c d h₂ (fun G =>   G.Reachable c d ∧ ¬ G.Reachable c h₂)
    let r₁  := threeMass E₂ c d h₂ (fun G => ¬ G.Reachable c d ∧   G.Reachable c h₂)
    let r₂  := threeMass E₂ c d h₂ (fun G => ¬ G.Reachable c d ∧   G.Reachable d h₂)
    let T₂  := threeMass E₂ c d h₂ (fun G =>   G.Reachable c d ∧   G.Reachable c h₂)
    0 < d₁ → 0 < d₂ →
    ∃ r12 r34 : ℝ, ∃ L : Part4, GoodPiece L ∧
      rawJoin (A₁ / d₁) (l₁ / d₁) (l₂ / d₁) (T₁ / d₁)
              (A₂ / d₂) (r₁ / d₂) (r₂ / d₂) (T₂ / d₂) =
        smul (1 + (l₁ + l₂) / d₁ + (r₁ + r₂) / d₂)
          (mul (mul (add one (smul r12 E12)) (add one (smul r34 E34))) (expA L)) := by
  intro d₁ A₁ l₁ l₂ T₁ d₂ A₂ r₁ r₂ T₂ hd₁ hd₂
  have hnn₁ (P : SimpleGraph V₁ → Prop) : 0 ≤ threeMass E₁ a b h₁ P :=
    Finset.sum_nonneg fun F _ => by
      split_ifs; exact Finset.prod_nonneg fun i _ => hw₁ (E₁.get i) (List.get_mem E₁ i); exact le_rfl
  have hnn₂ (P : SimpleGraph V₂ → Prop) : 0 ≤ threeMass E₂ c d h₂ P :=
    Finset.sum_nonneg fun F _ => by
      split_ifs; exact Finset.prod_nonneg fun i _ => hw₂ (E₂.get i) (List.get_mem E₂ i); exact le_rfl
  have hl1_nn : 0 ≤ l₁ := hnn₁ _
  have hl2_nn : 0 ≤ l₂ := hnn₁ _
  have hr1_nn : 0 ≤ r₁ := hnn₂ _
  have hr2_nn : 0 ≤ r₂ := hnn₂ _
  set L1 := (l₁ + l₂) / d₁
  set R2 := (r₁ + r₂) / d₂
  have hL1_nn : 0 ≤ L1 := div_nonneg (add_nonneg hl1_nn hl2_nn) hd₁.le
  have hR2_nn : 0 ≤ R2 := div_nonneg (add_nonneg hr1_nn hr2_nn) hd₂.le
  by_cases hL0 : l₁ + l₂ = 0
  · have hl1_0 : l₁ = 0 := by linarith
    have hl2_0 : l₂ = 0 := by linarith
    have hlin₁ := threeTerminal_ineq E₁ hc₁ hw₁ hab hah hbh
    dsimp only at hlin₁
    have hT1_0 : T₁ = 0 := by
      have : (d₁ * T₁) ^ 2 ≤ 0 := by
        rw [show threeMass E₁ a b h₁ (fun G => ¬G.Reachable a b ∧ G.Reachable a h₁) = l₁ from rfl,
            show threeMass E₁ a b h₁ (fun G => ¬G.Reachable a b ∧ G.Reachable b h₁) = l₂ from rfl,
            hl1_0, hl2_0] at hlin₁
        nlinarith
      have : d₁ * T₁ = 0 := by nlinarith [sq_nonneg (d₁ * T₁)]
      exact (mul_eq_zero.mp this).resolve_left hd₁.ne'
    refine ⟨A₁ / d₁, (A₂ / d₂ + T₂ / d₂) / (1 + R2), zero, GoodPiece_zero, ?_⟩
    have h1R_ne : 1 + R2 ≠ 0 := by linarith
    have hR2_def : r₁ / d₂ + r₂ / d₂ = R2 := by dsimp [R2]; ring
    have hL1_0 : L1 = 0 := by dsimp [L1]; rw [hl1_0, hl2_0]; ring
    rw [expA_zero, mul_one, hL1_0]
    ext <;> dsimp [rawJoin, smul, mul, add, one, E12, E34]
    all_goals
      try (simp only [hl1_0, hl2_0, hT1_0, zero_div, add_zero, zero_mul, mul_zero])
      try (rw [show r₁ / d₂ + r₂ / d₂ = R2 from hR2_def])
      try (field_simp [h1R_ne]; dsimp only [R2]; field_simp [hd₂.ne']; ring)
      try ring
  by_cases hR0 : r₁ + r₂ = 0
  · have hr1_0 : r₁ = 0 := by linarith
    have hr2_0 : r₂ = 0 := by linarith
    have hlin₂ := threeTerminal_ineq E₂ hc₂ hw₂ hcd hch hdh
    dsimp only at hlin₂
    have hT2_0 : T₂ = 0 := by
      have : (d₂ * T₂) ^ 2 ≤ 0 := by
        rw [show threeMass E₂ c d h₂ (fun G => ¬G.Reachable c d ∧ G.Reachable c h₂) = r₁ from rfl,
            show threeMass E₂ c d h₂ (fun G => ¬G.Reachable c d ∧ G.Reachable d h₂) = r₂ from rfl,
            hr1_0, hr2_0] at hlin₂
        nlinarith
      have : d₂ * T₂ = 0 := by nlinarith [sq_nonneg (d₂ * T₂)]
      exact (mul_eq_zero.mp this).resolve_left hd₂.ne'
    refine ⟨(A₁ / d₁ + T₁ / d₁) / (1 + L1), A₂ / d₂, zero, GoodPiece_zero, ?_⟩
    have h1L_ne : 1 + L1 ≠ 0 := by linarith
    have hL1_def : l₁ / d₁ + l₂ / d₁ = L1 := by dsimp [L1]; ring
    have hR2_0 : R2 = 0 := by dsimp [R2]; rw [hr1_0, hr2_0]; ring
    rw [expA_zero, mul_one, hR2_0]
    ext <;> dsimp [rawJoin, smul, mul, add, one, E12, E34]
    all_goals
      try (simp only [hr1_0, hr2_0, hT2_0, zero_div, add_zero, zero_mul, mul_zero])
      try (rw [show l₁ / d₁ + l₂ / d₁ = L1 from hL1_def])
      try (field_simp [h1L_ne]; dsimp only [L1]; field_simp [hd₁.ne']; ring)
      try ring
  have hL_pos : 0 < l₁ + l₂ := lt_of_le_of_ne (add_nonneg hl1_nn hl2_nn) (Ne.symm hL0)
  have hR_pos : 0 < r₁ + r₂ := lt_of_le_of_ne (add_nonneg hr1_nn hr2_nn) (Ne.symm hR0)
  have hL1_pos : 0 < L1 := div_pos hL_pos hd₁
  have hR2_pos : 0 < R2 := div_pos hR_pos hd₂
  have hZ_pos : 0 < 1 + L1 + R2 := by linarith
  have hlin₁ := threeTerminal_linear E₁ hc₁ hw₁ hab hah hbh
  have hlin₂ := threeTerminal_linear E₂ hc₂ hw₂ hcd hch hdh
  dsimp only at hlin₁ hlin₂
  set c₁ := (T₁ / d₁ - (A₁ / d₁) * L1) / (1 + L1)
  set c₂ := (T₂ / d₂ - (A₂ / d₂) * R2) / (1 + R2)
  set p := (l₁ / d₁) / L1
  set q := (r₁ / d₂) / R2
  set u := c₁ / L1
  set v := c₂ / R2
  set μ := L1 * R2 / (1 + L1 + R2)
  have hUx : 0 ≤ p * (1 - p) - u := by
    have h1L : 0 < 1 + L1 := by linarith
    have heq : p * (1 - p) - u =
        (d₁ * l₁ * l₂ - (l₁ + l₂) * (d₁ * T₁ - A₁ * (l₁ + l₂) - l₁ * l₂)) /
          ((l₁ + l₂) ^ 2 * (d₁ + l₁ + l₂)) := by
      dsimp only [p, u, c₁, L1]
      field_simp [hd₁.ne', hL_pos.ne', h1L.ne']; ring
    rw [heq]
    exact div_nonneg (by linarith) (by positivity)
  have hUy : 0 ≤ q * (1 - q) - v := by
    have h1R : 0 < 1 + R2 := by linarith
    have heq : q * (1 - q) - v =
        (d₂ * r₁ * r₂ - (r₁ + r₂) * (d₂ * T₂ - A₂ * (r₁ + r₂) - r₁ * r₂)) /
          ((r₁ + r₂) ^ 2 * (d₂ + r₁ + r₂)) := by
      dsimp only [q, v, c₂, R2]
      field_simp [hd₂.ne', hR_pos.ne', h1R.ne']; ring
    rw [heq]
    exact div_nonneg (by linarith) (by positivity)
  have hp0 : 0 ≤ p := div_nonneg (div_nonneg hl1_nn hd₁.le) hL1_pos.le
  have hp1 : p ≤ 1 := (div_le_one hL1_pos).mpr (by dsimp [L1]; exact div_le_div_of_nonneg_right (by linarith) hd₁.le)
  have hq0 : 0 ≤ q := div_nonneg (div_nonneg hr1_nn hd₂.le) hR2_pos.le
  have hq1 : q ≤ 1 := (div_le_one hR2_pos).mpr (by dsimp [R2]; exact div_le_div_of_nonneg_right (by linarith) hd₂.le)
  have hμ_nn : 0 ≤ μ := div_nonneg (mul_nonneg hL1_nn hR2_nn) hZ_pos.le
  refine ⟨A₁ / d₁ + c₁, A₂ / d₂ + c₂, logA (joinNormP μ p q u v),
    GoodPiece_joinNorm μ p q u v hμ_nn hp0 hp1 hq0 hq1 hUx hUy, ?_⟩
  rw [expA_logA rfl]
  have h1L_ne : 1 + L1 ≠ 0 := by linarith
  have h1R_ne : 1 + R2 ≠ 0 := by linarith
  have hL1_def : l₁ / d₁ + l₂ / d₁ = L1 := by dsimp [L1]; ring
  have hR2_def : r₁ / d₂ + r₂ / d₂ = R2 := by dsimp [R2]; ring
  have hfac := rawJoin_factor (A₁ / d₁) (l₁ / d₁) (l₂ / d₁) (T₁ / d₁)
    (A₂ / d₂) (r₁ / d₂) (r₂ / d₂) (T₂ / d₂)
    (by rw [hL1_def]; exact hL1_pos.ne')
    (by rw [hR2_def]; exact hR2_pos.ne')
    (by rw [hL1_def]; exact h1L_ne)
    (by rw [hR2_def]; exact h1R_ne)
    (by rw [hL1_def, hR2_def]; exact hZ_pos.ne')
  dsimp only at hfac
  simpa only [hL1_def, hR2_def] using hfac

/-- Normalized Titov §3 element for a 3-terminal piece on `{1, 2, 3}` (missing terminal 4). -/
def triNormP123 (l₁ l₂ c₁ : ℝ) : Part4 where
  c1  := 1
  e12 := -c₁
  e13 := l₁
  e23 := l₂
  t4  := c₁

/-- Raw normalized 3-terminal piece on `{1, 2, 3}` with masses `(1, A, l₁, l₂, T)`. -/
def rawTri123 (A l₁ l₂ T : ℝ) : Part4 where
  c1  := 1
  e12 := A
  e13 := l₁
  e23 := l₂
  t4  := T

theorem GoodPiece_triNorm123 (l₁ l₂ c₁ : ℝ) (hl1 : 0 ≤ l₁) (hl2 : 0 ≤ l₂)
    (h0c : l₁ + l₂ = 0 → c₁ = 0)
    (hUx : 0 ≤ l₁ * l₂ - (l₁ + l₂) * c₁) :
    GoodPiece (logA (triNormP123 l₁ l₂ c₁)) := by
  set L := logA (triNormP123 l₁ l₂ c₁)
  set μ := l₁ + l₂
  set N := sub (triNormP123 l₁ l₂ c₁) one
  have hN : N = { e12 := -c₁, e13 := l₁, e23 := l₂, t4 := c₁ } := by
    ext <;> dsimp [N, sub, triNormP123, one] <;> ring
  have hN2 : mul N N = { t4 := 2 * (l₁ * l₂ - c₁ * (l₁ + l₂)) } := by
    rw [hN]; ext <;> dsimp [mul] <;> ring
  have hN3 : mul (mul N N) N = zero := by
    rw [hN2, hN]; ext <;> dsimp [mul, zero] <;> ring
  have hL_eq : L = { e12 := -c₁, e13 := l₁, e23 := l₂, t4 := c₁ * (1 + μ) - l₁ * l₂ } := by
    change add (add N (smul (-1 / 2) (mul N N))) (smul (1 / 3) (mul (mul N N) N)) = _
    rw [hN3, hN2, hN]; ext <;> dsimp [add, smul, zero, μ] <;> ring
  have hc1 : L.c1 = 0 := logA_c1 rfl
  have he13 : L.e13 = l₁ := by rw [hL_eq]
  have he14 : L.e14 = 0 := by rw [hL_eq]
  have he23 : L.e23 = l₂ := by rw [hL_eq]
  have he24 : L.e24 = 0 := by rw [hL_eq]
  have hM : crossMass L = μ := by dsimp [crossMass, μ]; rw [he13, he14, he23, he24]; ring
  have hhc : hc L = 0 := by dsimp [hc]; rw [hL_eq]; ring
  have hkap : kappa L = 0 := by dsimp [kappa]; rw [hL_eq]; ring
  have hVy : Vy L = 0 := by
    dsimp [Vy]; rw [hM]
    by_cases h0 : μ = 0
    · rw [if_pos h0]; dsimp [G1, G2]; rw [hL_eq]; ring
    · rw [if_neg h0, he13, he14, he23, he24]
      dsimp [G1, G2]; rw [hL_eq]; field_simp [h0]; ring
  have hB (s t : ℝ) : Bpoly L s t =
      (1 - t) ^ 2 * (l₁ * (1 - s) ^ 2 + l₂ * s ^ 2 + l₁ * l₂ - (1 + μ) * c₁) := by
    dsimp [Bpoly, G1, G2, G3, G4, Hc, hc]; rw [hL_eq]; dsimp [μ]; ring
  have hB_nn (s t : ℝ) : 0 ≤ Bpoly L s t := by
    rw [hB]
    have hinner : 0 ≤ l₁ * (1 - s) ^ 2 + l₂ * s ^ 2 + l₁ * l₂ - (1 + μ) * c₁ := by
      by_cases h0 : μ = 0
      · have h10 : l₁ = 0 := by dsimp [μ] at h0; linarith
        have h20 : l₂ = 0 := by dsimp [μ] at h0; linarith
        rw [h10, h20, h0, h0c h0]; norm_num
      · have hμp : 0 < μ := lt_of_le_of_ne (add_nonneg hl1 hl2) (Ne.symm h0)
        have heq : μ * (l₁ * (1 - s) ^ 2 + l₂ * s ^ 2 + l₁ * l₂ - (1 + μ) * c₁) =
            (μ * s - l₁) ^ 2 + (1 + μ) * (l₁ * l₂ - μ * c₁) := by
          dsimp [μ]; ring
        have hrhs : 0 ≤ (μ * s - l₁) ^ 2 + (1 + μ) * (l₁ * l₂ - μ * c₁) := by
          have : 0 ≤ 1 + μ := by linarith
          nlinarith [sq_nonneg (μ * s - l₁)]
        nlinarith
    exact mul_nonneg (sq_nonneg _) hinner
  refine ⟨hc1, by rw [he13]; exact hl1, by rw [he14], by rw [he23]; exact hl2, by rw [he24],
    0, 0, le_rfl, le_rfl, ?_, ?_⟩
  · intro hM0
    rw [hM] at hM0
    have h10 : l₁ = 0 := by dsimp [μ] at hM0; linarith
    have h20 : l₂ = 0 := by dsimp [μ] at hM0; linarith
    refine ⟨rfl, rfl, ?_, ?_, fun s t _ _ _ _ => hB_nn s t, hhc, by rw [hkap]⟩
    · dsimp [G3, G4]; rw [hL_eq, h10, h20, h0c hM0]; norm_num
    · dsimp [G1, G2]; rw [hL_eq]; norm_num
  · intro hMpos
    rw [hM] at hMpos ⊢
    refine ⟨?_, hVy.ge, fun z s t hz _ _ _ _ => ?_⟩
    · have hVx_eq : Vx L = (1 + μ) * (l₁ * l₂ - μ * c₁) / μ := by
        have ht3 : L.t3 = 0 := by rw [hL_eq]
        have ht4 : L.t4 = c₁ * (1 + μ) - l₁ * l₂ := by rw [hL_eq]
        have hrp : L.rp = 0 := by rw [hL_eq]
        have hrm : L.rm = 0 := by rw [hL_eq]
        dsimp [Vx]; rw [hM, if_neg hMpos.ne', he13, he14, he23, he24]
        dsimp [G3, G4]; rw [ht3, ht4, hrp, hrm]
        dsimp [μ] at hMpos ⊢; field_simp [hMpos.ne']; ring
      rw [hVx_eq]
      exact div_nonneg (mul_nonneg (by linarith) hUx) hMpos.le
    · rw [hkap, hhc]
      simp only [zero_mul, zero_div, sub_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      exact mul_nonneg (by linarith) (hB_nn s t)

/-- **Graph 3-terminal piece theorem** on `{0, 1, 2}` (missing terminal 3):
    directly consumes `threeTerminal_ineq` and `threeTerminal_linear`. -/
theorem GoodPiece_of_graph_tri123 {V : Type*} [Fintype V] [DecidableEq V]
    (E : List (WEdge V)) (hc : cleanW E) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    {a b h : V} (hab : a ≠ b) (hah : a ≠ h) (hbh : b ≠ h) :
    let d  := threeMass E a b h (fun G => ¬ G.Reachable a b ∧ ¬ G.Reachable a h ∧ ¬ G.Reachable b h)
    let A  := threeMass E a b h (fun G =>   G.Reachable a b ∧ ¬ G.Reachable a h)
    let l₁ := threeMass E a b h (fun G => ¬ G.Reachable a b ∧   G.Reachable a h)
    let l₂ := threeMass E a b h (fun G => ¬ G.Reachable a b ∧   G.Reachable b h)
    let T  := threeMass E a b h (fun G =>   G.Reachable a b ∧   G.Reachable a h)
    0 < d →
    ∃ r12 : ℝ, ∃ L : Part4, GoodPiece L ∧
      rawTri123 (A / d) (l₁ / d) (l₂ / d) (T / d) =
        mul (add one (smul r12 E12)) (expA L) := by
  intro d A l₁ l₂ T hd
  have hnn (P : SimpleGraph V → Prop) : 0 ≤ threeMass E a b h P :=
    Finset.sum_nonneg fun F _ => by
      split_ifs; exact Finset.prod_nonneg fun i _ => hw (E.get i) (List.get_mem E i); exact le_rfl
  have hl1_nn : 0 ≤ l₁ := hnn _
  have hl2_nn : 0 ≤ l₂ := hnn _
  by_cases hL0 : l₁ + l₂ = 0
  · have hl1_0 : l₁ = 0 := by linarith
    have hl2_0 : l₂ = 0 := by linarith
    have hineq := threeTerminal_ineq E hc hw hab hah hbh
    dsimp only at hineq
    have hT0 : T = 0 := by
      have : (d * T) ^ 2 ≤ 0 := by
        rw [show threeMass E a b h (fun G => ¬G.Reachable a b ∧ G.Reachable a h) = l₁ from rfl,
            show threeMass E a b h (fun G => ¬G.Reachable a b ∧ G.Reachable b h) = l₂ from rfl,
            hl1_0, hl2_0] at hineq
        nlinarith
      have : d * T = 0 := by nlinarith [sq_nonneg (d * T)]
      exact (mul_eq_zero.mp this).resolve_left hd.ne'
    refine ⟨A / d, zero, GoodPiece_zero, ?_⟩
    rw [expA_zero, mul_one, hl1_0, hl2_0, hT0]
    simp only [zero_div]
    ext <;> dsimp [rawTri123, mul, add, smul, one, E12] <;> ring
  · have hL_pos : 0 < l₁ + l₂ := lt_of_le_of_ne (add_nonneg hl1_nn hl2_nn) (Ne.symm hL0)
    have hlin := threeTerminal_linear E hc hw hab hah hbh
    dsimp only at hlin
    set L1 := (l₁ + l₂) / d
    set c₁ := (T / d - (A / d) * L1) / (1 + L1)
    have h1L : 0 < 1 + L1 := by
      have : 0 ≤ L1 := div_nonneg hL_pos.le hd.le; linarith
    have hUx : 0 ≤ (l₁ / d) * (l₂ / d) - (l₁ / d + l₂ / d) * c₁ := by
      have heq : (l₁ / d) * (l₂ / d) - (l₁ / d + l₂ / d) * c₁ =
          (d * l₁ * l₂ - (l₁ + l₂) * (d * T - A * (l₁ + l₂) - l₁ * l₂)) /
            (d ^ 2 * (d + l₁ + l₂)) := by
        dsimp only [c₁, L1]
        field_simp [hd.ne', h1L.ne']; ring
      rw [heq]
      exact div_nonneg (by linarith) (by positivity)
    refine ⟨A / d + c₁, logA (triNormP123 (l₁ / d) (l₂ / d) c₁),
      GoodPiece_triNorm123 (l₁ / d) (l₂ / d) c₁ (div_nonneg hl1_nn hd.le) (div_nonneg hl2_nn hd.le)
        (fun hsum => by
          have : L1 = 0 := by dsimp [L1]; rw [add_div]; linarith
          linarith [div_pos hL_pos hd]) hUx, ?_⟩
    rw [expA_logA rfl]
    ext <;> dsimp [rawTri123, triNormP123, mul, add, smul, one, E12, c₁, L1] <;>
      field_simp [hd.ne', h1L.ne'] <;> ring

/-- **Titov #1032 / Schubr Theorem 2 (algebraic assembly)**:
    any finite product of arbitrary `(1,2)`-pieces, `(3,4)`-pieces, and `GoodPiece`
    exponentials has `Delta ≥ 0`. -/
theorem Delta_mixture_nonneg {ι : Type*} (s : Finset ι) (L : ι → Part4)
    (r12 r34 : ℝ) (hgood : ∀ i ∈ s, GoodPiece (L i)) :
    0 ≤ Delta (mul (mul (add one (smul r12 E12)) (add one (smul r34 E34)))
      (expA (sumA s L))) := by
  rw [mul_assoc, Delta_mul_E12, Delta_mul_E34]
  exact Delta_prod_good s L hgood

end

end Part4

end ForestStability
