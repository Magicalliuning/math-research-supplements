import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Matrix.Rank

/- Module ZetaBounds -/







/-! Exact real arithmetic for the four closed intervals of Z2A1.
The parameter t is the positive root of t² = 2. -/
namespace Zeta2

theorem radical_range {t : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2) :
    73 / 52 < t ∧ t < 10 / 7 := by
  constructor
  · apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 73 / 52) ht.le).mp
    rw [ht2]
    norm_num
  · apply (sq_lt_sq₀ ht.le (by norm_num : (0 : ℝ) ≤ 10 / 7)).mp
    rw [ht2]
    norm_num

theorem knot_order {t : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2) :
    0 < t - 1 ∧ t - 1 < t / 2 ∧ t / 2 < 1 ∧ 1 < t := by
  obtain ⟨a, b⟩ := radical_range ht ht2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem weight_identity {t : ℝ} (ht2 : t ^ 2 = 2) (x : ℝ) :
    1 / 2 - x * (t - x) = (x - t / 2) ^ 2 := by
  linarith only [ht2]

theorem weight_le {t : ℝ} (ht2 : t ^ 2 = 2) (x : ℝ) :
    x * (t - x) ≤ 1 / 2 := by
  linarith only [weight_identity ht2 x, sq_nonneg (x - t / 2)]

theorem weight_eq {t x : ℝ} (ht2 : t ^ 2 = 2) :
    x * (t - x) = 1 / 2 ↔ x = t / 2 := by
  rw [← sub_eq_zero, ← neg_sub, neg_eq_zero, weight_identity ht2, sq_eq_zero_iff, sub_eq_zero]

theorem split_constants {t : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2) :
    t * (t / 4) = 1 / 2 ∧ (2 - t) / 4 * (1 - (2 - t) / 4) = (t / 4) ^ 2 ∧
    1 / 8 < (2 - t) / 4 ∧ (2 - t) / 4 < 1 / 2 := by
  obtain ⟨_, b⟩ := radical_range ht ht2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem outer_factor {t : ℝ} (ht2 : t ^ 2 = 2) (x : ℝ) :
    (1 - t / 2) * (1 + x) - x * (t - x) = (x - (t - 1)) * (x - t / 2) := by
  linarith only [ht2]

theorem outer_bound {t x : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2) (hx : 0 ≤ x)
    (ho : x ≤ t - 1 ∨ t / 2 ≤ x) :
    x * (t - x) / (1 + x) ≤ (2 - t) / 2 := by
  obtain ⟨_, h, _, _⟩ := knot_order ht ht2
  have m : 0 ≤ (x - (t - 1)) * (x - t / 2) := by
    rcases ho with h₁ | h₂
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  apply (div_le_iff₀ (by linarith : 0 < 1 + x)).mpr
  linarith only [m, outer_factor ht2 x]

theorem middle_square {t : ℝ} (ht2 : t ^ 2 = 2) (x : ℝ) :
    52 * (4 * (1 + x) - 13 * (x * (t - x))) =
      (26 * x + 4 - 13 * t) ^ 2 + (104 * t - 146) := by
  linarith only [ht2]

theorem middle_bound {t x : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2) (hx : 0 ≤ x) :
    x * (t - x) / (1 + x) < 4 / 13 := by
  apply (div_lt_iff₀ (by linarith : 0 < 1 + x)).mpr
  linarith only [middle_square ht2 x, (radical_range ht ht2).1,
    sq_nonneg (26 * x + 4 - 13 * t)]

theorem outer_det {t : ℝ} (ht2 : t ^ 2 = 2) :
    (1 - (2 - t) / 2) * (1 - (1 - 0) * ((2 - t) / 2)) = 1 / 2 := by
  linarith only [ht2]

theorem middle_det :
    ((1 : ℝ) - 4 / 13) * (1 - (1 - 1 / 8) * (4 / 13)) = 1 / 2 + 1 / 169 := by
  norm_num

theorem middle_schur {t x : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2) (hx : x ≤ t / 2) :
    (1 + x) / 2 ≤ 6 / 7 ∧ (1 / 8) / (1 - 1 / 8) ≤ 1 - (1 + x) / 2 := by
  have h := (radical_range ht ht2).2
  constructor <;> norm_num <;> linarith

theorem middle_bonus {t x : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2)
    (ha : t - 1 ≤ x) :
    (1 / 8) * (t - x) ≤ (t / 4) * x := by
  have h := (split_constants ht ht2).2.2.1
  have p := mul_nonneg ht.le (sub_nonneg.mpr ha)
  linarith only [p, ha, h, ht2]

theorem det_transfer {l h u : ℝ} (hl : l ≤ 1) (hu : u ≤ 1 / 2) (hhu : h ≤ u)
    (h0 : 0 ≤ l) :
    (1 - u) * (1 - (1 - l) * u) ≤ (1 - h) * (1 - (1 - l) * h) := by
  have pos : 0 ≤ 1 - l := by linarith
  have lim := mul_le_mul_of_nonneg_left hu pos
  exact mul_le_mul (by linarith)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hhu pos) 1)
    (by linarith) (by linarith)

theorem sharp_obstruction {t y : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2) (h : t < y) :
    4 - 2 * y ^ 2 < 0 ∧ 1 - y / t < 0 := by
  have sq := (sq_lt_sq₀ ht.le (le_trans ht.le h.le)).mpr h
  exact ⟨by linarith, sub_neg.mpr ((one_lt_div ht).mpr h)⟩

end Zeta2

#print axioms Zeta2.radical_range
#print axioms Zeta2.knot_order
#print axioms Zeta2.weight_identity
#print axioms Zeta2.weight_le
#print axioms Zeta2.weight_eq
#print axioms Zeta2.split_constants
#print axioms Zeta2.outer_factor
#print axioms Zeta2.outer_bound
#print axioms Zeta2.middle_square
#print axioms Zeta2.middle_bound
#print axioms Zeta2.outer_det
#print axioms Zeta2.middle_det
#print axioms Zeta2.middle_schur
#print axioms Zeta2.middle_bonus
#print axioms Zeta2.det_transfer
#print axioms Zeta2.sharp_obstruction


/- Module ZetaCertificate -/


/-! A bounded reader for the Z2A1 proof tree and its real-valued semantics.
Bytes are natural numbers. The reader checks their range and the final cursor.
The signed interpretation is used only for the numerator coefficients. -/
namespace Zeta2

inductive Node where
  | leaf (l a b d : ℕ)
  | direct
  | split (i : ℕ) (left right : Node)
  deriving DecidableEq

def encode : Node → List ℕ
  | .leaf l a b d => [76, l, a, b, d]
  | .direct => [68]
  | .split i p q => [83, i] ++ encode p ++ encode q

def readNode : ℕ → List ℕ → Option (Node × List ℕ)
  | 0, _ => none
  | _ + 1, 68 :: xs => some (.direct, xs)
  | _ + 1, 76 :: l :: a :: b :: d :: xs => some (.leaf l a b d, xs)
  | n + 1, 83 :: i :: xs => do
    let (p, ys) ← readNode n xs
    let (q, zs) ← readNode n ys
    return (.split i p q, zs)
  | _ + 1, _ => none

def magic : List ℕ := [90, 50, 65, 49, 10]

/-- At most three interior knots can occur along a branch. -/
def decode (bs : List ℕ) : Option Node := do
  if bs.take 5 ≠ magic ∨ ¬bs.all (fun b => decide (b < 256)) then none
  else
    let (p, tail) ← readNode 4 (bs.drop 5)
    if tail = [] ∧ magic ++ encode p = bs then some p else none

def outer : Node := .leaf 0 2 255 2
def middle : Node := .leaf 1 4 0 13
def plan : Node := .split 2 (.split 1 outer middle) (.split 3 outer .direct)

def rawBytes : List ℕ :=
  [90, 50, 65, 49, 10, 83, 2, 83, 1, 76, 0, 2, 255, 2, 76, 1, 4, 0, 13,
   83, 3, 76, 0, 2, 255, 2, 68]

theorem parse_bytes : decode rawBytes = some plan := by rfl

theorem serialized {bs : List ℕ} {p : Node} (hp : decode bs = some p) :
    bs = magic ++ encode p := by
  unfold decode at hp
  split at hp
  · contradiction
  · cases h : readNode 4 (bs.drop 5) with
    | none => simp [h] at hp
    | some pair =>
      obtain ⟨q, rest⟩ := pair
      simp [h] at hp
      rcases hp with ⟨⟨_, he⟩, rfl⟩
      exact he.symm

theorem parse_exact (bs : List ℕ) : decode bs = some plan ↔ bs = rawBytes := by
  constructor
  · exact fun h => (serialized h).trans (serialized parse_bytes).symm
  · rintro rfl
    exact parse_bytes

def signed (a : ℕ) : ℤ := if a < 128 then (a : ℤ) else (a : ℤ) - 256

noncomputable def cut (t : ℝ) : ℕ → ℝ
  | 1 => t - 1
  | 2 => t / 2
  | 3 => 1
  | _ => 0

structure Regular (t x l : ℝ) : Prop where
  lo : 0 ≤ l
  hi : l < 1
  det : 1 / 2 ≤ (1 - x * (t - x) / (1 + x)) *
      (1 - (1 - l) * (x * (t - x) / (1 + x)))
  schur : l / (1 - l) ≤ 1 - (1 + x) / 2
  mass : l ≤ (2 - t) / 4
  bonus : l * (t - x) ≤ t / 4 * x

structure Leaf (t x l u : ℝ) : Prop where
  lo : 0 ≤ l
  hi : l < 1
  lower : 0 ≤ u
  upper : u ≤ 1 / 2
  bound : x * (t - x) / (1 + x) ≤ u
  det : 1 / 2 ≤ (1 - u) * (1 - (1 - l) * u)
  schur : l / (1 - l) ≤ 1 - (1 + x) / 2
  mass : l ≤ (2 - t) / 4
  bonus : l * (t - x) ≤ t / 4 * x

theorem leaf_regular {t x l u : ℝ} (hc : Leaf t x l u) : Regular t x l :=
  ⟨hc.lo, hc.hi, hc.det.trans (det_transfer hc.hi.le hc.upper hc.bound hc.lo),
    hc.schur, hc.mass, hc.bonus⟩

/-- A semantic certificate checks domains, ranges and *all* points on each leaf. -/
def Valid (t a b : ℝ) : Node → Prop
  | .direct => 1 ≤ a ∧ a < b ∧ b ≤ t
  | .leaf l m n d =>
    0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ l < 8 ∧ |signed m| ≤ 16 ∧ |signed n| ≤ 16 ∧
    0 < d ∧ d ≤ 16 ∧ ∀ x : ℝ, a ≤ x → x ≤ b →
      Leaf t x ((l : ℝ) / 8) (((signed m : ℝ) + (signed n : ℝ) * t) / d)
  | .split i p q => 0 < i ∧ i < 4 ∧ a < cut t i ∧ cut t i < b ∧
      Valid t a (cut t i) p ∧ Valid t (cut t i) b q

/-- The two shared knots adjacent to the middle leaf go to that leaf. -/
noncomputable def choose (t x : ℝ) : Node → ℝ
  | .direct => 0
  | .leaf l _ _ _ => (l : ℝ) / 8
  | .split i p q =>
    if x < cut t i ∨ (x = cut t i ∧ i ≠ 1) then choose t x p else choose t x q

theorem cover {t a b x : ℝ} {p : Node}
    (hv : Valid t a b p) (ha : a ≤ x) (hb : x ≤ b) :
    (x ≤ 1 ∧ Regular t x (choose t x p)) ∨ (1 ≤ x ∧ choose t x p = 0) := by
  induction p generalizing a b with
  | direct =>
    rw [Valid] at hv
    exact Or.inr ⟨hv.1.trans ha, by rw [choose]⟩
  | leaf l m n d =>
    rw [Valid] at hv
    obtain ⟨_, _, b1, _, _, _, _, _, h⟩ := hv
    rw [choose]
    exact Or.inl ⟨hb.trans b1, leaf_regular (h x ha hb)⟩
  | split i p q hp hq =>
    rw [Valid] at hv
    obtain ⟨_, _, _, _, h₁, h₂⟩ := hv
    rw [choose]
    split
    · next h =>
        exact hp h₁ ha (h.elim (fun u => u.le) (fun u => u.1.le))
    · next h =>
        exact hq h₂ (le_of_not_gt (fun hlt => h (Or.inl hlt))) hb

theorem outer_leaf {t x : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (ho : x ≤ t - 1 ∨ t / 2 ≤ x) :
    Leaf t x 0 ((2 - t) / 2) := by
  obtain ⟨a, b⟩ := radical_range ht ht2
  refine ⟨le_rfl, by norm_num, by linarith, by linarith, outer_bound ht ht2 hx ho,
    (outer_det ht2).ge, ?_, by linarith, ?_⟩
  · norm_num
    linarith
  · rw [zero_mul]
    exact mul_nonneg (by linarith) hx

theorem middle_leaf {t x : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2)
    (ha : t - 1 ≤ x) (hb : x ≤ t / 2) : Leaf t x (1 / 8) (4 / 13) := by
  have hx := (knot_order ht ht2).1.le.trans ha
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, (middle_bound ht ht2 hx).le,
    by linarith only [middle_det], (middle_schur ht ht2 hb).2,
    (split_constants ht ht2).2.2.1.le, middle_bonus ht ht2 ha⟩

theorem outer_valid {t a b : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (ho : b ≤ t - 1 ∨ t / 2 ≤ a) :
    Valid t a b outer := by
  refine ⟨ha, hab, hb, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro x h₁ h₂
  have h : x ≤ t - 1 ∨ t / 2 ≤ x :=
    ho.imp (fun u => h₂.trans u) (fun u => u.trans h₁)
  have he := outer_leaf ht ht2 (ha.trans h₁) (h₂.trans hb) h
  norm_num [signed, sub_eq_add_neg] at he ⊢
  exact he

theorem valid_plan {t : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2) : Valid t 0 t plan := by
  obtain ⟨a, b, c, d⟩ := knot_order ht ht2
  refine ⟨by decide, by decide, a.trans b, c.trans d, ?_, ?_⟩
  · refine ⟨by decide, by decide, a, b, ?_, ?_⟩
    · exact outer_valid ht ht2 le_rfl a (b.trans c).le (Or.inl le_rfl)
    · refine ⟨a.le, b, c.le, by decide, by decide, by decide, by decide, by decide, ?_⟩
      intro x h₁ h₂
      norm_num [signed]
      exact middle_leaf ht ht2 h₁ h₂
  · refine ⟨by decide, by decide, c, d, ?_, ?_⟩
    · exact outer_valid ht ht2 (a.trans b).le c le_rfl (Or.inr le_rfl)
    · exact ⟨le_rfl, d, le_rfl⟩

theorem certificate {t : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2) :
    ∃ p, decode rawBytes = some p ∧ Valid t 0 t p :=
  ⟨plan, parse_bytes, valid_plan ht ht2⟩

theorem choose_plan (t x : ℝ) :
    choose t x plan = if t - 1 ≤ x ∧ x ≤ t / 2 then 1 / 8 else 0 := by
  rw [plan, choose]
  by_cases h : x ≤ t / 2
  · have hc : x < cut t 2 ∨ (x = cut t 2 ∧ (2 : ℕ) ≠ 1) :=
      (lt_or_eq_of_le h).imp_right (fun e => ⟨e, by decide⟩)
    rw [if_pos hc, choose]
    by_cases ha : t - 1 ≤ x
    · have hn : ¬ (x < cut t 1 ∨ (x = cut t 1 ∧ (1 : ℕ) ≠ 1)) :=
        fun p => p.elim (not_lt.mpr ha) (fun p' => p'.2 rfl)
      rw [if_neg hn, if_pos ⟨ha, h⟩]
      norm_num [middle, choose]
    · have hp : x < cut t 1 ∨ (x = cut t 1 ∧ (1 : ℕ) ≠ 1) :=
        Or.inl (lt_of_not_ge ha)
      rw [if_pos hp, if_neg (fun p => ha p.1)]
      norm_num [outer, choose]
  · have hn : ¬ (x < cut t 2 ∨ (x = cut t 2 ∧ (2 : ℕ) ≠ 1)) :=
      fun p => h (p.elim (fun u => u.le) (fun u => u.1.le))
    rw [if_neg hn, if_neg (fun p => h p.2), choose]
    split
    · norm_num [outer, choose]
    · rw [choose]

theorem certified_cover {t x : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2)
    (ha : 0 ≤ x) (hb : x ≤ t) :
    let l : ℝ := if t - 1 ≤ x ∧ x ≤ t / 2 then 1 / 8 else 0
    (x ≤ 1 ∧ Regular t x l) ∨ (1 ≤ x ∧ l = 0) := by
  obtain ⟨p, hread, hv⟩ := certificate ht ht2
  rw [parse_bytes] at hread
  cases hread
  simpa only [choose_plan] using cover hv ha hb

end Zeta2

#print axioms Zeta2.parse_bytes
#print axioms Zeta2.serialized
#print axioms Zeta2.parse_exact
#print axioms Zeta2.leaf_regular
#print axioms Zeta2.cover
#print axioms Zeta2.outer_leaf
#print axioms Zeta2.middle_leaf
#print axioms Zeta2.outer_valid
#print axioms Zeta2.valid_plan
#print axioms Zeta2.certificate
#print axioms Zeta2.choose_plan
#print axioms Zeta2.certified_cover


/- Module ZetaAllocation -/


/-! Diagonal allocation for arbitrary row mass a. For the capped allocation,
f = g₂ runs from 0 to h. The following polynomial identity keeps the
nonnegative difference from the chord and does not divide by a or 1-a. -/
namespace Zeta2

theorem chord_identity (x h f l : ℝ) :
    h * ((1 - ((1 + x) * h - x * f)) * (1 - (1 - l) * f)) =
    (h - f) * (1 - (1 + x) * h) +
    f * ((1 - h) * (1 - (1 - l) * h)) + x * (1 - l) * h * f * (h - f) := by
  ring

theorem cap_det {x h f l : ℝ} (hx : 0 ≤ x) (hh : 0 < h) (hf : 0 ≤ f)
    (hfh : f ≤ h) (hl : l ≤ 1) (hw : (1 + x) * h ≤ 1 / 2)
    (hd : 1 / 2 ≤ (1 - h) * (1 - (1 - l) * h)) :
    1 / 2 ≤ (1 - ((1 + x) * h - x * f)) * (1 - (1 - l) * f) := by
  apply le_of_mul_le_mul_left _ hh
  rw [chord_identity]
  have a := sub_nonneg.mpr hfh
  have b := sub_nonneg.mpr hl
  have c : 0 ≤ x * (1 - l) * h * f * (h - f) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hx b) hh.le) hf) a
  calc
    h * (1 / 2) = (h - f) * (1 / 2) + f * (1 / 2) + 0 := by ring
    _ ≤ _ := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (by linarith only [hw]) a)
      (mul_le_mul_of_nonneg_left hd hf)) c

structure Allocation (t x a l k j g f : ℝ) : Prop where
  first : k = min 1 ((1 + x) * a)
  second : j = min 1 (1 + x - k)
  pos : 0 < j
  order : j ≤ k
  cap : k ≤ 1
  lower : min 1 x ≤ j
  upper : j ≤ (1 + x) / 2
  total : k + j = min 2 (1 + x)
  charge1 : k * g = x * (t - x) * a
  charge2 : j * f = x * (t - x) * (1 - a)
  g0 : 0 ≤ g
  g1 : g ≤ 1 / 2
  f0 : 0 ≤ f
  f1 : f ≤ 1 / 2
  det : 1 / 2 ≤ (1 - g) * (1 - (1 - l) * f)
  l0 : 0 ≤ l
  l1 : l < 1
  schur : l / (1 - l) ≤ 1 - j
  mass : l ≤ (2 - t) / 4
  bonus : l * (t - x) ≤ t / 4 * x

theorem proportional {t x a l : ℝ} (ht2 : t ^ 2 = 2) (hx : 0 < x)
    (hxt : x < t) (hx1 : x ≤ 1) (ha : 1 / 2 ≤ a) (h : (1 + x) * a ≤ 1)
    (hc : Regular t x l) :
    ∃ k j g f : ℝ, Allocation t x a l k j g f := by
  let k := (1 + x) * a
  let j := 1 + x - k
  let u := x * (t - x) / (1 + x)
  have p : 0 < 1 + x := by linarith
  have he : (1 + x) * u = x * (t - x) := mul_div_cancel₀ _ p.ne'
  have hu : 0 ≤ u := div_nonneg (mul_nonneg hx.le (sub_nonneg.mpr hxt.le)) p.le
  have hub : u ≤ 1 / 2 := by
    apply (div_le_iff₀ p).mpr
    linarith only [weight_le ht2 x, hx]
  have hk : (1 + x) / 2 ≤ k := by
    dsimp [k]
    linarith only [mul_le_mul_of_nonneg_left ha p.le]
  have hk1 : k ≤ 1 := h
  have hj : x ≤ j := by dsimp [j]; linarith
  have hjk : j ≤ k := by dsimp [j]; linarith
  have hju : j ≤ (1 + x) / 2 := by dsimp [j]; linarith
  refine ⟨k, j, u, u, (min_eq_right h).symm, (min_eq_right (hjk.trans hk1)).symm,
    hx.trans_le hj, hjk, hk1, (min_le_right 1 x).trans hj, hju,
    ?_, ?_, ?_, hu, hub, hu, hub, hc.det, hc.lo, hc.hi,
    hc.schur.trans (sub_le_sub_left hju 1), hc.mass, hc.bonus⟩
  · rw [min_eq_right (by linarith : 1 + x ≤ 2)]
    dsimp [j]
    ring
  · change ((1 + x) * a) * u = _
    calc
      _ = (1 + x) * u * a := by ring
      _ = _ := by rw [he]
  · change (1 + x - (1 + x) * a) * u = _
    calc
      _ = (1 + x) * u * (1 - a) := by ring
      _ = _ := by rw [he]

theorem capped {t x a l : ℝ} (ht2 : t ^ 2 = 2) (hx : 0 < x)
    (hxt : x < t) (hx1 : x ≤ 1) (ha : a ≤ 1) (h : 1 ≤ (1 + x) * a)
    (hc : Regular t x l) :
    ∃ k j g f : ℝ, Allocation t x a l k j g f := by
  let w := x * (t - x)
  let u := w / (1 + x)
  let f := (t - x) * (1 - a)
  have p : 0 < 1 + x := by linarith
  have pt := sub_pos.mpr hxt
  have pw : 0 < w := mul_pos hx pt
  have pu : 0 < u := div_pos pw p
  have he : (1 + x) * u = w := mul_div_cancel₀ _ p.ne'
  have hw : w ≤ 1 / 2 := weight_le ht2 x
  have hf : 0 ≤ f := mul_nonneg pt.le (sub_nonneg.mpr ha)
  have hfu : f ≤ u := by
    apply (le_div_iff₀ p).mpr
    have hm : (1 - a) * (1 + x) ≤ x := by linarith only [h]
    calc
      f * (1 + x) = (t - x) * ((1 - a) * (1 + x)) := by ring
      _ ≤ (t - x) * x := mul_le_mul_of_nonneg_left hm pt.le
      _ = w := mul_comm _ _
  have huw : u ≤ w := by
    apply (div_le_iff₀ p).mpr
    linarith only [mul_nonneg pw.le hx.le]
  have ha0 : 0 ≤ a := by
    by_contra! hneg
    linarith only [h, mul_neg_of_pos_of_neg p hneg]
  have heq : (1 + x) * u - x * f = w * a := by
    rw [he]
    dsimp [w, f]
    ring
  have hdet := cap_det hx.le pu hf hfu hc.hi.le (he.le.trans hw) hc.det
  rw [heq] at hdet
  have hju : x ≤ (1 + x) / 2 := by linarith
  refine ⟨1, x, w * a, f, (min_eq_left h).symm, ?_, hx, hx1, le_rfl,
    min_le_right 1 x, hju, (min_eq_right (by linarith : 1 + x ≤ 2)).symm, ?_, ?_,
    mul_nonneg pw.le ha0, ?_, hf, hfu.trans (huw.trans hw), hdet,
    hc.lo, hc.hi, hc.schur.trans (sub_le_sub_left hju 1), hc.mass, hc.bonus⟩
  · rw [add_sub_cancel_left, min_eq_right hx1]
  · exact one_mul _
  · dsimp [f]; ring
  · exact (mul_le_of_le_one_right pw.le ha).trans hw

theorem direct {t x a : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2) (hxt : x < t)
    (hx1 : 1 ≤ x) (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) :
    ∃ k j g f : ℝ, Allocation t x a 0 k j g f := by
  let w := x * (t - x)
  let g := w * a
  let f := w * (1 - a)
  have hx : 0 ≤ x := by linarith
  have pw : 0 ≤ w := mul_nonneg hx (sub_nonneg.mpr hxt.le)
  have pg : 0 ≤ g := mul_nonneg pw (by linarith)
  have pf : 0 ≤ f := mul_nonneg pw (sub_nonneg.mpr ha1)
  have hsum : g + f = w := by dsimp [g, f]; ring
  have hw : w ≤ 1 / 2 := weight_le ht2 x
  have h : 1 ≤ (1 + x) * a := by
    linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 + x by linarith), hx1]
  refine ⟨1, 1, g, f, (min_eq_left h).symm, ?_, by norm_num, le_rfl, le_rfl,
    min_le_left _ _, by linarith, ?_, one_mul _, one_mul _, pg, by linarith,
    pf, by linarith, ?_, le_rfl, by norm_num, by norm_num, ?_, ?_⟩
  · rw [add_sub_cancel_left, min_eq_left hx1]
  · rw [min_eq_left (by linarith : 2 ≤ 1 + x)]; norm_num
  · linarith only [hsum, hw, mul_nonneg pg pf]
  · linarith only [(radical_range ht ht2).2]
  · rw [zero_mul]
    exact mul_nonneg (by linarith) hx

theorem allocate {t x a : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2)
    (hx : 0 < x) (hxt : x < t) (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) :
    let l : ℝ := if t - 1 ≤ x ∧ x ≤ t / 2 then 1 / 8 else 0
    ∃ k j g f : ℝ, Allocation t x a l k j g f := by
  dsimp only
  rcases certified_cover ht ht2 hx.le hxt.le with ⟨hx1, hc⟩ | ⟨hx1, he⟩
  · rcases le_total ((1 + x) * a) 1 with h | h
    · exact proportional ht2 hx hxt hx1 ha h hc
    · exact capped ht2 hx hxt hx1 ha1 h hc
  · rw [he]
    exact direct ht ht2 hxt hx1 ha ha1

end Zeta2

#print axioms Zeta2.chord_identity
#print axioms Zeta2.cap_det
#print axioms Zeta2.proportional
#print axioms Zeta2.capped
#print axioms Zeta2.direct
#print axioms Zeta2.allocate


/- Module ZetaRemainder -/


/-! Scalar Schur tests and the final estimate for the two-row remainder.
The large-branch input consists of two nonnegative spectral weights u,v.
The projection comparison and the trace comparison are explicit premises. -/
namespace Zeta2

theorem schur_gap (k l z : ℝ) :
    1 - (1 - (1 - k) * z) * (1 + l / (1 - l) * z) =
    (1 - k - l / (1 - l)) * z + ((1 - k) * (l / (1 - l))) * z ^ 2 := by
  ring

theorem schur_test {k l z : ℝ} (hl : 0 ≤ l) (hl1 : l < 1)
    (hk : l / (1 - l) ≤ 1 - k) (hz : 0 ≤ z) :
    (1 - (1 - k) * z) * (1 + l / (1 - l) * z) ≤ 1 := by
  have h := div_nonneg hl (sub_nonneg.mpr hl1.le)
  apply sub_nonneg.mp
  rw [schur_gap]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hk) hz)
    (mul_nonneg (mul_nonneg (h.trans hk) h) (sq_nonneg z))

theorem schmidt_floor {t e m : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2)
    (he : t / 4 ≤ e) (hm : m * (1 - m) = e ^ 2) :
    (2 - t) / 4 ≤ m := by
  obtain ⟨_, h, _, hub⟩ := split_constants ht ht2
  have he2 := (sq_le_sq₀ (show 0 ≤ t / 4 by linarith)
    (show 0 ≤ e by linarith)).mpr he
  by_contra! hc
  have neg := mul_neg_of_neg_of_pos (sub_neg.mpr hc)
    (show 0 < 1 - m - (2 - t) / 4 by linarith only [hc, hub])
  nlinarith only [neg, h, he2, hm]

theorem complement_floor {t d l e : ℝ} (ht : 0 < t) (hd : 0 ≤ d) (hd1 : d < 1)
    (he : t / 4 ≤ e) (hb : l * (t - t * d) ≤ t / 4 * (t * d)) :
    l ≤ e * d / (1 - d) := by
  apply (le_div_iff₀ (sub_pos.mpr hd1)).mpr
  calc
    l * (1 - d) ≤ t / 4 * d := by
      apply le_of_mul_le_mul_left _ ht
      calc
        t * (l * (1 - d)) = l * (t - t * d) := by ring
        _ ≤ _ := hb
        _ = _ := by ring
    _ ≤ e * d := mul_le_mul_of_nonneg_right he hd

theorem absorb {t r l f b y e m u v c : ℝ}
    (ht : 0 ≤ t) (hl : 0 ≤ l) (hb : 0 ≤ b) (hf : f ≤ t * r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : l ≤ m) (hc : l ≤ c)
    (hproj : r * b ≤ u + v) (htr : m * u + c * v ≤ y + e) :
    f * l * b ≤ t * (y + e) := by
  calc
    f * l * b ≤ t * r * l * b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hl) hb
    _ = t * (l * (r * b)) := by ring
    _ ≤ t * (l * (u + v)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hproj hl) ht
    _ = t * (l * u + l * v) := by ring
    _ ≤ t * (m * u + c * v) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hm hu) (mul_le_mul_of_nonneg_right hc hv)) ht
    _ ≤ t * (y + e) := mul_le_mul_of_nonneg_left htr ht

theorem gram_bound {t c d p q e : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : 0 ≤ p) (hq : 0 ≤ q) (he : 0 ≤ e)
    (hgram : e ^ 2 ≤ p * q) (hdet : 1 / 2 ≤ c * d) :
    t * e ≤ c * p + d * q := by
  have hs := add_nonneg (mul_nonneg hc hp) (mul_nonneg hd hq)
  apply (sq_le_sq₀ (mul_nonneg ht.le he) hs).mp
  calc
    (t * e) ^ 2 = 2 * e ^ 2 := by rw [mul_pow, ht2]
    _ ≤ 2 * (p * q) := mul_le_mul_of_nonneg_left hgram (by norm_num)
    _ ≤ 4 * (c * d) * (p * q) :=
      mul_le_mul_of_nonneg_right (by linarith only [hdet]) (mul_nonneg hp hq)
    _ ≤ (c * p + d * q) ^ 2 := by
      apply sub_nonneg.mp
      rw [show (c * p + d * q) ^ 2 - 4 * (c * d) * (p * q) =
        (c * p - d * q) ^ 2 by ring]
      exact sq_nonneg _

theorem small_branch {t p q e b y g f l : ℝ}
    (ht : 0 < t) (ht2 : t ^ 2 = 2) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1)
    (he : e ≤ t / 4) (hb : b ≤ q) (hy : -e ≤ y)
    (hg : g ≤ 1 / 2) (hf : f ≤ 1 / 2) (hf0 : 0 ≤ f) (hl : 0 ≤ l) :
    0 ≤ (1 - g) * p + (1 - (1 - l) * f) * q - f * l * b + t * y := by
  have ht0 := (split_constants ht ht2).1
  have hy' := mul_le_mul_of_nonneg_left (show -(t / 4) ≤ y by linarith) ht.le
  have p₁ := mul_le_mul_of_nonneg_right hg hp
  have p₂ := mul_le_mul_of_nonneg_right hf hq
  have hb' := mul_nonneg (mul_nonneg hf0 hl) (sub_nonneg.mpr hb)
  nlinarith only [hs, ht0, hy', p₁, p₂, hb']

theorem remainder {t d r g f l p q e b y : ℝ}
    (ht : 0 < t) (ht2 : t ^ 2 = 2) (hd : 0 ≤ d) (hd1 : d < 1)
    (hg : g ≤ 1 / 2) (hf : f ≤ 1 / 2) (hf0 : 0 ≤ f)
    (hdet : 1 / 2 ≤ (1 - g) * (1 - (1 - l) * f))
    (hl : 0 ≤ l) (hmass : l ≤ (2 - t) / 4) (hbon : l * (t - t * d) ≤ t / 4 * (t * d))
    (hrow : 0 < l → f ≤ t * r)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1) (he : 0 ≤ e)
    (hgram : e ^ 2 ≤ p * q) (hb : 0 ≤ b) (hbq : b ≤ q) (hy : -e ≤ y)
    (hgain : t / 4 ≤ e → 0 < l → ∃ m u v : ℝ,
      m * (1 - m) = e ^ 2 ∧ 0 ≤ u ∧ 0 ≤ v ∧ r * b ≤ u + v ∧
      m * u + e * d / (1 - d) * v ≤ y + e) :
    0 ≤ (1 - g) * p + (1 - (1 - l) * f) * q - f * l * b + t * y := by
  rcases le_total e (t / 4) with h | h
  · exact small_branch ht ht2 hp hq hs h hbq hy hg hf hf0 hl
  have hc : 0 ≤ 1 - g := by linarith
  have hc' : 0 ≤ 1 - (1 - l) * f := by
    linarith only [hf, mul_nonneg hl hf0]
  have hbase := gram_bound ht ht2 hc hc' hp hq he hgram hdet
  have hadj : f * l * b ≤ t * (y + e) := by
    rcases hl.eq_or_lt with hzero | hpos
    · rw [← hzero, mul_zero, zero_mul]
      exact mul_nonneg ht.le (by linarith)
    obtain ⟨m, u, v, hm, hu, hv, hproj, htr⟩ := hgain h hpos
    exact absorb ht.le hl hb (hrow hpos) hu hv (hmass.trans (schmidt_floor ht ht2 h hm))
      (complement_floor ht hd hd1 h hbon) hproj htr
  linarith only [hbase, hadj]

theorem degenerate {t e y : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2)
    (he : e ≤ 1 / 2) (hy : -e ≤ y) : 0 < 1 + t * y := by
  have h := mul_le_mul_of_nonneg_left (show -(1 / 2 : ℝ) ≤ y by linarith) ht.le
  linarith only [h, (radical_range ht ht2).2]

end Zeta2

#print axioms Zeta2.schur_gap
#print axioms Zeta2.schur_test
#print axioms Zeta2.schmidt_floor
#print axioms Zeta2.complement_floor
#print axioms Zeta2.absorb
#print axioms Zeta2.gram_bound
#print axioms Zeta2.small_branch
#print axioms Zeta2.remainder
#print axioms Zeta2.degenerate


/- Module ZetaEndpoint -/



/-! Recover the row parameters from d,q,r. The same allocation works for
every test vector. The trace of the partially transposed term is y. -/
namespace Zeta2

theorem row_mass {d q r : ℝ} (hd1 : d < 1) (hr : 0 ≤ r) (hqr : r ≤ q)
    (hs : q + r = 1 - d) :
    1 / 2 ≤ q / (1 - d) ∧ q / (1 - d) ≤ 1 ∧
    (1 - d) * (q / (1 - d)) = q ∧ (1 - d) * (1 - q / (1 - d)) = r := by
  have hn := sub_pos.mpr hd1
  have h := mul_div_cancel₀ q hn.ne'
  refine ⟨(le_div_iff₀ hn).mpr (by linarith), (div_le_one hn).mpr (by linarith), h, ?_⟩
  rw [mul_sub, mul_one, h]
  linarith

theorem row_weight {t : ℝ} (ht2 : t ^ 2 = 2) (d : ℝ) :
    t * d * (t - t * d) = 2 * d * (1 - d) := by
  calc
    _ = t ^ 2 * d * (1 - d) := by ring
    _ = _ := by rw [ht2]

theorem endpoint_for {t d q r : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2)
    (hd : 0 < d) (hd1 : d < 1) (hr : 0 ≤ r) (hqr : r ≤ q) (hs : q + r = 1 - d) :
    ∃ k j g f l : ℝ,
      0 < j ∧ j ≤ k ∧ k ≤ 1 ∧
      k * (1 - d) ≤ (1 + t * d) * q ∧ (k = 1 ∨ k * (1 - d) = (1 + t * d) * q) ∧
      k + j ≤ 1 + t * d ∧ (k + j = 2 ∨ k + j = 1 + t * d) ∧
      k * g = 2 * d * q ∧ j * f = 2 * d * r ∧
      l = (if t - 1 ≤ t * d ∧ t * d ≤ t / 2 then 1 / 8 else 0) ∧ 0 ≤ l ∧ l < 1 ∧
      0 ≤ g ∧ g ≤ 1 / 2 ∧ 0 ≤ f ∧ f ≤ 1 / 2 ∧
      1 / 2 ≤ (1 - g) * (1 - (1 - l) * f) ∧
      (0 < l → j ≤ 6 / 7 ∧ f ≤ t * r) ∧ l / (1 - l) ≤ 1 - j ∧
      (∀ z : ℝ, 0 ≤ z → 1 - (1 - k) * z ≤ 1 ∧
        (1 - (1 - j) * z) * (1 + l / (1 - l) * z) ≤ 1) ∧
      ∀ p s e b y : ℝ, 0 ≤ p → 0 ≤ s → p + s = 1 → 0 ≤ e → e ^ 2 ≤ p * s →
        0 ≤ b → b ≤ s → -e ≤ y →
        (t / 4 ≤ e → 0 < l → ∃ m u v : ℝ, m * (1 - m) = e ^ 2 ∧
          0 ≤ u ∧ 0 ≤ v ∧ r * b ≤ u + v ∧ m * u + e * d / (1 - d) * v ≤ y + e) →
        0 ≤ (1 - g) * p + (1 - (1 - l) * f) * s - f * l * b + t * y := by
  let a := q / (1 - d)
  let l : ℝ := if t - 1 ≤ t * d ∧ t * d ≤ t / 2 then 1 / 8 else 0
  have hn := sub_pos.mpr hd1
  have hx := mul_pos ht hd
  have hxt := mul_lt_of_lt_one_right ht hd1
  obtain ⟨ha, ha1, hq, hr'⟩ := row_mass hd1 hr hqr hs
  obtain ⟨k, j, g, f, hc⟩ := allocate ht ht2 hx hxt ha ha1
  change Allocation t (t * d) a l k j g f at hc
  have hka : (1 + t * d) * a * (1 - d) = (1 + t * d) * q := by
    rw [mul_assoc, mul_comm a, hq]
  have hki : k * (1 - d) ≤ (1 + t * d) * q := by
    rw [← hka, hc.first]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le
  have hke : k = 1 ∨ k * (1 - d) = (1 + t * d) * q := by
    rw [hc.first]
    rcases le_total 1 ((1 + t * d) * a) with h | h
    · exact Or.inl (min_eq_left h)
    · right
      rw [min_eq_right h, hka]
  have htot : k + j = 2 ∨ k + j = 1 + t * d := by
    rw [hc.total]
    rcases le_total (2 : ℝ) (1 + t * d) with h | h
    · exact Or.inl (min_eq_left h)
    · exact Or.inr (min_eq_right h)
  have hg : k * g = 2 * d * q := by
    rw [hc.charge1, row_weight ht2, mul_assoc (2 * d), hq]
  have hf : j * f = 2 * d * r := by
    rw [hc.charge2, row_weight ht2, mul_assoc (2 * d), hr']
  have hmod : 0 < l → j ≤ 6 / 7 ∧ f ≤ t * r := by
    intro hl
    have hmid : t - 1 ≤ t * d ∧ t * d ≤ t / 2 := by
      by_contra h
      change 0 < (if t - 1 ≤ t * d ∧ t * d ≤ t / 2 then (1 : ℝ) / 8 else 0) at hl
      rw [if_neg h] at hl
      exact lt_irrefl _ hl
    have hx1 := hmid.2.trans (knot_order ht ht2).2.2.1.le
    have hj : t * d ≤ j := (min_eq_right hx1).ge.trans hc.lower
    refine ⟨hc.upper.trans (middle_schur ht ht2 hmid.2).1, ?_⟩
    apply le_of_mul_le_mul_left _ hx
    calc
      t * d * f ≤ j * f := mul_le_mul_of_nonneg_right hj hc.f0
      _ = 2 * d * r := hf
      _ = t ^ 2 * d * r := by rw [ht2]
      _ = t * d * (t * r) := by ring
  refine ⟨k, j, g, f, l, hc.pos, hc.order, hc.cap, hki, hke,
    hc.total.le.trans (min_le_right _ _), htot, hg, hf, rfl, hc.l0, hc.l1,
    hc.g0, hc.g1, hc.f0, hc.f1, hc.det, hmod, hc.schur, ?_, ?_⟩
  · intro z hz
    exact ⟨sub_le_self _ (mul_nonneg (sub_nonneg.mpr hc.cap) hz),
      schur_test hc.l0 hc.l1 hc.schur hz⟩
  · intro p s e b y hp hs' hsum he hgram hb hbs hy hgain
    exact remainder ht ht2 hd.le hd1 hc.g1 hc.f1 hc.f0 hc.det hc.l0 hc.mass hc.bonus
      (fun h => (hmod h).2) hp hs' hsum he hgram hb hbs hy hgain

end Zeta2

#print axioms Zeta2.row_mass
#print axioms Zeta2.row_weight
#print axioms Zeta2.endpoint_for


/- Module MainTheorems -/


open scoped Real
namespace Zeta2

/-- One allocation for all scalar test data from the two-row reduction. -/
theorem endpoint_core (d q r : ℝ)
    (hd : 0 < d) (hd1 : d < 1) (hr : 0 ≤ r) (hqr : r ≤ q) (hs : q + r = 1 - d) :
    ∃ k j g f l : ℝ,
      0 < j ∧ j ≤ k ∧ k ≤ 1 ∧
      k * (1 - d) ≤ (1 + √2 * d) * q ∧ (k = 1 ∨ k * (1 - d) = (1 + √2 * d) * q) ∧
      k + j ≤ 1 + √2 * d ∧ (k + j = 2 ∨ k + j = 1 + √2 * d) ∧
      k * g = 2 * d * q ∧ j * f = 2 * d * r ∧
      l = (if √2 - 1 ≤ √2 * d ∧ √2 * d ≤ √2 / 2 then 1 / 8 else 0) ∧ 0 ≤ l ∧ l < 1 ∧
      0 ≤ g ∧ g ≤ 1 / 2 ∧ 0 ≤ f ∧ f ≤ 1 / 2 ∧
      1 / 2 ≤ (1 - g) * (1 - (1 - l) * f) ∧
      (0 < l → j ≤ 6 / 7 ∧ f ≤ √2 * r) ∧ l / (1 - l) ≤ 1 - j ∧
      (∀ z : ℝ, 0 ≤ z → 1 - (1 - k) * z ≤ 1 ∧
        (1 - (1 - j) * z) * (1 + l / (1 - l) * z) ≤ 1) ∧
      ∀ p s e b y : ℝ, 0 ≤ p → 0 ≤ s → p + s = 1 → 0 ≤ e → e ^ 2 ≤ p * s →
        0 ≤ b → b ≤ s → -e ≤ y →
        (√2 / 4 ≤ e → 0 < l → ∃ m u v : ℝ, m * (1 - m) = e ^ 2 ∧
          0 ≤ u ∧ 0 ≤ v ∧ r * b ≤ u + v ∧ m * u + e * d / (1 - d) * v ≤ y + e) →
        0 ≤ (1 - g) * p + (1 - (1 - l) * f) * s - f * l * b + √2 * y :=
  endpoint_for (Real.sqrt_pos.mpr (by norm_num)) (Real.sq_sqrt (by norm_num))
    hd hd1 hr hqr hs

theorem uncoupled (e y : ℝ) (he : e ≤ 1 / 2) (hy : -e ≤ y) :
    0 < 1 + √2 * y :=
  degenerate (Real.sqrt_pos.mpr (by norm_num)) (Real.sq_sqrt (by norm_num)) he hy

theorem beyond_endpoint (t : ℝ) (ht : √2 < t) :
    4 - 2 * t ^ 2 < 0 ∧ 1 - t / √2 < 0 :=
  sharp_obstruction (Real.sqrt_pos.mpr (by norm_num)) (Real.sq_sqrt (by norm_num)) ht

end Zeta2

#print axioms Zeta2.endpoint_core
#print axioms Zeta2.uncoupled
#print axioms Zeta2.beyond_endpoint


/- Module ZetaGram -/





/-! A two-row singular-value reduction, with no nonzero singular-value assumption.
The rows after rotation are left unnormalised. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

variable {ι : Type}

def slice (x : Fin 2 × ι → ℂ) (i : Fin 2) (a : ι) : ℂ := x (i, a)

def asRows (x : Fin 2 × ι → ℂ) : Matrix (Fin 2) ι ℂ := Matrix.of (slice x)

variable [Fintype ι]

noncomputable def mass (x : ι → ℂ) : ℝ := (star x ⬝ᵥ x).re

theorem mass_nonneg (x : ι → ℂ) : 0 ≤ mass x :=
  (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg x)).1

theorem dot_mass (x : ι → ℂ) : star x ⬝ᵥ x = (mass x : ℂ) := by
  have h := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg x)).2
  exact Complex.ext rfl h.symm

theorem mass_zero {x : ι → ℂ} (h : mass x = 0) : x = 0 := by
  apply dotProduct_star_self_eq_zero.mp
  rw [dot_mass, h, Complex.ofReal_zero]

theorem two_masses (x : Fin 2 × ι → ℂ) :
    mass x = mass (slice x 0) + mass (slice x 1) := by
  unfold mass dotProduct
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Complex.add_re]
  rfl

theorem row_entry (X : Matrix (Fin 2) ι ℂ) (i j : Fin 2) :
    (X * Xᴴ) i j = star (fun a => X j a) ⬝ᵥ (fun a => X i a) := by
  rw [Matrix.mul_apply, dotProduct_comm]
  rfl

theorem gram_trace (x : Fin 2 × ι → ℂ) :
    (asRows x * (asRows x)ᴴ).trace = (mass x : ℂ) := by
  rw [Matrix.trace_fin_two, row_entry, row_entry, dot_mass, dot_mass, two_masses x,
    Complex.ofReal_add]
  rfl

theorem gram_det (x : Fin 2 × ι → ℂ) :
    (asRows x * (asRows x)ᴴ).det =
      ((mass (slice x 0) * mass (slice x 1) - ‖star (slice x 1) ⬝ᵥ slice x 0‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, row_entry, row_entry, row_entry, row_entry]
  change (star (slice x 0) ⬝ᵥ slice x 0) * (star (slice x 1) ⬝ᵥ slice x 1) -
    (star (slice x 1) ⬝ᵥ slice x 0) * (star (slice x 0) ⬝ᵥ slice x 1) = _
  rw [dot_mass, dot_mass, Matrix.star_dotProduct (slice x 0) (slice x 1), Complex.star_def,
    Complex.mul_conj, Complex.sq_norm, Complex.ofReal_sub, Complex.ofReal_mul]

theorem two_spectral {G : Matrix (Fin 2) (Fin 2) ℂ} (hg : G.PosSemidef) :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2 → ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ i, 0 ≤ a i) ∧
      Uᴴ * G * U = Matrix.diagonal (fun i => (a i : ℂ)) ∧
      G.trace = ((a 0 + a 1 : ℝ) : ℂ) ∧ G.det = ((a 0 * a 1 : ℝ) : ℂ) := by
  let h := hg.isHermitian
  let U : Matrix (Fin 2) (Fin 2) ℂ := h.eigenvectorUnitary
  let a := h.eigenvalues
  let D := Matrix.diagonal (fun i => (a i : ℂ))
  have h₁ : Uᴴ * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have h₂ : U * Uᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have h₃ : G = U * D * Uᴴ := h.spectral_theorem
  refine ⟨U, a, h₁, h₂, fun i => hg.eigenvalues_nonneg i, ?_, ?_, ?_⟩
  · calc
      Uᴴ * G * U = Uᴴ * (U * D * Uᴴ) * U := by rw [← h₃]
      _ = D := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, one_mul,
        Matrix.mul_assoc, h₁, mul_one]
  · rw [h.trace_eq_sum_eigenvalues, Fin.sum_univ_two, Complex.ofReal_add]
    rfl
  · rw [h.det_eq_prod_eigenvalues, Fin.prod_univ_two, Complex.ofReal_mul]
    rfl

theorem two_rows (x : Fin 2 × ι → ℂ) :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (u v : ι → ℂ) (a b : ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ i j, x (i, j) = U i 0 * u j + U i 1 * v j) ∧
      star u ⬝ᵥ u = (a : ℂ) ∧ star v ⬝ᵥ v = (b : ℂ) ∧ star u ⬝ᵥ v = 0 ∧
      0 ≤ a ∧ 0 ≤ b ∧ a + b = mass x ∧
      a * b = mass (slice x 0) * mass (slice x 1) - ‖star (slice x 1) ⬝ᵥ slice x 0‖ ^ 2 := by
  obtain ⟨U, a, h₁, h₂, hpos, hD, ht, hd⟩ :=
    two_spectral (Matrix.posSemidef_self_mul_conjTranspose (asRows x))
  let X := asRows x
  let L := Uᴴ * X
  have he : U * L = X := by unfold L; rw [← Matrix.mul_assoc, h₂, Matrix.one_mul]
  have hl : L * Lᴴ = Matrix.diagonal (fun i => (a i : ℂ)) := by
    unfold L
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.mul_assoc Uᴴ X]
    exact hD
  have row (i j : Fin 2) : star (fun y => L i y) ⬝ᵥ (fun y => L j y) =
      if j = i then (a j : ℂ) else 0 := by
    rw [← row_entry, hl, Matrix.diagonal_apply]
  refine ⟨U, fun j => L 0 j, fun j => L 1 j, a 0, a 1, h₁, h₂, ?_,
    by simpa using row 0 0, by simpa using row 1 1, by simpa using row 0 1,
    hpos 0, hpos 1, ?_, ?_⟩
  · intro i j
    change X i j = _
    calc
      X i j = (U * L) i j := by rw [he]
      _ = _ := by rw [Matrix.mul_apply, Fin.sum_univ_two]
  · exact Complex.ofReal_inj.mp (ht.symm.trans (gram_trace x))
  · exact Complex.ofReal_inj.mp (hd.symm.trans (gram_det x))

end Zeta2

#print axioms Zeta2.mass_nonneg
#print axioms Zeta2.dot_mass
#print axioms Zeta2.mass_zero
#print axioms Zeta2.two_masses
#print axioms Zeta2.row_entry
#print axioms Zeta2.gram_trace
#print axioms Zeta2.gram_det
#print axioms Zeta2.two_spectral
#print axioms Zeta2.two_rows


/- Module ZetaSpectral -/




/-! Matrix part of the simultaneous trace comparison (7). All matrices
are complex. Z denotes the matrix [Z] of the manuscript, V denotes M₊,
and U denotes Π-N. No commutativity or common eigenbasis is assumed. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι]

theorem positive_pair {A B : Matrix ι ι ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  classical
  let S := CFC.sqrt B
  have hp : 0 ≤ B := nonneg_iff_posSemidef.mpr hb
  have hs : Sᴴ = S := by
    rw [← Matrix.star_eq_conjTranspose]
    exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg B)).star_eq
  have hs2 : S * S = B := CFC.sqrt_mul_sqrt_self B hp
  have ht := (ha.conjTranspose_mul_mul_same S).trace_nonneg
  rw [hs, Matrix.trace_mul_cycle, hs2, Matrix.trace_mul_comm] at ht
  exact (Complex.nonneg_iff.mp ht).1

theorem tr_real_scale (a : ℝ) (A : Matrix ι ι ℂ) :
    (a • A).trace.re = a * A.trace.re := by
  rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem pair_left {A B C : Matrix ι ι ℂ} (hab : (A - B).PosSemidef) (hc : C.PosSemidef) :
    (B * C).trace.re ≤ (A * C).trace.re := by
  have h := positive_pair hab hc
  rw [sub_mul, Matrix.trace_sub, Complex.sub_re] at h
  exact sub_nonneg.mp h

theorem pair_right {A B C : Matrix ι ι ℂ} (ha : A.PosSemidef) (hbc : (B - C).PosSemidef) :
    (A * C).trace.re ≤ (A * B).trace.re := by
  have h := positive_pair ha hbc
  rw [mul_sub, Matrix.trace_sub, Complex.sub_re] at h
  exact sub_nonneg.mp h

theorem simultaneous [DecidableEq ι] {R Z U N V : Matrix ι ι ℂ} {m e c : ℝ}
    (hz : Z.PosSemidef) (hu : U.PosSemidef) (hn : N.PosSemidef) (hn1 : N.trace.re = 1)
    (hr : (R - Z).PosSemidef) (hi : (1 - R - c • Z).PosSemidef)
    (hv : (V - m • U).PosSemidef) (hm : 0 ≤ m) (he : 0 ≤ e) :
    m * (Z * U).trace.re + e * c * (Z * N).trace.re ≤
      (R * (V - e • N)).trace.re + e := by
  have hr0 := hr.add hz
  rw [sub_add_cancel] at hr0
  have h₁ := pair_right hr0 hv
  rw [Matrix.mul_smul, tr_real_scale] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (pair_left hr hu) hm
  have h₃ := pair_left hi hn
  rw [Matrix.smul_mul, tr_real_scale, sub_mul, one_mul, Matrix.trace_sub,
    Complex.sub_re, hn1] at h₃
  rw [mul_sub, Matrix.mul_smul, Matrix.trace_sub, Complex.sub_re, tr_real_scale]
  linarith only [h₂.trans h₁, mul_le_mul_of_nonneg_left h₃ he]

theorem trace_gain [DecidableEq ι] {R Z P N V : Matrix ι ι ℂ} {m e d : ℝ}
    (hz : Z.PosSemidef) (hu : (P - N).PosSemidef) (hn : N.PosSemidef)
    (hn1 : N.trace.re = 1) (hr : (R - Z).PosSemidef)
    (hi : (1 - R - (d / (1 - d)) • Z).PosSemidef)
    (hv : (V - m • (P - N)).PosSemidef)
    (hm : 0 ≤ m) (he : 0 ≤ e) (hd : 0 ≤ d) (hd1 : d < 1) :
    -e ≤ (R * (V - e • N)).trace.re ∧
    min m (e * d / (1 - d)) * (Z * P).trace.re ≤ (R * (V - e • N)).trace.re + e ∧
    0 ≤ (Z * (P - N)).trace.re ∧ 0 ≤ (Z * N).trace.re ∧
    (Z * P).trace.re = (Z * (P - N)).trace.re + (Z * N).trace.re ∧
    m * (Z * (P - N)).trace.re + e * d / (1 - d) * (Z * N).trace.re ≤
      (R * (V - e • N)).trace.re + e := by
  have u := positive_pair hz hu
  have v := positive_pair hz hn
  have eq : (Z * P).trace.re = (Z * (P - N)).trace.re + (Z * N).trace.re := by
    rw [mul_sub, Matrix.trace_sub, Complex.sub_re, sub_add_cancel]
  have h := simultaneous hz hu hn hn1 hr hi hv hm he
  rw [← mul_div_assoc] at h
  have c := div_nonneg (mul_nonneg he hd) (sub_nonneg.mpr hd1.le)
  refine ⟨?_, ?_, u, v, eq, h⟩
  · have h0 := (add_nonneg (mul_nonneg hm u) (mul_nonneg c v)).trans h
    linarith only [h0]
  · rw [eq, mul_add]
    exact (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) u)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) v)).trans h

/-- The actual form of the conditional input in MainTheorems. -/
theorem trace_input [DecidableEq ι] {R Z P N V : Matrix ι ι ℂ} {m e d r b : ℝ}
    (hz : Z.PosSemidef) (hu : (P - N).PosSemidef) (hn : N.PosSemidef)
    (hn1 : N.trace.re = 1) (hr : (R - Z).PosSemidef)
    (hi : (1 - R - (d / (1 - d)) • Z).PosSemidef)
    (hv : (V - m • (P - N)).PosSemidef)
    (hm : 0 ≤ m) (he : 0 ≤ e) (hd : 0 ≤ d) (hd1 : d < 1)
    (hs : m * (1 - m) = e ^ 2) (hproj : r * b ≤ (Z * P).trace.re) :
    -e ≤ (R * (V - e • N)).trace.re ∧
    ∃ a u v : ℝ, a * (1 - a) = e ^ 2 ∧ 0 ≤ u ∧ 0 ≤ v ∧ r * b ≤ u + v ∧
      a * u + e * d / (1 - d) * v ≤ (R * (V - e • N)).trace.re + e := by
  obtain ⟨h, _, hu', hv', hsum, hgain⟩ := trace_gain hz hu hn hn1 hr hi hv hm he hd hd1
  exact ⟨h, m, _, _, hs, hu', hv', hproj.trans hsum.le, hgain⟩

end Zeta2

#print axioms Zeta2.positive_pair
#print axioms Zeta2.tr_real_scale
#print axioms Zeta2.pair_left
#print axioms Zeta2.pair_right
#print axioms Zeta2.simultaneous
#print axioms Zeta2.trace_gain
#print axioms Zeta2.trace_input


/- Module ZetaProjection -/




/-! Matrix inequalities (1) and the projection comparison used after (7).
Vectors are columns. 'ket' accepts unnormalised vectors. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

variable {ι : Type}

noncomputable def ket (x : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec x (star x)

theorem ket_pos [Finite ι] (x : ι → ℂ) : (ket x).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star x

variable [Fintype ι]

theorem ket_square {x : ι → ℂ} {a : ℝ} (hx : star x ⬝ᵥ x = (a : ℂ)) :
    ket x * ket x = a • ket x := by
  unfold ket
  rw [Matrix.vecMulVec_mul_vecMulVec, hx, Matrix.vecMulVec_smul]
  ext i j
  rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

theorem ket_perp {x z : ι → ℂ} (h : star x ⬝ᵥ z = 0) :
    ket x * ket z = 0 ∧ ket z * ket x = 0 := by
  have h' : star z ⬝ᵥ x = 0 := by rw [Matrix.star_dotProduct, h, star_zero]
  unfold ket
  constructor
  · rw [Matrix.vecMulVec_mul_vecMulVec, h, Matrix.vecMulVec_smul, zero_smul]
  · rw [Matrix.vecMulVec_mul_vecMulVec, h', Matrix.vecMulVec_smul, zero_smul]

theorem ket_trace (z w : ι → ℂ) : (ket z * ket w).trace.re = ‖star z ⬝ᵥ w‖ ^ 2 := by
  unfold ket
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, Matrix.trace_smul,
    Matrix.trace_vecMulVec, dotProduct_comm z, Matrix.star_dotProduct w z,
    smul_eq_mul, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

theorem projection_complement [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : P.IsHermitian) (hP2 : P * P = P) : (1 - P).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.eq,
    sub_mul, one_mul, mul_sub, mul_one, hP2, sub_self, sub_zero] at h
  exact h

theorem row_comparison [DecidableEq ι] {x z : ι → ℂ} {d : ℝ}
    (hd : d < 1) (hx : star x ⬝ᵥ x = 1) (hz : star z ⬝ᵥ z = ((1 - d : ℝ) : ℂ))
    (hperp : star x ⬝ᵥ z = 0) :
    (ket x + ket z - ket z).PosSemidef ∧
    (1 - (ket x + ket z) - (d / (1 - d)) • ket z).PosSemidef := by
  have hn := sub_pos.mpr hd
  let c := (1 - d)⁻¹
  have hc : 0 ≤ c := (inv_pos.mpr hn).le
  have he : 1 + d / (1 - d) = c := by
    dsimp [c]
    field_simp
    ring
  have hxx : ket x * ket x = ket x := by
    have hh := ket_square (a := 1) (x := x) (by simpa using hx)
    rwa [one_smul] at hh
  have hzz : (c • ket z) * (c • ket z) = c • ket z := by
    rw [Matrix.smul_mul, Matrix.mul_smul, ket_square hz, smul_smul, smul_smul,
      mul_assoc, show c * (1 - d) = 1 from inv_mul_cancel₀ hn.ne', mul_one]
  obtain ⟨hxz, hzx⟩ := ket_perp hperp
  have hpp : (ket x + c • ket z) * (ket x + c • ket z) = ket x + c • ket z := by
    rw [add_mul, mul_add, mul_add, hxx, hzz, Matrix.mul_smul, Matrix.smul_mul,
      hxz, hzx, smul_zero, add_zero, zero_add]
  have pp := projection_complement
    ((ket_pos x).add ((ket_pos z).smul hc)).isHermitian hpp
  refine ⟨by rw [add_sub_cancel_right]; exact ket_pos x, ?_⟩
  rw [sub_sub, add_assoc]
  rw [← he, add_smul, one_smul] at pp
  exact pp

theorem projected_column {P : Matrix ι ι ℂ} {w : ι → ℂ} {s : ℝ}
    (hp : P.IsHermitian) (hp2 : P * P = P) (hw : P *ᵥ w = w)
    (hs : star w ⬝ᵥ w = (s : ℂ)) (hs1 : s ≤ 1) :
    (P - ket w).PosSemidef := by
  have hk := (ket_pos w).isHermitian
  have hl : P * ket w = ket w := by rw [ket, Matrix.mul_vecMulVec, hw]
  have hr := congrArg Matrix.conjTranspose hl
  rw [Matrix.conjTranspose_mul, hk.eq, hp.eq] at hr
  have h := Matrix.posSemidef_conjTranspose_mul_self (P - ket w)
  rw [Matrix.conjTranspose_sub, hp.eq, hk.eq, sub_mul, mul_sub, mul_sub,
    hp2, hl, hr, ket_square hs] at h
  have hh := h.add ((ket_pos w).smul (sub_nonneg.mpr hs1))
  rw [sub_smul, one_smul, sub_add_cancel] at hh
  exact hh

theorem projection_bound {P : Matrix ι ι ℂ} {w : ι → ℂ} {s : ℝ} (z : ι → ℂ)
    (hp : P.IsHermitian) (hp2 : P * P = P) (hw : P *ᵥ w = w)
    (hs : star w ⬝ᵥ w = (s : ℂ)) (hs1 : s ≤ 1) :
    ‖star z ⬝ᵥ w‖ ^ 2 ≤ (ket z * P).trace.re := by
  rw [← ket_trace]
  exact pair_right (ket_pos z) (projected_column hp hp2 hw hs hs1)

def secondRow (w : ι → ℂ) (i : Fin 2 × ι) : ℂ := if i.1 = 1 then w i.2 else 0

theorem second_dot (z : Fin 2 × ι → ℂ) (w : ι → ℂ) :
    star z ⬝ᵥ secondRow w = star (fun i => z (1, i)) ⬝ᵥ w := by
  simp [dotProduct, Fintype.sum_prod_type, secondRow]

theorem second_comparison {P : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ}
    {z : Fin 2 × ι → ℂ} {w v : ι → ℂ} {s r : ℝ} (hr : 0 ≤ r)
    (hz : (fun i => z (1, i)) = √r • v)
    (hp : P.IsHermitian) (hp2 : P * P = P) (hw : P *ᵥ secondRow w = secondRow w)
    (hs : star w ⬝ᵥ w = (s : ℂ)) (hs1 : s ≤ 1) :
    r * ‖star v ⬝ᵥ w‖ ^ 2 ≤ (ket z * P).trace.re := by
  have hnorm : star (secondRow w) ⬝ᵥ secondRow w = (s : ℂ) := by
    rw [second_dot]
    simpa [secondRow] using hs
  have h := projection_bound z hp hp2 hw hnorm hs1
  rw [second_dot, hz, star_smul, star_trivial, smul_dotProduct, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr] at h
  exact h

end Zeta2

#print axioms Zeta2.ket_pos
#print axioms Zeta2.ket_square
#print axioms Zeta2.ket_perp
#print axioms Zeta2.ket_trace
#print axioms Zeta2.projection_complement
#print axioms Zeta2.row_comparison
#print axioms Zeta2.projected_column
#print axioms Zeta2.projection_bound
#print axioms Zeta2.second_dot
#print axioms Zeta2.second_comparison


/- Module ZetaSchur -/




/-! Schur completion by congruence. The lower block may be singular.
No positivity test on a matrix inverse is required. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder

variable {ι : Type}

def stacked (L R : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) ι ℂ :=
  Matrix.of fun i j => Sum.elim (fun a => L a j) (fun a => R a j) i

variable [Fintype ι]

theorem stacked_pos {C : Matrix ι ι ℂ} (hc : C.PosSemidef) (L R : Matrix ι ι ℂ) :
    (fromBlocks (L * C * Lᴴ) (L * C * Rᴴ) (R * C * Lᴴ) (R * C * Rᴴ)).PosSemidef := by
  have eq : fromBlocks (L * C * Lᴴ) (L * C * Rᴴ) (R * C * Lᴴ) (R * C * Rᴴ) =
      stacked L R * C * (stacked L R)ᴴ := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [eq]
  exact hc.mul_mul_conjTranspose_same _

theorem complete_block {A C F L : Matrix ι ι ℂ}
    (hc : C.PosSemidef) (hF : L * C = F) (ha : (A - F * Lᴴ).PosSemidef) :
    (fromBlocks A F Fᴴ C).PosSemidef := by
  classical
  have left := stacked_pos ha 1 0
  have right := stacked_pos hc L 1
  simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, one_mul, mul_one,
    zero_mul, mul_zero] at left
  simp only [Matrix.conjTranspose_one, one_mul, mul_one, hF] at right
  have h := left.add right
  have he := congrArg Matrix.conjTranspose hF
  rw [Matrix.conjTranspose_mul, hc.isHermitian.eq] at he
  rw [Matrix.fromBlocks_add, sub_add_cancel, zero_add, zero_add, zero_add, he] at h
  exact h

/-- If DY=B and YᴴB=μB then I-aY gives a square plus a nonnegative residual. -/
theorem rank_test {D B Y : Matrix ι ι ℂ} {a μ : ℝ}
    (hd : D.PosSemidef) (hb : B.PosSemidef)
    (hy : D * Y = B) (hs : Yᴴ * B = μ • B) (ha : 0 ≤ a) (h : a * μ ≤ 1) :
    (D - a • B).PosSemidef := by
  classical
  have he := congrArg Matrix.conjTranspose hy
  rw [Matrix.conjTranspose_mul, hd.isHermitian.eq, hb.isHermitian.eq] at he
  have ht := hd.conjTranspose_mul_mul_same (1 - a • Y)
  rw [Matrix.mul_assoc, mul_sub, mul_one, Matrix.mul_smul, hy, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul, star_trivial, sub_mul, one_mul,
    Matrix.smul_mul, mul_sub, he, Matrix.mul_smul, hs] at ht
  have rem := hb.smul (mul_nonneg ha (sub_nonneg.mpr h))
  have eq : D - a • B = (D - a • B - a • (B - a • (μ • B))) +
      (a * (1 - a * μ)) • B := by module
  rw [eq]
  exact ht.add rem

variable [DecidableEq ι]

noncomputable def band (l : ℝ) (V : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 - l) • (1 : Matrix ι ι ℂ) + l • V

theorem band_bounds {V : Matrix ι ι ℂ} {l : ℝ}
    (hv : V.PosSemidef) (hv2 : V * V = V) (hl : 0 ≤ l) (hl1 : l < 1) :
    (band l V).PosSemidef ∧ (band l V - V).PosSemidef ∧ (1 - band l V).PosSemidef := by
  have hi : (1 : Matrix ι ι ℂ).PosSemidef := Matrix.PosSemidef.one
  have hdiff := projection_complement hv.isHermitian hv2
  have h := sub_nonneg.mpr hl1.le
  refine ⟨(hi.smul h).add (hv.smul hl), ?_, ?_⟩
  · rw [show band l V - V = (1 - l) • (1 - V) by unfold band; module]
    exact hdiff.smul h
  · rw [show 1 - band l V = l • (1 - V) by unfold band; module]
    exact hdiff.smul hl

theorem band_rank {V B : Matrix ι ι ℂ} {l z a : ℝ}
    (hv : V.PosSemidef) (hv2 : V * V = V) (hb : B.PosSemidef) (hb2 : B * B = B)
    (hvb : B * V * B = (1 - z) • B) (hl : 0 ≤ l) (hl1 : l < 1)
    (ha : 0 ≤ a) (ht : a * (1 + l / (1 - l) * z) ≤ 1) :
    (band l V - a • B).PosSemidef := by
  let Y := (1 - l)⁻¹ • (B - l • (V * B))
  have hn := sub_pos.mpr hl1
  have hv' : band l V * V = V := by
    rw [band, add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, hv2]
    module
  have hy : band l V * Y = B := by
    dsimp [Y]
    rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, hv']
    have he : band l V * B - l • (V * B) = (1 - l) • B := by
      rw [band, add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, add_sub_cancel_right]
    rw [he, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]
  have hs : Yᴴ * B = (1 + l / (1 - l) * z) • B := by
    dsimp [Y]
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul, hb.isHermitian.eq,
      hv.isHermitian.eq, Matrix.smul_mul, sub_mul, hb2, Matrix.smul_mul, hvb]
    have eq : (1 - l)⁻¹ * (1 - l * (1 - z)) = 1 + l / (1 - l) * z := by
      field_simp
      ring
    rw [← eq]
    module
  exact rank_test (band_bounds hv hv2 hl hl1).1 hb hy hs ha ht

theorem band_schur {V B : Matrix ι ι ℂ} {l z k : ℝ}
    (hv : V.PosSemidef) (hv2 : V * V = V) (hb : B.PosSemidef) (hb2 : B * B = B)
    (hvb : B * V * B = (1 - z) • B) (hl : 0 ≤ l) (hl1 : l < 1)
    (hk : 0 < k) (hk1 : k ≤ 1) (hs : l / (1 - l) ≤ 1 - k)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (band l V - (1 - (1 - k) * z) • B).PosSemidef := by
  have ha : 0 ≤ 1 - (1 - k) * z := sub_nonneg.mpr
    ((mul_le_of_le_one_right (sub_nonneg.mpr hk1) hz1).trans (sub_le_self _ hk.le))
  exact band_rank hv hv2 hb hb2 hvb hl hl1 ha (schur_test hl hl1 hs hz)

end Zeta2

#print axioms Zeta2.stacked_pos
#print axioms Zeta2.complete_block
#print axioms Zeta2.rank_test
#print axioms Zeta2.band_bounds
#print axioms Zeta2.band_rank
#print axioms Zeta2.band_schur


/- Module ZetaCoupling -/


/-! Both block orders of the row coupling in (5). All scalar multiples
are real, with no division by the coupling strength g. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

variable {ι : Type}

noncomputable def dyad (v b : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec v (star b)

theorem dyad_adjoint (v b : ι → ℂ) : (dyad v b)ᴴ = dyad b v := by
  rw [dyad, Matrix.conjTranspose_vecMulVec, star_star, dyad]

variable [Fintype ι]

theorem dyad_product (v b x y : ι → ℂ) :
    dyad v b * dyad x y = (star b ⬝ᵥ x) • dyad v y := by
  unfold dyad
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]

theorem sandwich (x y z : ι → ℂ) :
    dyad x y * ket z * dyad y x = (‖star y ⬝ᵥ z‖ ^ 2) • ket x := by
  change dyad x y * dyad z z * dyad y x = _ • dyad x x
  rw [dyad_product, Matrix.smul_mul, dyad_product, smul_smul, Matrix.star_dotProduct z y,
    Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  ext i j
  rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

theorem dyad_relations {v b f : ι → ℂ} (hv : star v ⬝ᵥ v = 1) (hb : star b ⬝ᵥ b = 1)
    (hf : star b ⬝ᵥ f = 0) (hs : (ket f + ket b) *ᵥ v = v) :
    dyad v b * ket b = dyad v b ∧ dyad v b * ket f = 0 ∧
    dyad v b * (dyad v b)ᴴ = ket v ∧ (dyad v b)ᴴ * dyad v b = ket b ∧
    (dyad v b)ᴴ * (ket f + ket b) = (dyad v b)ᴴ := by
  have he : (ket f + ket b) * dyad v b = dyad v b := by
    rw [dyad, Matrix.mul_vecMulVec, hs]
  have hc := congrArg Matrix.conjTranspose he
  rw [Matrix.conjTranspose_mul, ((ket_pos f).add (ket_pos b)).isHermitian.eq] at hc
  refine ⟨?_, ?_, ?_, ?_, hc⟩
  · change dyad v b * dyad b b = _
    rw [dyad_product, hb, one_smul]
  · change dyad v b * dyad f f = _
    rw [dyad_product, hf, zero_smul]
  · rw [dyad_adjoint, dyad_product, hb, one_smul]
    rfl
  · rw [dyad_adjoint, dyad_product, hv, one_smul]
    rfl

/-- The ordinary off-diagonal block has a completion with factor s/k. -/
theorem ordinary_factor {T C V : Matrix ι ι ℂ} {s k g : ℝ} (hk : 0 < k)
    (hs : s ^ 2 = k * g) (ht : T * C = k • T) (hv : T * Tᴴ = V) :
    ((s / k) • T) * C = s • T ∧ (s • T) * ((s / k) • T)ᴴ = g • V := by
  have h : s * (s / k) = g := by
    rw [← mul_div_assoc, ← sq, hs, mul_div_cancel_left₀ _ hk.ne']
  constructor
  · rw [Matrix.smul_mul, ht, smul_smul, div_mul_cancel₀ _ hk.ne']
  · rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      hv, smul_smul, h]

/-- The transposed block has a completion even on a singular support. -/
theorem transposed_factor {T C B : Matrix ι ι ℂ} {s k g z : ℝ}
    (hk : 0 < k) (hs : s ^ 2 = k * g) (hb : B.IsHermitian)
    (hc : B * C = k • B) (hT : Tᴴ * C = Tᴴ - (1 - k) • (Tᴴ * B))
    (h₁ : Tᴴ * T = B) (h₂ : Tᴴ * B * T = (1 - z) • B) :
    ∃ L : Matrix ι ι ℂ, L * C = (s • T)ᴴ ∧
      (s • T)ᴴ * Lᴴ = g • ((1 - (1 - k) * z) • B) := by
  let c := k⁻¹ - 1
  let Y := Tᴴ + c • (Tᴴ * B)
  have hck : c * k = 1 - k := by
    dsimp [c]
    rw [sub_mul, inv_mul_cancel₀ hk.ne', one_mul]
  have hy : Y * C = Tᴴ := by
    unfold Y
    rw [add_mul, hT, Matrix.smul_mul, Matrix.mul_assoc, hc, Matrix.mul_smul,
      smul_smul, hck, sub_add_cancel]
  have hty : Tᴴ * Yᴴ = (1 + c * (1 - z)) • B := by
    unfold Y
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_mul, hb.eq, Matrix.conjTranspose_conjTranspose, mul_add,
      h₁, Matrix.mul_smul, ← Matrix.mul_assoc, h₂, smul_smul, add_smul, one_smul]
  have he : s * s * (1 + c * (1 - z)) = g * (1 - (1 - k) * z) := by
    rw [← sq, hs]
    calc
      _ = g * (k + (c * k) * (1 - z)) := by ring
      _ = _ := by rw [hck]; ring
  refine ⟨s • Y, ?_, ?_⟩
  · rw [Matrix.smul_mul, hy, Matrix.conjTranspose_smul, star_trivial]
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, hty, smul_smul, smul_smul, he, smul_smul]

variable [DecidableEq ι]

theorem unit_overlap {v b : ι → ℂ} {p : ℝ} (hv : star v ⬝ᵥ v = (p : ℂ))
    (hb : star b ⬝ᵥ b = 1) : ‖star b ⬝ᵥ v‖ ^ 2 ≤ p := by
  have hbb : ket b * ket b = ket b := by
    simpa using ket_square (x := b) (a := 1) (by simpa using hb)
  have h := pair_left (projection_complement (ket_pos b).isHermitian hbb) (ket_pos v)
  rw [ket_trace, one_mul, ket, Matrix.trace_vecMulVec, dotProduct_comm v, hv,
    Complex.ofReal_re] at h
  exact h

theorem coupling_blocks {v b f : ι → ℂ} {g k l s : ℝ}
    (hv : star v ⬝ᵥ v = 1) (hb : star b ⬝ᵥ b = 1)
    (hf : star b ⬝ᵥ f = 0) (hsup : (ket f + ket b) *ᵥ v = v)
    (hg : 0 ≤ g) (hk : 0 < k) (hk1 : k ≤ 1) (hl : 0 ≤ l) (hl1 : l < 1)
    (hsch : l / (1 - l) ≤ 1 - k) (hs : s ^ 2 = k * g) :
    let A := g • band l (ket v)
    let C := ket f + k • ket b
    let F := s • dyad v b
    (fromBlocks A F Fᴴ C).PosSemidef ∧ (fromBlocks A Fᴴ F C).PosSemidef := by
  let C := ket f + k • ket b
  let z := 1 - ‖star b ⬝ᵥ v‖ ^ 2
  have hz : 0 ≤ z := sub_nonneg.mpr (unit_overlap (p := 1) (by simpa using hv) hb)
  have hz1 : z ≤ 1 := sub_le_self _ (sq_nonneg _)
  have v2 : ket v * ket v = ket v := by
    simpa using ket_square (x := v) (a := 1) (by simpa using hv)
  have b2 : ket b * ket b = ket b := by
    simpa using ket_square (x := b) (a := 1) (by simpa using hb)
  have hbc : ket b * C = k • ket b := by
    rw [show C = ket f + k • ket b from rfl, mul_add, (ket_perp hf).1,
      Matrix.mul_smul, b2, zero_add]
  have hc : C.PosSemidef := (ket_pos f).add ((ket_pos b).smul hk.le)
  obtain ⟨hB, hF, hV, hT, hsum⟩ := dyad_relations hv hb hf hsup
  have htc : dyad v b * C = k • dyad v b := by
    unfold C
    rw [mul_add, hF, Matrix.mul_smul, hB, zero_add]
  have hct : (dyad v b)ᴴ * C = (dyad v b)ᴴ - (1 - k) • ((dyad v b)ᴴ * ket b) := by
    rw [mul_add] at hsum
    unfold C
    rw [mul_add, Matrix.mul_smul, ← sub_eq_of_eq_add hsum.symm]
    module
  have he : 1 - z = ‖star b ⬝ᵥ v‖ ^ 2 := by unfold z; ring
  have hbb : ket b * ket v * ket b = (1 - z) • ket b := by
    rw [he]
    exact sandwich b b v
  have htb : (dyad v b)ᴴ * ket b * dyad v b = (1 - z) • ket b := by
    rw [dyad_adjoint, sandwich, he, Matrix.star_dotProduct v b, norm_star]
  obtain ⟨h₁, h₂⟩ := ordinary_factor hk hs htc hV
  obtain ⟨L, h₃, h₄⟩ := transposed_factor hk hs (ket_pos b).isHermitian hbc hct hT htb
  have hA := (band_bounds (ket_pos v) v2 hl hl1).2.1
  have hAt := band_schur (ket_pos v) v2 (ket_pos b) b2 hbb hl hl1 hk hk1 hsch hz hz1
  dsimp only
  constructor
  · apply complete_block hc h₁
    rw [h₂, ← smul_sub]
    exact hA.smul hg
  · have hrest := hAt.smul hg
    rw [smul_sub, ← h₄] at hrest
    have hh := complete_block hc h₃ hrest
    rw [Matrix.conjTranspose_conjTranspose] at hh
    exact hh

end Zeta2

#print axioms Zeta2.dyad_adjoint
#print axioms Zeta2.dyad_product
#print axioms Zeta2.sandwich
#print axioms Zeta2.dyad_relations
#print axioms Zeta2.ordinary_factor
#print axioms Zeta2.transposed_factor
#print axioms Zeta2.unit_overlap
#print axioms Zeta2.coupling_blocks


/- Module ZetaTensor -/



/-! The partial transpose of a two-term vector. The first Schmidt columns
are conjugated in the resulting dyads, even for a complex row basis. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

variable {ι κ : Type}

def rowPT (M : Matrix (κ × ι) (κ × ι) ℂ) : Matrix (κ × ι) (κ × ι) ℂ :=
  Matrix.of fun i j => M (j.1, i.2) (i.1, j.2)

noncomputable def tensorCol (a : κ → ℂ) (b : ι → ℂ) (i : κ × ι) : ℂ := a i.1 * b i.2

theorem tensor_dot [Fintype κ] [Fintype ι] (a c : κ → ℂ) (b d : ι → ℂ) :
    star (tensorCol a b) ⬝ᵥ tensorCol c d = (star a ⬝ᵥ c) * (star b ⬝ᵥ d) := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
    tensorCol, Pi.star_apply, star_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ket_sum (x y : ι → ℂ) :
    ket (x + y) = ket x + ket y + (dyad x y + dyad y x) := by
  ext i j
  simp [ket, dyad, Matrix.vecMulVec]
  ring

theorem ket_diff (x y : ι → ℂ) :
    ket (x - y) = ket x + ket y - (dyad x y + dyad y x) := by
  ext i j
  simp [ket, dyad, Matrix.vecMulVec]
  ring

theorem ket_scale (x : ι → ℂ) (c : ℝ) : ket (c • x) = c ^ 2 • ket x := by
  ext i j
  simp [ket, Complex.real_smul]
  ring

theorem tensor_dyad_pt (a c : κ → ℂ) (b d : ι → ℂ) :
    rowPT (dyad (tensorCol a b) (tensorCol c d)) = dyad (tensorCol (star c) b)
      (tensorCol (star a) d) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [rowPT, dyad, Matrix.vecMulVec, tensorCol]
  ring

theorem tensor_ket_pt (a : κ → ℂ) (b : ι → ℂ) :
    rowPT (ket (tensorCol a b)) = ket (tensorCol (star a) b) :=
  tensor_dyad_pt a a b b

theorem schmidt_expansion (a c : κ → ℂ) (b d : ι → ℂ) (s t : ℝ) :
    let E := tensorCol (star a) b
    let F := tensorCol (star c) d
    let G := tensorCol (star a) d
    let H := tensorCol (star c) b
    rowPT (ket (tensorCol a (s • b) + tensorCol c (t • d))) =
      s ^ 2 • ket E + t ^ 2 • ket F + (s * t) • (dyad G H + dyad H G) := by
  dsimp only
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [rowPT, ket, dyad, Matrix.vecMulVec, tensorCol, Complex.real_smul]
  ring

theorem unit_column {U : Matrix (Fin 2) (Fin 2) ℂ} (h : Uᴴ * U = 1) (j : Fin 2) :
    star (star (fun i => U i j)) ⬝ᵥ star (fun i => U i j) = 1 := by
  rw [star_star, dotProduct_comm]
  have e := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A j j) h
  simpa [Matrix.mul_apply, dotProduct] using e

theorem neg_unit [Fintype ι] {G H : ι → ℂ}
    (hg : star G ⬝ᵥ G = 1) (hh : star H ⬝ᵥ H = 1) (hgh : star G ⬝ᵥ H = 0) :
    ((1 / 2 : ℝ) • ket (G - H)).trace.re = 1 := by
  have hhg : star H ⬝ᵥ G = 0 := by rw [Matrix.star_dotProduct, hgh, star_zero]
  rw [Matrix.trace_smul, ket, Matrix.trace_vecMulVec, dotProduct_comm, star_sub,
    sub_dotProduct, dotProduct_sub, dotProduct_sub, hg, hh, hgh, hhg, Complex.real_smul]
  norm_num

end Zeta2

#print axioms Zeta2.tensor_dot
#print axioms Zeta2.ket_sum
#print axioms Zeta2.ket_diff
#print axioms Zeta2.ket_scale
#print axioms Zeta2.tensor_dyad_pt
#print axioms Zeta2.tensor_ket_pt
#print axioms Zeta2.schmidt_expansion
#print axioms Zeta2.unit_column
#print axioms Zeta2.neg_unit


/- Module ZetaSupport -/



/-! The identity on the first factor tensored with a two-dimensional
projection. The second slice of the input lies in its range. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

variable {ι : Type}

def liftRight (A : Matrix ι ι ℂ) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 then A i.2 j.2 else 0

theorem lift_hermitian {A : Matrix ι ι ℂ} (ha : A.IsHermitian) :
    (liftRight A).IsHermitian := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  have h : star (A l j) = A j l := congrFun (congrFun ha.eq j) l
  by_cases e : i = k
  · subst k
    simpa [liftRight] using h
  · simp [liftRight, e, Ne.symm e]

theorem basis_resolution {U : Matrix (Fin 2) (Fin 2) ℂ} (h : U * Uᴴ = 1) (b : ι → ℂ) :
    let a := fun i => U i 0
    let c := fun i => U i 1
    liftRight (ket b) = ket (tensorCol (star a) b) + ket (tensorCol (star c) b) := by
  dsimp only
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  have hentry := congrFun (congrFun h k) i
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.one_apply] at hentry
  calc
    _ = (if k = i then (1 : ℂ) else 0) * (b j * star (b l)) := by
      by_cases e : i = k
      · subst k
        simp [liftRight, ket, Matrix.vecMulVec]
      · simp [liftRight, e, Ne.symm e]
    _ = _ := by
      rw [← hentry]
      simp [ket, Matrix.vecMulVec, tensorCol]
      ring

theorem support_resolution {U : Matrix (Fin 2) (Fin 2) ℂ} (h : U * Uᴴ = 1)
    (b d : ι → ℂ) :
    let a := fun i => U i 0
    let c := fun i => U i 1
    liftRight (ket b + ket d) =
      ket (tensorCol (star a) b) + ket (tensorCol (star c) d) +
      ket (tensorCol (star a) d) + ket (tensorCol (star c) b) := by
  have hsum : liftRight (ket b + ket d) = liftRight (ket b) + liftRight (ket d) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases e : i = k <;> simp [liftRight, e]
  dsimp only
  rw [hsum, basis_resolution h b, basis_resolution h d]
  abel

variable [Fintype ι]

theorem lift_product (A B : Matrix ι ι ℂ) :
    liftRight A * liftRight B = liftRight (A * B) := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases k <;>
    simp [liftRight, Matrix.mul_apply, Fintype.sum_prod_type]

theorem lift_second (A : Matrix ι ι ℂ) (w : ι → ℂ) :
    liftRight A *ᵥ secondRow w = secondRow (A *ᵥ w) := by
  funext ⟨i,j⟩
  fin_cases i <;> simp [liftRight, Matrix.mulVec, dotProduct, secondRow,
    Fintype.sum_prod_type]

theorem ket_action (b x : ι → ℂ) (j : ι) :
    (ket b *ᵥ x) j = b j * (star b ⬝ᵥ x) := by
  simp [Matrix.mulVec, dotProduct, ket, Matrix.vecMulVec, Finset.mul_sum, mul_assoc]

theorem two_project {b d : ι → ℂ} (hb : star b ⬝ᵥ b = 1)
    (hd : star d ⬝ᵥ d = 1) (hbd : star b ⬝ᵥ d = 0) :
    (ket b + ket d) * (ket b + ket d) = ket b + ket d ∧
    (ket b + ket d) *ᵥ b = b ∧ (ket b + ket d) *ᵥ d = d := by
  have hdb : star d ⬝ᵥ b = 0 := by rw [Matrix.star_dotProduct, hbd, star_zero]
  have hbb : ket b * ket b = ket b := by
    simpa using ket_square (x := b) (a := 1) (by simpa using hb)
  have hdd : ket d * ket d = ket d := by
    simpa using ket_square (x := d) (a := 1) (by simpa using hd)
  obtain ⟨he, he'⟩ := ket_perp hbd
  refine ⟨?_, ?_, ?_⟩
  · rw [add_mul, mul_add, mul_add, hbb, hdd, he, he', zero_add, add_zero]
  · funext j
    simp [Matrix.add_mulVec, ket_action, hb, hdb]
  · funext j
    simp [Matrix.add_mulVec, ket_action, hd, hbd]

theorem support_projection {b d : ι → ℂ} (hb : star b ⬝ᵥ b = 1)
    (hd : star d ⬝ᵥ d = 1) (hbd : star b ⬝ᵥ d = 0)
    (a c : Fin 2 → ℂ) (s t : ℝ) :
    let P := liftRight (ket b + ket d)
    let x := tensorCol a (s • b) + tensorCol c (t • d)
    P.IsHermitian ∧ P * P = P ∧ P *ᵥ secondRow (slice x 1) = secondRow (slice x 1) := by
  obtain ⟨h₂, h₃, h₄⟩ := two_project hb hd hbd
  have hslice : slice (tensorCol a (s • b) + tensorCol c (t • d)) 1 =
      a 1 • (s • b) + c 1 • (t • d) := by rfl
  dsimp only
  refine ⟨lift_hermitian ((ket_pos b).add (ket_pos d)).isHermitian, ?_, ?_⟩
  · rw [lift_product, h₂]
  · rw [lift_second, hslice, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, h₃, h₄]

end Zeta2

#print axioms Zeta2.lift_hermitian
#print axioms Zeta2.basis_resolution
#print axioms Zeta2.support_resolution
#print axioms Zeta2.lift_product
#print axioms Zeta2.lift_second
#print axioms Zeta2.ket_action
#print axioms Zeta2.two_project
#print axioms Zeta2.support_projection


/- Module ZetaSigned -/


/-! A decomposition sufficient for the trace inequality. Its proof only
needs the two cross terms to be orthonormal. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

theorem smaller_mass {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1)
    (he : 0 ≤ e) (he₂ : e ^ 2 = a * b) :
    0 ≤ min a b ∧ min a b ≤ e ∧ min a b * (1 - min a b) = e ^ 2 := by
  have hm := le_min ha hb
  refine ⟨hm, ?_, ?_⟩
  · apply (sq_le_sq₀ hm he).mp
    rw [he₂, sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hm ha
  · rw [he₂]
    rcases le_total a b with h | h
    · rw [min_eq_left h, show 1 - a = b by linarith]
    · rw [min_eq_right h, show 1 - b = a by linarith, mul_comm]

variable {ι : Type} [Fintype ι]

theorem signed_part (E F G H : ι → ℂ) {P M : Matrix ι ι ℂ} {a b m e : ℝ}
    (hp : P = ket E + ket F + ket G + ket H)
    (hM : M = a • ket E + b • ket F + e • (dyad G H + dyad H G))
    (hg : star G ⬝ᵥ G = 1) (hh : star H ⬝ᵥ H = 1) (hgh : star G ⬝ᵥ H = 0)
    (ha : m ≤ a) (hb : m ≤ b) (he : m ≤ e) :
    ∃ N V : Matrix ι ι ℂ, (P - N).PosSemidef ∧ N.PosSemidef ∧ N.trace.re = 1 ∧
      (V - m • (P - N)).PosSemidef ∧ M = V - e • N := by
  let N := (1 / 2 : ℝ) • ket (G - H)
  let V := a • ket E + b • ket F + (e / 2) • ket (G + H)
  have hn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have u : P - N = ket E + ket F + (1 / 2 : ℝ) • ket (G + H) := by
    rw [hp]
    unfold N
    rw [ket_sum, ket_diff]
    module
  refine ⟨N, V, ?_, (ket_pos _).smul hn, neg_unit hg hh hgh, ?_, ?_⟩
  · rw [u]
    exact ((ket_pos E).add (ket_pos F)).add ((ket_pos _).smul hn)
  · have hv : V - m • (P - N) = (a - m) • ket E + (b - m) • ket F +
        ((e - m) / 2) • ket (G + H) := by
      rw [u]
      unfold V
      module
    rw [hv]
    exact (((ket_pos E).smul (sub_nonneg.mpr ha)).add
      ((ket_pos F).smul (sub_nonneg.mpr hb))).add
      ((ket_pos _).smul (div_nonneg (sub_nonneg.mpr he) (by norm_num)))
  · unfold N V
    rw [hM, ket_sum, ket_diff]
    module

end Zeta2

#print axioms Zeta2.smaller_mass
#print axioms Zeta2.signed_part


/- Module ZetaNormalize -/


/-! Normalisation of a nonzero complex vector and reduction of an
orthogonal two-row expansion to either a product or two unit columns. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

variable {ι : Type} [Fintype ι]

theorem unit_normalize {x : ι → ℂ} {a : ℝ} (ha : 0 < a)
    (hx : star x ⬝ᵥ x = (a : ℂ)) :
    star ((√a)⁻¹ • x) ⬝ᵥ ((√a)⁻¹ • x) = 1 ∧ √a • ((√a)⁻¹ • x) = x := by
  have h := (Real.sqrt_pos.mpr ha).ne'
  constructor
  · rw [star_smul, star_trivial, smul_dotProduct, dotProduct_smul, hx, smul_smul,
      ← sq, inv_pow, Real.sq_sqrt ha.le, Complex.real_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ ha.ne', Complex.ofReal_one]
  · rw [smul_smul, mul_inv_cancel₀ h, one_smul]

theorem orthogonal_normalize {x y : ι → ℂ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : star x ⬝ᵥ x = (a : ℂ))
    (hy : star y ⬝ᵥ y = (b : ℂ)) (hxy : star x ⬝ᵥ y = 0) :
    ∃ u v : ι → ℂ, star u ⬝ᵥ u = 1 ∧ star v ⬝ᵥ v = 1 ∧ star u ⬝ᵥ v = 0 ∧
      √a • u = x ∧ √b • v = y := by
  obtain ⟨hu, hu'⟩ := unit_normalize ha hx
  obtain ⟨hv, hv'⟩ := unit_normalize hb hy
  refine ⟨_, _, hu, hv, ?_, hu', hv'⟩
  rw [star_smul, smul_dotProduct, dotProduct_smul, hxy, smul_zero, smul_zero]

theorem schmidt_columns (x : Fin 2 × ι → ℂ) (hx : star x ⬝ᵥ x = 1) :
    (∃ (a : Fin 2 → ℂ) (b : ι → ℂ), x = tensorCol a b) ∨
    ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (u v : ι → ℂ) (a b : ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ star u ⬝ᵥ u = 1 ∧ star v ⬝ᵥ v = 1 ∧ star u ⬝ᵥ v = 0 ∧
      x = tensorCol (fun i => U i 0) (√a • u) + tensorCol (fun i => U i 1) (√b • v) ∧
      0 < a ∧ 0 < b ∧ a + b = 1 ∧
      a * b = mass (slice x 0) * mass (slice x 1) - ‖star (slice x 1) ⬝ᵥ slice x 0‖ ^ 2 := by
  obtain ⟨U, y, z, a, b, hU, hU', h, hy, hz, hyz, ha, hb, hab, hdet⟩ := two_rows x
  rcases ha.eq_or_lt with ha | ha
  · have he : y = 0 := dotProduct_star_self_eq_zero.mp (by rw [hy, ← ha, Complex.ofReal_zero])
    left
    refine ⟨fun i => U i 1, z, ?_⟩
    funext ⟨i,j⟩
    simpa [he, tensorCol] using h i j
  rcases hb.eq_or_lt with hb | hb
  · have he : z = 0 := dotProduct_star_self_eq_zero.mp (by rw [hz, ← hb, Complex.ofReal_zero])
    left
    refine ⟨fun i => U i 0, y, ?_⟩
    funext ⟨i,j⟩
    simpa [he, tensorCol] using h i j
  right
  obtain ⟨u, v, hu, hv, huv, hu', hv'⟩ := orthogonal_normalize ha hb hy hz hyz
  refine ⟨U, u, v, a, b, hU, hU', hu, hv, huv, ?_, ha, hb, ?_, hdet⟩
  · rw [hu', hv']
    funext ⟨i,j⟩
    exact h i j
  · rw [hab, mass, hx, Complex.one_re]

end Zeta2

#print axioms Zeta2.unit_normalize
#print axioms Zeta2.orthogonal_normalize
#print axioms Zeta2.schmidt_columns


/- Module ZetaSchmidt -/




/-! Construction of all spectral data used by the endpoint inequality.
In the product case the coefficient of the auxiliary negative direction
vanishes, so no second Schmidt column is needed. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

variable {ι : Type} [Fintype ι]

def SpectralData (x : Fin 2 × ι → ℂ) : Prop :=
  ∃ (e m : ℝ) (P N V : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ),
    0 ≤ e ∧ e ^ 2 ≤ mass (slice x 0) * mass (slice x 1) ∧
    0 ≤ m ∧ m * (1 - m) = e ^ 2 ∧
    P.IsHermitian ∧ P * P = P ∧ P *ᵥ secondRow (slice x 1) = secondRow (slice x 1) ∧
    (P - N).PosSemidef ∧ N.PosSemidef ∧ N.trace.re = 1 ∧
    (V - m • (P - N)).PosSemidef ∧ rowPT (ket x) = V - e • N

theorem product_data [DecidableEq ι] {x : Fin 2 × ι → ℂ}
    (hx : star x ⬝ᵥ x = 1) {a : Fin 2 → ℂ} {b : ι → ℂ}
    (he : x = tensorCol a b) : SpectralData x := by
  have hx₂ : ket x * ket x = ket x := by
    simpa using ket_square (x := x) (a := 1) (by simpa using hx)
  have hi : (1 : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ).PosSemidef := Matrix.PosSemidef.one
  refine ⟨0, 0, 1, ket x, rowPT (ket x), le_rfl, ?_, le_rfl, by norm_num,
    hi.isHermitian, one_mul _, Matrix.one_mulVec _, projection_complement
      (ket_pos x).isHermitian hx₂, ket_pos x, ?_, ?_, ?_⟩
  · rw [zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (mass_nonneg _) (mass_nonneg _)
  · rw [ket, Matrix.trace_vecMulVec, dotProduct_comm, hx, Complex.one_re]
  · rw [zero_smul, sub_zero, he, tensor_ket_pt]
    exact ket_pos _
  · rw [zero_smul, sub_zero]

theorem entangled_data {x : Fin 2 × ι → ℂ} {U : Matrix (Fin 2) (Fin 2) ℂ}
    {u v : ι → ℂ} {a b : ℝ}
    (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0)
    (hx : x = tensorCol (fun i => U i 0) (√a • u) + tensorCol (fun i => U i 1) (√b • v))
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hdet : a * b = mass (slice x 0) * mass (slice x 1) -
      ‖star (slice x 1) ⬝ᵥ slice x 0‖ ^ 2) : SpectralData x := by
  have he := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  have he₂ : (√a * √b) ^ 2 = a * b := by
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  obtain ⟨hm, hme, hm₂⟩ := smaller_mass ha.le hb.le hab he he₂
  have hM := schmidt_expansion (fun i => U i 0) (fun i => U i 1) u v (√a) (√b)
  dsimp only at hM
  rw [← hx, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le] at hM
  have hvu : star v ⬝ᵥ u = 0 := by rw [Matrix.star_dotProduct, huv, star_zero]
  have hP := support_resolution hU' u v
  dsimp only at hP
  obtain ⟨N, V, hPN, hN, htr, hV, heq⟩ := signed_part _ _ _ _ hP hM
    (by rw [tensor_dot, unit_column hU, hv, one_mul])
    (by rw [tensor_dot, unit_column hU, hu, one_mul])
    (by rw [tensor_dot, hvu, mul_zero]) (min_le_left _ _) (min_le_right _ _) hme
  have hf := support_projection hu hv huv (fun i => U i 0) (fun i => U i 1) (√a) (√b)
  dsimp only at hf
  rw [← hx] at hf
  refine ⟨_, _, _, N, V, he, ?_, hm, hm₂, hf.1, hf.2.1, hf.2.2, hPN, hN, htr, hV, heq⟩
  rw [he₂, hdet]
  exact sub_le_self _ (sq_nonneg _)

theorem schmidt_data (x : Fin 2 × ι → ℂ) (hx : star x ⬝ᵥ x = 1) : SpectralData x := by
  classical
  rcases schmidt_columns x hx with ⟨a, b, h⟩ |
    ⟨U, u, v, a, b, hU, hU', hu, hv, huv, h, ha, hb, hab, hdet⟩
  · exact product_data hx h
  · exact entangled_data hU hU' hu hv huv h ha hb hab hdet

end Zeta2

#print axioms Zeta2.product_data
#print axioms Zeta2.entangled_data
#print axioms Zeta2.schmidt_data


/- Module ZetaQuadratic -/


/-! From tests on unit vectors to matrix positivity. Moving the partial
transpose under the trace is proved by expanding the two row sums. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

variable {ι κ : Type}

theorem pt_hermitian {A : Matrix (κ × ι) (κ × ι) ℂ}
    (ha : A.IsHermitian) : (rowPT A).IsHermitian := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  exact congrFun (congrFun ha.eq (k,j)) (i,l)

theorem pt_involutive (A : Matrix (κ × ι) (κ × ι) ℂ) : rowPT (rowPT A) = A := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  rfl

variable [Fintype ι]

theorem pt_pair (A B : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) :
    (rowPT A * B).trace = (A * rowPT B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, rowPT, Matrix.of_apply, Finset.sum_add_distrib]
  abel

theorem trace_form (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    (A * ket x).trace = star x ⬝ᵥ A *ᵥ x := by
  rw [ket, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

theorem trace_real {A B : Matrix ι ι ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    0 = (A * B).trace.im := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, ha.eq, hb.eq,
      Matrix.trace_mul_comm]
  have e := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at e
  linarith only [e]

theorem positive_on_units {A : Matrix ι ι ℂ} (ha : A.IsHermitian)
    (h : ∀ x : ι → ℂ, star x ⬝ᵥ x = 1 → 0 ≤ (A * ket x).trace.re) :
    A.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ha
  intro x
  rw [← trace_form]
  refine Complex.nonneg_iff.mpr ⟨?_, trace_real ha (ket_pos x).isHermitian⟩
  rcases (mass_nonneg x).eq_or_lt with hz | hp
  · rw [mass_zero hz.symm, trace_form, star_zero, zero_dotProduct, Complex.zero_re]
  obtain ⟨hn, he⟩ := unit_normalize hp (dot_mass x)
  calc
    0 ≤ (√(mass x)) ^ 2 * (A * ket ((√(mass x))⁻¹ • x)).trace.re :=
      mul_nonneg (sq_nonneg _) (h _ hn)
    _ = (A * ket x).trace.re := by
      rw [← tr_real_scale, ← Matrix.mul_smul, ← ket_scale, he]

theorem pt_from_units {A : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ} (ha : A.IsHermitian)
    (h : ∀ x : Fin 2 × ι → ℂ, star x ⬝ᵥ x = 1 → 0 ≤ (A * rowPT (ket x)).trace.re) :
    (rowPT A).PosSemidef := by
  apply positive_on_units (pt_hermitian ha)
  intro x hx
  rw [pt_pair]
  exact h x hx

end Zeta2

#print axioms Zeta2.pt_hermitian
#print axioms Zeta2.pt_involutive
#print axioms Zeta2.pt_pair
#print axioms Zeta2.trace_form
#print axioms Zeta2.trace_real
#print axioms Zeta2.positive_on_units
#print axioms Zeta2.pt_from_units


/- Module ZetaMatrixEndpoint -/



/-! Link the scalar certificate with the two coupling matrices and the trace
test. The Schmidt spectral input is visible in the last quantifier. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The top-row cost, both coupling matrices, and the unused diagonal. -/
def RowTest (ι : Type) [Fintype ι] [DecidableEq ι] (d q k g l : ℝ) : Prop :=
  ∀ v b f : ι → ℂ, star v ⬝ᵥ v = 1 → star b ⬝ᵥ b = 1 → star b ⬝ᵥ f = 0 →
    (ket f + ket b) *ᵥ v = v →
    let A := g • band l (ket v)
    let C := ket f + k • ket b
    let F := (√2 * √(d * q)) • dyad v b
    (fromBlocks A F Fᴴ C).PosSemidef ∧ (fromBlocks A Fᴴ F C).PosSemidef ∧
    (1 - A).PosSemidef

theorem row_test {d q k g l : ℝ} (hd : 0 < d) (hq : 0 ≤ q) (hk : 0 < k)
    (hk1 : k ≤ 1) (hg : 0 ≤ g) (hg1 : g ≤ 1 / 2) (hl : 0 ≤ l) (hl1 : l < 1)
    (hs : l / (1 - l) ≤ 1 - k) (hc : k * g = 2 * d * q) :
    RowTest ι d q k g l := by
  intro v b f hv hb hbf hsup
  have he : (√2 * √(d * q)) ^ 2 = k * g := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (mul_nonneg hd.le hq), hc,
      mul_assoc]
  obtain ⟨h₁, h₂⟩ := coupling_blocks hv hb hbf hsup hg hk hk1 hl hl1 hs he
  have hvv : ket v * ket v = ket v := by
    simpa using ket_square (x := v) (a := 1) (by simpa using hv)
  have hi : (1 : Matrix ι ι ℂ).PosSemidef := Matrix.PosSemidef.one
  have hr := (band_bounds (ket_pos v) hvv hl hl1).2.2
  refine ⟨h₁, h₂, ?_⟩
  have eq : 1 - g • band l (ket v) =
      (1 - g) • (1 : Matrix ι ι ℂ) + g • (1 - band l (ket v)) := by module
  rw [eq]
  exact (hi.smul (show 0 ≤ 1 - g by linarith)).add (hr.smul hg)

/-- A bridge from unnormalised row data and the spectral decomposition
to the trace bounds. No trace or projection bound is a premise. -/
theorem schmidt_input {d r s m e : ℝ} {x z : Fin 2 × ι → ℂ} {v w : ι → ℂ}
    {P N V : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ}
    (hd : 0 < d) (hd1 : d < 1) (hr : 0 ≤ r) (hs1 : s ≤ 1)
    (hx : star x ⬝ᵥ x = 1) (hz : star z ⬝ᵥ z = ((1 - d : ℝ) : ℂ))
    (hperp : star x ⬝ᵥ z = 0) (hrow : (fun i => z (1, i)) = √r • v)
    (hw : star w ⬝ᵥ w = (s : ℂ))
    (hm : 0 ≤ m) (he : 0 ≤ e) (hprod : m * (1 - m) = e ^ 2)
    (hp : P.IsHermitian) (hp2 : P * P = P) (hfix : P *ᵥ secondRow w = secondRow w)
    (hu : (P - N).PosSemidef) (hn : N.PosSemidef) (hn1 : N.trace.re = 1)
    (hv : (V - m • (P - N)).PosSemidef) :
    -e ≤ ((ket x + ket z) * (V - e • N)).trace.re ∧
    ∃ a u v' : ℝ, a * (1 - a) = e ^ 2 ∧ 0 ≤ u ∧ 0 ≤ v' ∧
      r * ‖star v ⬝ᵥ w‖ ^ 2 ≤ u + v' ∧
      a * u + e * d / (1 - d) * v' ≤ ((ket x + ket z) * (V - e • N)).trace.re + e := by
  obtain ⟨h₁, h₂⟩ := row_comparison hd1 hx hz hperp
  have proj := second_comparison hr hrow hp hp2 hfix hw hs1
  exact trace_input (ket_pos z) hu hn hn1 h₁ h₂ hv hm he hd.le hd1 hprod proj

/-- A common allocation for both row choices and all spectral test data.
P is the support projection, N the negative spectral projection, V the
positive part. Identifying these objects with the transpose of a test
vector is a separate step of the mathematical proof. -/
theorem matrix_endpoint (ι : Type) [Fintype ι] [DecidableEq ι] {d q r : ℝ}
    (hd : 0 < d) (hd1 : d < 1) (hr : 0 ≤ r) (hqr : r ≤ q) (hs : q + r = 1 - d) :
    ∃ k j g f l : ℝ,
      0 < j ∧ j ≤ k ∧ k ≤ 1 ∧ k + j ≤ 1 + √2 * d ∧
      k * g = 2 * d * q ∧ j * f = 2 * d * r ∧
      l = (if √2 - 1 ≤ √2 * d ∧ √2 * d ≤ √2 / 2 then 1 / 8 else 0) ∧
      RowTest ι d q k g 0 ∧ RowTest ι d r j f l ∧
      ∀ (x z : Fin 2 × ι → ℂ) (v w : ι → ℂ) (p s e m : ℝ)
        (P N V : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ),
      star x ⬝ᵥ x = 1 → star z ⬝ᵥ z = ((1 - d : ℝ) : ℂ) → star x ⬝ᵥ z = 0 →
      (fun i => z (1, i)) = √r • v → star v ⬝ᵥ v = 1 → star w ⬝ᵥ w = (s : ℂ) →
      0 ≤ p → 0 ≤ s → p + s = 1 → 0 ≤ e → e ^ 2 ≤ p * s →
      0 ≤ m → m * (1 - m) = e ^ 2 →
      P.IsHermitian → P * P = P → P *ᵥ secondRow w = secondRow w →
      (P - N).PosSemidef → N.PosSemidef → N.trace.re = 1 →
      (V - m • (P - N)).PosSemidef →
      0 ≤ (1 - g) * p + (1 - (1 - l) * f) * s - f * l * ‖star v ⬝ᵥ w‖ ^ 2 +
        √2 * ((ket x + ket z) * (V - e • N)).trace.re := by
  obtain ⟨k, j, g, f, l, hj, hjk, hk, _, _, hsum, _, hkg, hjf, hel, hl, hl1,
    hg, hg1, hf, hf1, _, _, hsch, _, htest⟩ := endpoint_core d q r hd hd1 hr hqr hs
  have hk0 := hj.trans_le hjk
  have hj1 := hjk.trans hk
  have hs0 : (0 : ℝ) / (1 - 0) ≤ 1 - k := by rw [zero_div]; exact sub_nonneg.mpr hk
  refine ⟨k, j, g, f, l, hj, hjk, hk, hsum, hkg, hjf, hel,
    row_test hd (hr.trans hqr) hk0 hk hg hg1 le_rfl (by norm_num) hs0 hkg,
    row_test hd hr hj hj1 hf hf1 hl hl1 hsch hjf, ?_⟩
  intro x z v w p s e m P N V hx hz hxz hrow hv hw hp hs' hpq he hgram
    hm hprod hP hP2 hfix hu hn hn1 hV
  have hs1 : s ≤ 1 := by linarith only [hp, hpq]
  obtain ⟨hy, hgain⟩ := schmidt_input hd hd1 hr hs1 hx hz hxz hrow hw hm he hprod
    hP hP2 hfix hu hn hn1 hV
  exact htest p s e _ _ hp hs' hpq he hgram (sq_nonneg _) (unit_overlap hw hv) hy
    (fun _ _ => hgain)

end Zeta2

#print axioms Zeta2.row_test
#print axioms Zeta2.schmidt_input
#print axioms Zeta2.matrix_endpoint


/- Module ZetaDiagonal -/





/-! Diagonal row blocks and the exact directional cost in the remainder. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

variable {ι : Type}

def pairSide (i : Fin 2 × ι) : ι ⊕ ι :=
  if i.1 = 0 then Sum.inl i.2 else Sum.inr i.2

def pairBlocks (A F G B : Matrix ι ι ℂ) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  (fromBlocks A F G B).submatrix pairSide pairSide

theorem pt_blocks (A F G B : Matrix ι ι ℂ) :
    rowPT (pairBlocks A F G B) = pairBlocks A G F B := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases k <;> rfl

theorem blocks_pos {A F G B : Matrix ι ι ℂ} (h : (fromBlocks A F G B).PosSemidef) :
    (pairBlocks A F G B).PosSemidef :=
  h.submatrix pairSide

variable [Fintype ι]

theorem diagonal_pos {A B : Matrix ι ι ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (pairBlocks A 0 0 B).PosSemidef := by
  have he := complete_block (F := 0) (L := 0) hb (by rw [zero_mul]) (by simpa using ha)
  apply blocks_pos
  simpa using he

theorem diagonal_trace (A B : Matrix ι ι ℂ) (x : Fin 2 × ι → ℂ) :
    (pairBlocks A 0 0 B * ket x).trace = (A * ket (slice x 0)).trace +
      (B * ket (slice x 1)).trace := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    pairBlocks, pairSide, ket, Matrix.vecMulVec, slice]

theorem real_ket_trace (x : ι → ℂ) : (ket x).trace.re = mass x := by
  rw [ket, Matrix.trace_vecMulVec, dotProduct_comm]
  rfl

variable [DecidableEq ι]

theorem unused_diagonal {d q k g l : ℝ} (h : RowTest ι d q k g l)
    {v : ι → ℂ} (hv : star v ⬝ᵥ v = 1) : (1 - g • band l (ket v)).PosSemidef := by
  have hs : (ket (0 : ι → ℂ) + ket v) *ᵥ v = v := by
    funext j
    simp [Matrix.add_mulVec, ket_action, hv]
  exact (h v v 0 hv hv (by simp) hs).2.2

noncomputable def debit (v : ι → ℂ) (g f l : ℝ) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  pairBlocks ((1 - g) • (1 : Matrix ι ι ℂ)) 0 0 (1 - f • band l (ket v))

theorem debit_pos {d q r k j g f l : ℝ} (h₁ : RowTest ι d q k g 0)
    (h₂ : RowTest ι d r j f l) {v : ι → ℂ} (hv : star v ⬝ᵥ v = 1) :
    (debit v g f l).PosSemidef := by
  apply diagonal_pos _ (unused_diagonal h₂ hv)
  simpa [band, sub_smul] using unused_diagonal h₁ hv

theorem debit_value (x : Fin 2 × ι → ℂ) (v : ι → ℂ) (g f l : ℝ) :
    (debit v g f l * rowPT (ket x)).trace.re =
      (1 - g) * mass (slice x 0) + (1 - (1 - l) * f) * mass (slice x 1) -
        f * l * ‖star v ⬝ᵥ slice x 1‖ ^ 2 := by
  rw [← pt_pair, debit, pt_blocks, diagonal_trace, band, Matrix.smul_mul, one_mul,
    sub_mul, Matrix.smul_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul,
    Complex.add_re, Matrix.trace_sub, Complex.sub_re, tr_real_scale, tr_real_scale,
    Matrix.trace_add, Complex.add_re, tr_real_scale, tr_real_scale, real_ket_trace,
    real_ket_trace, ket_trace]
  ring

end Zeta2

#print axioms Zeta2.pt_blocks
#print axioms Zeta2.blocks_pos
#print axioms Zeta2.diagonal_pos
#print axioms Zeta2.diagonal_trace
#print axioms Zeta2.real_ket_trace
#print axioms Zeta2.unused_diagonal
#print axioms Zeta2.debit_pos
#print axioms Zeta2.debit_value


/- Module ZetaPositive -/



/-! The lower bound for the actual two-row remainder. Neither a spectral
witness nor a quantitative lower bound on a trace is an input. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

variable {ι κ : Type}

def PPT (A : Matrix (κ × ι) (κ × ι) ℂ) : Prop :=
  A.PosSemidef ∧ (rowPT A).PosSemidef

variable [Fintype ι] [DecidableEq ι]

noncomputable def residual (x z : Fin 2 × ι → ℂ) (v : ι → ℂ) (g f l : ℝ) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  debit v g f l + √2 • (ket x + ket z)

theorem residual_pos {d q r k j g f l : ℝ} (h₁ : RowTest ι d q k g 0)
    (h₂ : RowTest ι d r j f l) {v : ι → ℂ} (hv : star v ⬝ᵥ v = 1)
    (x z : Fin 2 × ι → ℂ) : (residual x z v g f l).PosSemidef :=
  (debit_pos h₁ h₂ hv).add (((ket_pos x).add (ket_pos z)).smul (Real.sqrt_nonneg _))

theorem residual_test (x z y : Fin 2 × ι → ℂ) (v : ι → ℂ) (g f l : ℝ) :
    (residual x z v g f l * rowPT (ket y)).trace.re =
      (1 - g) * mass (slice y 0) + (1 - (1 - l) * f) * mass (slice y 1) -
        f * l * ‖star v ⬝ᵥ slice y 1‖ ^ 2 +
        √2 * ((ket x + ket z) * rowPT (ket y)).trace.re := by
  rw [residual, add_mul, Matrix.smul_mul, Matrix.trace_add, Complex.add_re,
    debit_value, tr_real_scale]

theorem ppt_endpoint (ι : Type) [Fintype ι] [DecidableEq ι] {d q r : ℝ}
    (hd : 0 < d) (hd1 : d < 1) (hr : 0 ≤ r) (hqr : r ≤ q) (hs : q + r = 1 - d) :
    ∃ k j g f l : ℝ,
      0 < j ∧ j ≤ k ∧ k ≤ 1 ∧ k + j ≤ 1 + √2 * d ∧
      k * g = 2 * d * q ∧ j * f = 2 * d * r ∧
      l = (if √2 - 1 ≤ √2 * d ∧ √2 * d ≤ √2 / 2 then 1 / 8 else 0) ∧
      RowTest ι d q k g 0 ∧ RowTest ι d r j f l ∧
      ∀ (x z : Fin 2 × ι → ℂ) (v : ι → ℂ),
      star x ⬝ᵥ x = 1 → star z ⬝ᵥ z = ((1 - d : ℝ) : ℂ) → star x ⬝ᵥ z = 0 →
      slice z 1 = √r • v → star v ⬝ᵥ v = 1 → PPT (residual x z v g f l) := by
  obtain ⟨k, j, g, f, l, hj, hjk, hk, hsum, hkg, hjf, hel, h₁, h₂, htest⟩ :=
    matrix_endpoint ι hd hd1 hr hqr hs
  refine ⟨k, j, g, f, l, hj, hjk, hk, hsum, hkg, hjf, hel, h₁, h₂, ?_⟩
  intro x z v hx hz hxz hrow hv
  have h := residual_pos h₁ h₂ hv x z
  refine ⟨h, pt_from_units h.isHermitian ?_⟩
  intro y hy
  obtain ⟨e, m, P, N, V, he, hgram, hm, hm₂, hP, hP₂, hfix, hu, hn, hn₁, hV, heq⟩ :=
    schmidt_data y hy
  have hmass : mass (slice y 0) + mass (slice y 1) = 1 := by
    rw [← two_masses, mass, hy, Complex.one_re]
  rw [residual_test, heq]
  exact htest x z v (slice y 1) _ _ e m P N V hx hz hxz hrow hv
    (dot_mass _) (mass_nonneg _) (mass_nonneg _) hmass he hgram
    hm hm₂ hP hP₂ hfix hu hn hn₁ hV

end Zeta2

#print axioms Zeta2.residual_pos
#print axioms Zeta2.residual_test
#print axioms Zeta2.ppt_endpoint


/- Module ZetaBoundary -/


/-! Uncoupled cases. The entire two-row unit ray is PPT at the endpoint
for any positive contraction, including both degenerate row masses. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

variable {ι κ : Type} [Fintype ι]

theorem trace_pt [Fintype κ] (A : Matrix (κ × ι) (κ × ι) ℂ) :
    (rowPT A).trace = A.trace := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  rfl

variable [DecidableEq ι]

theorem pt_floor {R : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ}
    (hR : R.PosSemidef) (hI : (1 - R).PosSemidef)
    {x : Fin 2 × ι → ℂ} (hx : star x ⬝ᵥ x = 1) :
    -(1 / 2 : ℝ) ≤ (R * rowPT (ket x)).trace.re := by
  obtain ⟨e, m, P, N, V, he, _, hm, hm₂, _, _, _, hu, hn, hn₁, hV, heq⟩ :=
    schmidt_data x hx
  have he₁ : e ≤ 1 / 2 := by
    nlinarith only [hm₂, sq_nonneg (m - 1 / 2), sq_nonneg (e - 1 / 2)]
  have hV₀ := hV.add (hu.smul hm)
  rw [sub_add_cancel] at hV₀
  have ht := positive_pair hR hV₀
  have hs := pair_left hI hn
  rw [one_mul, hn₁] at hs
  rw [heq, mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_smul, tr_real_scale]
  linarith only [ht, he₁, mul_le_mul_of_nonneg_left hs he]

theorem unit_ray_ppt {R : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ}
    (hR : R.PosSemidef) (hI : (1 - R).PosSemidef) :
    PPT (1 + √2 • R) := by
  have h := Matrix.PosSemidef.one.add (hR.smul (Real.sqrt_nonneg 2))
  refine ⟨h, pt_from_units h.isHermitian ?_⟩
  intro x hx
  rw [add_mul, one_mul, Matrix.smul_mul, Matrix.trace_add, Complex.add_re,
    trace_pt, real_ket_trace, mass, hx, Complex.one_re, tr_real_scale]
  exact (uncoupled (1 / 2) _ le_rfl (pt_floor hR hI hx)).le

theorem rows_contract {x z : ι → ℂ} {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hx : star x ⬝ᵥ x = 1) (hz : star z ⬝ᵥ z = ((1 - d : ℝ) : ℂ))
    (hxz : star x ⬝ᵥ z = 0) : (1 - (ket x + ket z)).PosSemidef := by
  rcases hd1.eq_or_lt with he | hl
  · have h : z = 0 := dotProduct_star_self_eq_zero.mp (by rw [hz, he, sub_self,
      Complex.ofReal_zero])
    have hxx : ket x * ket x = ket x := by
      simpa using ket_square (x := x) (a := 1) (by simpa using hx)
    have hzero : ket z = 0 := by
      ext i j
      simp [h, ket, Matrix.vecMulVec]
    rw [hzero, add_zero]
    exact projection_complement (ket_pos x).isHermitian hxx
  · have hi := (row_comparison hl hx hz hxz).2
    have h := hi.add ((ket_pos z).smul (div_nonneg hd (sub_nonneg.mpr hd1)))
    rwa [sub_add_cancel] at h

theorem uncoupled_ppt {x z : Fin 2 × ι → ℂ} {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hx : star x ⬝ᵥ x = 1) (hz : star z ⬝ᵥ z = ((1 - d : ℝ) : ℂ))
    (hxz : star x ⬝ᵥ z = 0) : PPT (1 + √2 • (ket x + ket z)) :=
  unit_ray_ppt ((ket_pos x).add (ket_pos z)) (rows_contract hd hd1 hx hz hxz)

end Zeta2

#print axioms Zeta2.trace_pt
#print axioms Zeta2.pt_floor
#print axioms Zeta2.unit_ray_ppt
#print axioms Zeta2.rows_contract
#print axioms Zeta2.uncoupled_ppt


/- Module ZetaCone -/


/-! The unnormalised separable cone, generated by positive tensor products.
The low-dimensional sufficiency theorem will be an explicit premise. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

variable {ι κ ν : Type}

inductive Sep : Matrix (κ × ι) (κ × ι) ℂ → Prop where
  | product {A : Matrix κ κ ℂ} {B : Matrix ι ι ℂ} :
      A.PosSemidef → B.PosSemidef → Sep (A ⊗ₖ B)
  | add {A B} : Sep A → Sep B → Sep (A + B)
  | scale {A} {r : ℝ} : 0 ≤ r → Sep A → Sep (r • A)

theorem product_pt (A : Matrix κ κ ℂ) (B : Matrix ι ι ℂ) :
    rowPT (A ⊗ₖ B) = Aᵀ ⊗ₖ B := by
  ext i j
  rfl

theorem sep_one [DecidableEq κ] [DecidableEq ι] :
    Sep (1 : Matrix (κ × ι) (κ × ι) ℂ) := by
  rw [← Matrix.one_kronecker_one]
  exact Sep.product Matrix.PosSemidef.one Matrix.PosSemidef.one

variable [Fintype κ] [Fintype ι]

theorem sep_ppt {A : Matrix (κ × ι) (κ × ι) ℂ} (h : Sep A) : PPT A := by
  induction h with
  | product ha hb =>
    refine ⟨ha.kronecker hb, ?_⟩
    rw [product_pt]
    exact ha.transpose.kronecker hb
  | add _ _ ha hb => exact ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  | scale hr _ ha => exact ⟨ha.1.smul hr, ha.2.smul hr⟩

variable [DecidableEq ι]

noncomputable def rowMap (U : Matrix ν κ ℂ) (A : Matrix (κ × ι) (κ × ι) ℂ) :
    Matrix (ν × ι) (ν × ι) ℂ :=
  (U ⊗ₖ (1 : Matrix ι ι ℂ)) * A * (U ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ

noncomputable def move (U : Matrix ν κ ℂ) (x : κ × ι → ℂ) : ν × ι → ℂ :=
  (U ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ x

theorem rowMap_product (U : Matrix ν κ ℂ) (A : Matrix κ κ ℂ) (B : Matrix ι ι ℂ) :
    rowMap U (A ⊗ₖ B) = (U * A * Uᴴ) ⊗ₖ B := by
  rw [rowMap, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one]

theorem rowMap_add (U : Matrix ν κ ℂ) (A B : Matrix (κ × ι) (κ × ι) ℂ) :
    rowMap U (A + B) = rowMap U A + rowMap U B := by
  unfold rowMap
  rw [Matrix.mul_add, Matrix.add_mul]

theorem rowMap_scale (U : Matrix ν κ ℂ) (A : Matrix (κ × ι) (κ × ι) ℂ) (r : ℝ) :
    rowMap U (r • A) = r • rowMap U A := by
  rw [rowMap, rowMap, Matrix.mul_smul, Matrix.smul_mul]

theorem sep_map [Finite ν] (U : Matrix ν κ ℂ) {A : Matrix (κ × ι) (κ × ι) ℂ} (h : Sep A) :
    Sep (rowMap U A) := by
  induction h with
  | product ha hb =>
    rw [rowMap_product]
    exact Sep.product (ha.mul_mul_conjTranspose_same U) hb
  | add _ _ ha hb => rw [rowMap_add]; exact Sep.add ha hb
  | scale hr _ ha => rw [rowMap_scale]; exact Sep.scale hr ha

theorem rowMap_ket (U : Matrix ν κ ℂ) (x : κ × ι → ℂ) :
    rowMap U (ket x) = ket (move U x) := by
  have h : (U ⊗ₖ (1 : Matrix ι ι ℂ)) * ket x =
      Matrix.vecMulVec (move U x) (star x) := Matrix.mul_vecMulVec _ _ _
  have ht := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, (ket_pos x).isHermitian.eq, Matrix.conjTranspose_vecMulVec,
    star_star] at ht
  rw [rowMap, Matrix.mul_assoc, ht, Matrix.mul_vecMulVec]
  rfl

theorem move_apply (U : Matrix ν κ ℂ) (x : κ × ι → ℂ) (i : ν) (a : ι) :
    move U x (i,a) = ∑ j, U i j * x (j,a) := by
  simp [move, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.one_apply]

theorem rowMap_unit [DecidableEq κ] [DecidableEq ν] {U : Matrix ν κ ℂ} (h : U * Uᴴ = 1) :
    rowMap U (1 : Matrix (κ × ι) (κ × ι) ℂ) = 1 := by
  rw [← Matrix.one_kronecker_one, rowMap_product, Matrix.mul_one, h, Matrix.one_kronecker_one]

theorem move_back [DecidableEq κ] [Fintype ν] {U : Matrix ν κ ℂ} (h : Uᴴ * U = 1)
    (x : κ × ι → ℂ) : move Uᴴ (move U x) = x := by
  unfold move
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, h, one_mul, Matrix.one_kronecker_one,
    Matrix.one_mulVec]

end Zeta2

#print axioms Zeta2.product_pt
#print axioms Zeta2.sep_one
#print axioms Zeta2.sep_ppt
#print axioms Zeta2.rowMap_product
#print axioms Zeta2.rowMap_add
#print axioms Zeta2.rowMap_scale
#print axioms Zeta2.sep_map
#print axioms Zeta2.rowMap_ket
#print axioms Zeta2.move_apply
#print axioms Zeta2.rowMap_unit
#print axioms Zeta2.move_back


/- Module ZetaTransport -/


/-! Isometric transport of inner products and the endpoint ray.
The inverse map for separability uses only a unitary on the first factor. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

variable {ι κ ν : Type} [Fintype κ] [Fintype ι] [Fintype ν]

omit [Fintype ν] in
theorem action_star (A : Matrix ν κ ℂ) (x : κ → ℂ) :
    star (A *ᵥ x) = star x ᵥ* Aᴴ := by
  funext j
  simp [Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul]

variable [DecidableEq ι] [DecidableEq κ]

theorem move_dot {U : Matrix ν κ ℂ} (h : Uᴴ * U = 1) (x y : κ × ι → ℂ) :
    star (move U x) ⬝ᵥ move U y = star x ⬝ᵥ y := by
  unfold move
  rw [action_star, ← Matrix.dotProduct_mulVec, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, h,
    one_mul, Matrix.one_kronecker_one, Matrix.one_mulVec]

noncomputable def rayOp (x y : κ × ι → ℂ) : Matrix (κ × ι) (κ × ι) ℂ :=
  1 + √2 • (ket x + ket y)

omit [Fintype ν] in
theorem rowMap_ray [DecidableEq ν] {U : Matrix ν κ ℂ}
    (h : U * Uᴴ = 1) (x y : κ × ι → ℂ) :
    rowMap U (rayOp x y) = rayOp (move U x) (move U y) := by
  rw [rayOp, rayOp, rowMap_add, rowMap_unit h, rowMap_scale,
    rowMap_add, rowMap_ket, rowMap_ket]

theorem sep_recover [DecidableEq ν] {U : Matrix ν κ ℂ}
    (h : Uᴴ * U = 1) {x y : κ × ι → ℂ}
    (hs : Sep (rayOp (move U x) (move U y))) : Sep (rayOp x y) := by
  have ht := sep_map Uᴴ hs
  have hu : Uᴴ * (Uᴴ)ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose, h]
  rwa [rowMap_ray hu, move_back h, move_back h] at ht

omit [DecidableEq κ] in
theorem move_comp {μ : Type} (U : Matrix μ ν ℂ) (V : Matrix ν κ ℂ)
    (x : κ × ι → ℂ) : move U (move V x) = move (U * V) x := by
  unfold move
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, one_mul]

omit [DecidableEq κ] in
theorem move_inverse [DecidableEq ν] {U : Matrix ν κ ℂ}
    (h : U * Uᴴ = 1) (x : ν × ι → ℂ) : move U (move Uᴴ x) = x := by
  rw [move_comp, h]
  unfold move
  rw [Matrix.one_kronecker_one, Matrix.one_mulVec]

end Zeta2

#print axioms Zeta2.action_star
#print axioms Zeta2.move_dot
#print axioms Zeta2.rowMap_ray
#print axioms Zeta2.sep_recover
#print axioms Zeta2.move_comp
#print axioms Zeta2.move_inverse


/- Module ZetaEmbedding -/


/-! Entries of a two-row embedding, in row-block notation. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

variable {ι κ ν : Type}

def strand (x : κ × ι → ℂ) (i : κ) (a : ι) : ℂ := x (i,a)

def sect (A : Matrix (κ × ι) (κ × ι) ℂ) (i j : κ) : Matrix ι ι ℂ :=
  Matrix.of fun a b => A (i,a) (j,b)

theorem sect_ext {A B : Matrix (κ × ι) (κ × ι) ℂ}
    (h : ∀ i j, sect A i j = sect B i j) : A = B := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  exact congrFun (congrFun (h i j) a) b

theorem sect_add (A B : Matrix (κ × ι) (κ × ι) ℂ) (i j : κ) :
    sect (A + B) i j = sect A i j + sect B i j := rfl

theorem sect_scale (A : Matrix (κ × ι) (κ × ι) ℂ) (c : ℝ) (i j : κ) :
    sect (c • A) i j = c • sect A i j := rfl

theorem sect_ket (x : κ × ι → ℂ) (i j : κ) :
    sect (ket x) i j = dyad (strand x i) (strand x j) := rfl

theorem sect_one [DecidableEq ι] [DecidableEq κ] (i j : κ) :
    sect (1 : Matrix (κ × ι) (κ × ι) ℂ) i j =
      if i = j then (1 : Matrix ι ι ℂ) else 0 := by
  ext a b
  by_cases e : i = j <;> simp [sect, Matrix.one_apply, e]

theorem sect_pair (A B C D : Matrix ι ι ℂ) (i j : Fin 2) :
    sect (pairBlocks A B C D) i j =
      if i = 0 then (if j = 0 then A else B) else (if j = 0 then C else D) := by
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def tailBlock (B : Matrix ι ι ℂ) : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ :=
  ket (fun i : Fin 3 => if i = 2 then 1 else 0) ⊗ₖ B

theorem sep_tail {B : Matrix ι ι ℂ} (hb : B.PosSemidef) : Sep (tailBlock B) :=
  Sep.product (ket_pos _) hb

theorem sect_tail (B : Matrix ι ι ℂ) (i j : Fin 3) :
    sect (tailBlock B) i j = if i = 2 ∧ j = 2 then B else 0 := by
  ext a b
  by_cases h : i = 2 <;> by_cases k : j = 2 <;>
    simp [sect, tailBlock, ket, Matrix.vecMulVec, h, k]

variable [Fintype ι] [DecidableEq ι]

theorem rowMap_entry [Fintype κ] (U : Matrix ν κ ℂ) (A : Matrix (κ × ι) (κ × ι) ℂ)
    (i j : ν) (a b : ι) :
    rowMap U A (i,a) (j,b) = ∑ l, (∑ k, U i k * A (k,a) (l,b)) * star (U j l) := by
  simp [rowMap, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul, mul_ite, apply_ite (starRingEnd ℂ)]

noncomputable def edgeMap (i j : Fin 3) : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun k r => if k = (if r = 0 then i else j) then 1 else 0

noncomputable def edge (i j : Fin 3) (A : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) :
    Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ := rowMap (edgeMap i j) A

theorem sep_edge (i j : Fin 3) {A : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ}
    (h : Sep A) : Sep (edge i j A) := sep_map _ h

theorem sect_edge (i j : Fin 3) (A : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) (k l : Fin 3) :
    sect (edge i j A) k l =
      (if l = i then (if k = i then sect A 0 0 else 0) +
        (if k = j then sect A 1 0 else 0) else 0) +
      (if l = j then (if k = i then sect A 0 1 else 0) +
        (if k = j then sect A 1 1 else 0) else 0) := by
  ext a b
  have entry (p : Prop) [Decidable p] (X Y : Matrix ι ι ℂ) :
      (if p then X else Y) a b = if p then X a b else Y a b := by
    split <;> rfl
  simp [sect, edge, rowMap_entry, edgeMap, Fin.sum_univ_two, entry,
    ite_mul, mul_ite, apply_ite (starRingEnd ℂ)]

end Zeta2

#print axioms Zeta2.sect_ext
#print axioms Zeta2.sect_add
#print axioms Zeta2.sect_scale
#print axioms Zeta2.sect_ket
#print axioms Zeta2.sect_one
#print axioms Zeta2.sect_pair
#print axioms Zeta2.sep_tail
#print axioms Zeta2.sect_tail
#print axioms Zeta2.rowMap_entry
#print axioms Zeta2.sep_edge
#print axioms Zeta2.sect_edge


/- Module ZetaJoin -/


/-! The nine block equalities in (6), for arbitrary second dimension.
All off-diagonal coefficients here are computed from the actual rows. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

variable {ι : Type}

def joinRows (x : Fin 2 × ι → ℂ) (b : ι → ℂ) (p : Fin 3 × ι) : ℂ :=
  if p.1 = 0 then x (0,p.2) else if p.1 = 1 then x (1,p.2) else b p.2

theorem join_strand (x : Fin 2 × ι → ℂ) (b : ι → ℂ) (i : Fin 3) :
    strand (joinRows x b) i =
      if i = 0 then strand x 0 else if i = 1 then strand x 1 else b := by
  fin_cases i <;> rfl

theorem dyad_self (x : ι → ℂ) : dyad x x = ket x := rfl

theorem dyad_zero_right (x : ι → ℂ) : dyad x 0 = 0 := by
  ext i j
  simp [dyad, Matrix.vecMulVec]

theorem dyad_zero_left (x : ι → ℂ) : dyad 0 x = 0 := by
  ext i j
  simp [dyad, Matrix.vecMulVec]

theorem dyad_rescale (x y : ι → ℂ) (a b : ℝ) :
    dyad (a • x) (b • y) = (a * b) • dyad x y := by
  ext i j
  simp [dyad, Matrix.vecMulVec, Complex.real_smul]
  ring

theorem scaled_cross (v b : ι → ℂ) {d q : ℝ} (hd : 0 ≤ d) :
    √2 • dyad (√q • v) (√d • b) = (√2 * √(d * q)) • dyad v b := by
  rw [dyad_rescale, smul_smul, Real.sqrt_mul hd, mul_comm (√q)]


theorem ket_nil : ket (0 : ι → ℂ) = 0 := dyad_zero_left _

theorem cross_adjoint (u t : ι → ℂ) :
    (√2 • dyad u t)ᴴ = √2 • dyad t u := by
  rw [Matrix.conjTranspose_smul, star_trivial, dyad_adjoint]

end Zeta2

#print axioms Zeta2.join_strand
#print axioms Zeta2.dyad_self
#print axioms Zeta2.dyad_zero_right
#print axioms Zeta2.dyad_zero_left
#print axioms Zeta2.dyad_rescale
#print axioms Zeta2.scaled_cross
#print axioms Zeta2.ket_nil
#print axioms Zeta2.cross_adjoint


/- Module ZetaAssembly -/


/-! Actual nine-block addition, including zero off-diagonal coupling. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

variable {ι : Type}
variable [Fintype ι] [DecidableEq ι]

theorem assemble_rows (x z : Fin 2 × ι → ℂ) (t : ι → ℂ) (A B C D : Matrix ι ι ℂ) :
    let F := √2 • dyad (strand z 0) t
    let G := √2 • dyad (strand z 1) t
    rayOp (joinRows x 0) (joinRows z t) =
      edge 0 1 (pairBlocks (1 - A) 0 0 (1 - B) + √2 • (ket x + ket z)) +
      edge 0 2 (pairBlocks A F Fᴴ C) + edge 1 2 (pairBlocks B G Gᴴ D) +
      tailBlock (1 + √2 • ket t - C - D) := by
  have h : (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2 ∧ (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 :=
    by decide
  dsimp only
  apply sect_ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rayOp, sect_edge, sect_add, sect_scale, sect_one, sect_ket, sect_pair, sect_tail,
      join_strand, h, dyad_adjoint, dyad_zero_left,
      dyad_zero_right, dyad_self, ket_nil] <;> abel

theorem assemble_uncoupled (x z : Fin 2 × ι → ℂ) (t : ι → ℂ)
    (h : z = 0 ∨ t = 0) :
    rayOp (joinRows x 0) (joinRows z t) =
      edge 0 1 (rayOp x z) + tailBlock (1 + √2 • ket t) := by
  have e : (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2 ∧ (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 :=
    by decide
  have ht (i : Fin 2) : dyad (strand z i) t = 0 ∧ dyad t (strand z i) = 0 := by
    rcases h with h | h
    · rw [h]
      exact ⟨dyad_zero_left _, dyad_zero_right _⟩
    · rw [h]
      exact ⟨dyad_zero_right _, dyad_zero_left _⟩
  apply sect_ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rayOp, sect_edge, sect_add, sect_scale, sect_one, sect_ket, sect_tail,
      join_strand, e, ht, dyad_zero_left, dyad_zero_right, dyad_self, ket_nil]

end Zeta2

#print axioms Zeta2.assemble_rows
#print axioms Zeta2.assemble_uncoupled


/- Module ZetaBottom -/


/-! No arbitrary completion of a missing projected row is needed. Any
unused part of the last diagonal block stays a positive product term. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

variable {ι : Type} [Fintype ι]

noncomputable def rejectRow (b u : ι → ℂ) : ι → ℂ := u - (star b ⬝ᵥ u) • b

theorem ket_vector (b u : ι → ℂ) : ket b *ᵥ u = (star b ⬝ᵥ u) • b := by
  funext j
  rw [ket_action, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem reject_orthogonal {b : ι → ℂ} (hb : star b ⬝ᵥ b = 1) (u : ι → ℂ) :
    star b ⬝ᵥ rejectRow b u = 0 := by
  rw [rejectRow, dotProduct_sub, dotProduct_smul, hb, smul_eq_mul, mul_one, sub_self]

theorem axis_for (w : ι → ℂ) :
    ∃ (f : ι → ℂ) (c : ℝ), f = c • w ∧ ket f * ket f = ket f ∧ ket f *ᵥ w = w := by
  rcases (mass_nonneg w).eq_or_lt with h | h
  · have he := mass_zero h.symm
    have h0 : ket w = 0 := by ext i j; simp [he, ket, Matrix.vecMulVec]
    refine ⟨w, 1, by rw [one_smul], by rw [h0, zero_mul], ?_⟩
    rw [h0, he, Matrix.zero_mulVec]
  · obtain ⟨hunit, he⟩ := unit_normalize h (dot_mass w)
    let f := (√(mass w))⁻¹ • w
    have hid : ket f * ket f = ket f := by
      simpa using ket_square (x := f) (a := 1) (by rw [Complex.ofReal_one]; exact hunit)
    have hf : ket f *ᵥ f = f := by rw [ket_vector, show star f ⬝ᵥ f = 1 from hunit, one_smul]
    refine ⟨f, _, rfl, hid, ?_⟩
    calc
      ket f *ᵥ w = ket f *ᵥ (√(mass w) • f) := by rw [show √(mass w) • f = w from he]
      _ = w := by rw [Matrix.mulVec_smul, hf]; exact he

theorem choose_row {b : ι → ℂ} (hb : star b ⬝ᵥ b = 1) (u : ι → ℂ) :
    ∃ (v f : ι → ℂ) (c : ℝ), star v ⬝ᵥ v = 1 ∧
      u = √(mass u) • v ∧ f = c • rejectRow b u ∧
      star b ⬝ᵥ f = 0 ∧ ket f * ket f = ket f ∧ (ket f + ket b) *ᵥ v = v := by
  obtain ⟨f, c, hc, hid, hfix⟩ := axis_for (rejectRow b u)
  have hbf : star b ⬝ᵥ f = 0 := by
    rw [hc, dotProduct_smul, reject_orthogonal hb, smul_zero]
  have hfb : star f ⬝ᵥ b = 0 := by rw [Matrix.star_dotProduct, hbf, star_zero]
  have hfb' : ket f *ᵥ b = 0 := by rw [ket_vector, hfb, zero_smul]
  rcases (mass_nonneg u).eq_or_lt with h | h
  · refine ⟨b, f, c, hb, ?_, hc, hbf, hid, ?_⟩
    · rw [← h, Real.sqrt_zero, zero_smul]; exact mass_zero h.symm
    · rw [Matrix.add_mulVec, hfb', zero_add, ket_vector, hb, one_smul]
  obtain ⟨hv, he⟩ := unit_normalize h (dot_mass u)
  have hu : (ket f + ket b) *ᵥ u = u := by
    rw [rejectRow, Matrix.mulVec_sub, Matrix.mulVec_smul, hfb', smul_zero, sub_zero] at hfix
    rw [Matrix.add_mulVec, hfix, ket_vector, sub_add_cancel]
  refine ⟨_, f, c, hv, he.symm, hc, hbf, hid, ?_⟩
  rw [Matrix.mulVec_smul, hu]

variable [DecidableEq ι]

theorem last_positive {b u v : ι → ℂ} {k j d : ℝ}
    (hb : star b ⬝ᵥ b = 1) (hu : ket u * ket u = ket u)
    (hv : ket v * ket v = ket v) (hbu : star b ⬝ᵥ u = 0)
    (hbv : star b ⬝ᵥ v = 0) (huv : star u ⬝ᵥ v = 0)
    (hd : 0 ≤ d) (hk : k + j ≤ 1 + √2 * d) :
    (1 + √2 • ket (√d • b) - (ket u + k • ket b) - (ket v + j • ket b)).PosSemidef := by
  have hbb : ket b * ket b = ket b := by
    simpa using ket_square (x := b) (a := 1) (by simpa using hb)
  have he : (ket b + ket u + ket v) * (ket b + ket u + ket v) = ket b + ket u + ket v := by
    simp only [add_mul, mul_add, hbb, hu, hv, (ket_perp hbu).1, (ket_perp hbu).2,
      (ket_perp hbv).1, (ket_perp hbv).2, (ket_perp huv).1, (ket_perp huv).2,
      add_zero, zero_add]
  have hh := projection_complement (((ket_pos b).add (ket_pos u)).add (ket_pos v)).isHermitian he
  have h := hh.add ((ket_pos b).smul (sub_nonneg.mpr hk))
  rw [ket_scale, Real.sq_sqrt hd]
  have heq : 1 + √2 • (d • ket b) - (ket u + k • ket b) - (ket v + j • ket b) =
      (1 - (ket b + ket u + ket v)) + (1 + √2 * d - (k + j)) • ket b := by module
  rwa [heq]

end Zeta2

#print axioms Zeta2.ket_vector
#print axioms Zeta2.reject_orthogonal
#print axioms Zeta2.axis_for
#print axioms Zeta2.choose_row
#print axioms Zeta2.last_positive


/- Module ZetaReduced -/



/-! Reduction to the low-dimensional theorem, used only on the three
two-row summands and on the uncoupled two-row block. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def SmallPPT (ι : Type) : Prop :=
  ∀ A : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ, PPT A → Sep A

theorem coupling_ppt {d q k g l : ℝ} (ht : RowTest ι d q k g l)
    {v b f : ι → ℂ} (hv : star v ⬝ᵥ v = 1) (hb : star b ⬝ᵥ b = 1)
    (hbf : star b ⬝ᵥ f = 0) (hs : (ket f + ket b) *ᵥ v = v) :
    let A := g • band l (ket v)
    let C := ket f + k • ket b
    let F := (√2 * √(d * q)) • dyad v b
    PPT (pairBlocks A F Fᴴ C) := by
  obtain ⟨h, h', _⟩ := ht v b f hv hb hbf hs
  refine ⟨blocks_pos h, ?_⟩
  rw [pt_blocks]
  exact blocks_pos h'

theorem reduced_case (small : SmallPPT ι) {x z : Fin 2 × ι → ℂ} {b : ι → ℂ} {d : ℝ}
    (hd : 0 < d) (hd1 : d < 1) (hx : star x ⬝ᵥ x = 1)
    (hz : star z ⬝ᵥ z = ((1 - d : ℝ) : ℂ)) (hxz : star x ⬝ᵥ z = 0)
    (hb : star b ⬝ᵥ b = 1) (hsort : mass (slice z 1) ≤ mass (slice z 0))
    (horth : star (rejectRow b (slice z 0)) ⬝ᵥ rejectRow b (slice z 1) = 0) :
    Sep (rayOp (joinRows x 0) (joinRows z (√d • b))) := by
  have hsum : mass (slice z 0) + mass (slice z 1) = 1 - d := by
    rw [← two_masses, mass, hz, Complex.ofReal_re]
  obtain ⟨v, u, a, hv, h₀, hu, hbu, hu₂, hsu⟩ := choose_row hb (slice z 0)
  obtain ⟨w, t, c, hw, h₁, ht, hbt, ht₂, hst⟩ := choose_row hb (slice z 1)
  have hut : star u ⬝ᵥ t = 0 := by
    rw [hu, ht, star_smul, smul_dotProduct, dotProduct_smul, horth, smul_zero, smul_zero]
  obtain ⟨k, j, g, f, l, _, _, _, hk, _, _, _, hr, hr', hH⟩ :=
    ppt_endpoint ι hd hd1 (mass_nonneg _) hsort hsum
  have hA : 1 - g • band 0 (ket v) = (1 - g) • (1 : Matrix ι ι ℂ) := by
    simp [band, sub_smul]
  rw [assemble_rows x z (√d • b) (g • band 0 (ket v)) (f • band l (ket w))
    (ket u + k • ket b) (ket t + j • ket b)]
  refine Sep.add (Sep.add (Sep.add (sep_edge _ _ (small _ ?_))
    (sep_edge _ _ (small _ ?_))) (sep_edge _ _ (small _ ?_)))
    (sep_tail (last_positive hb hu₂ ht₂ hbu hbt hut hd.le hk))
  · rw [hA]
    exact hH x z w hx hz hxz h₁ hw
  · rw [show strand z 0 = √(mass (slice z 0)) • v from h₀, scaled_cross _ _ hd.le]
    exact coupling_ppt hr hv hb hbu hsu
  · rw [show strand z 1 = √(mass (slice z 1)) • w from h₁, scaled_cross _ _ hd.le]
    exact coupling_ppt hr' hw hb hbt hst

theorem uncoupled_case (small : SmallPPT ι) {x z : Fin 2 × ι → ℂ} {t : ι → ℂ} {d : ℝ}
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hx : star x ⬝ᵥ x = 1)
    (hz : star z ⬝ᵥ z = ((1 - d : ℝ) : ℂ)) (hxz : star x ⬝ᵥ z = 0)
    (h : z = 0 ∨ t = 0) :
    Sep (rayOp (joinRows x 0) (joinRows z t)) := by
  rw [assemble_uncoupled x z t h]
  exact Sep.add (sep_edge _ _ (small _ (uncoupled_ppt hd hd1 hx hz hxz)))
    (sep_tail (Matrix.PosSemidef.one.add ((ket_pos t).smul (Real.sqrt_nonneg _))))

end Zeta2

#print axioms Zeta2.coupling_ppt
#print axioms Zeta2.reduced_case
#print axioms Zeta2.uncoupled_case


/- Module ZetaRows -/


/-! Orthogonalise the projections of the rows onto b-perp, then sort
by the masses of the full rows. These operations need not coincide. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

variable {ι : Type}

noncomputable def rejects [Fintype ι] (b : ι → ℂ) (z : Fin 2 × ι → ℂ) (p : Fin 2 × ι) : ℂ :=
  rejectRow b (slice z p.1) p.2

noncomputable def interchange : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then 0 else 1

theorem interchange_iso : interchangeᴴ * interchange = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [interchange, Matrix.mul_apply, Fin.sum_univ_two]

variable [Fintype ι] [DecidableEq ι]

theorem move_slice (U : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 × ι → ℂ) (i : Fin 2) :
    slice (move U z) i = U i 0 • slice z 0 + U i 1 • slice z 1 := by
  funext j
  rw [slice, move_apply, Fin.sum_univ_two]
  rfl

theorem reject_move (b : ι → ℂ) (z : Fin 2 × ι → ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (i : Fin 2) :
    rejectRow b (slice (move U z) i) = slice (move U (rejects b z)) i := by
  rw [move_slice, move_slice]
  have e (j : Fin 2) : slice (rejects b z) j = rejectRow b (slice z j) := rfl
  rw [e, e]
  unfold rejectRow
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  module

theorem rotated_orthogonal (b : ι → ℂ) (z : Fin 2 × ι → ℂ) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 ∧
      star (rejectRow b (slice (move U z) 0)) ⬝ᵥ rejectRow b (slice (move U z) 1) = 0 := by
  obtain ⟨U, u, v, _, _, hu, hu', hs, _, _, huv, _⟩ := two_rows (rejects b z)
  let y : Fin 2 × ι → ℂ := fun p => if p.1 = 0 then u p.2 else v p.2
  have hy : rejects b z = move U y := by
    funext ⟨i,j⟩
    rw [move_apply, Fin.sum_univ_two]
    exact hs i j
  refine ⟨Uᴴ, by rw [Matrix.conjTranspose_conjTranspose, hu'], ?_⟩
  rw [reject_move, reject_move, hy, move_back hu]
  exact huv

theorem sorted_rows (b : ι → ℂ) (z : Fin 2 × ι → ℂ) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 ∧
      mass (slice (move U z) 1) ≤ mass (slice (move U z) 0) ∧
      star (rejectRow b (slice (move U z) 0)) ⬝ᵥ rejectRow b (slice (move U z) 1) = 0 := by
  obtain ⟨U, hU, ho⟩ := rotated_orthogonal b z
  rcases le_total (mass (slice (move U z) 1)) (mass (slice (move U z) 0)) with h | h
  · exact ⟨U, hU, h, ho⟩
  have h₀ : slice (move (interchange * U) z) 0 = slice (move U z) 1 := by
    rw [← move_comp, move_slice interchange]
    simp [interchange]
  have h₁ : slice (move (interchange * U) z) 1 = slice (move U z) 0 := by
    rw [← move_comp, move_slice interchange]
    simp [interchange]
  refine ⟨interchange * U, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc interchangeᴴ,
      interchange_iso, one_mul, hU]
  · rwa [h₀, h₁]
  · rw [h₀, h₁, Matrix.star_dotProduct, ho, star_zero]

end Zeta2

#print axioms Zeta2.interchange_iso
#print axioms Zeta2.move_slice
#print axioms Zeta2.reject_move
#print axioms Zeta2.rotated_orthogonal
#print axioms Zeta2.sorted_rows


/- Module ZetaRotate -/



/-! The entire lower bound after finding one column with a zero last row.
No condition on the other column's row supports is needed. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

def keepRow (i : Fin 3) : Fin 2 := if i = 0 then 0 else 1

noncomputable def extendPair (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => if i = 2 then (if j = 2 then 1 else 0) else
    if j = 2 then 0 else U (keepRow i) (keepRow j)

theorem third_ne :
    (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2 ∧ (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 := by
  decide

theorem extend_iso {U : Matrix (Fin 2) (Fin 2) ℂ} (h : Uᴴ * U = 1) :
    (extendPair U)ᴴ * extendPair U = 1 := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, extendPair, keepRow,
      third_ne, h00, h01, h10, h11]

variable {ι : Type}

def upperRows (x : Fin 3 × ι → ℂ) (p : Fin 2 × ι) : ℂ :=
  if p.1 = 0 then x (0, p.2) else x (1, p.2)

theorem join_upper (x : Fin 3 × ι → ℂ) :
    joinRows (upperRows x) (strand x 2) = x := by
  funext ⟨i,a⟩
  fin_cases i <;> rfl

variable [Fintype ι]

theorem join_dot (x y : Fin 2 × ι → ℂ) (u v : ι → ℂ) :
    star (joinRows x u) ⬝ᵥ joinRows y v = star x ⬝ᵥ y + star u ⬝ᵥ v := by
  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
    joinRows, third_ne, add_assoc]

variable [DecidableEq ι]

theorem move_join (U : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 × ι → ℂ) (u : ι → ℂ) :
    move (extendPair U) (joinRows x u) = joinRows (move U x) u := by
  funext ⟨i,a⟩
  fin_cases i <;> simp [move_apply, Fin.sum_univ_three, Fin.sum_univ_two,
    extendPair, keepRow, joinRows, third_ne]

theorem arbitrary_rows (small : SmallPPT ι) {x z : Fin 2 × ι → ℂ} {t : ι → ℂ}
    (hx : star x ⬝ᵥ x = 1) (hz : star z ⬝ᵥ z + star t ⬝ᵥ t = 1)
    (hxz : star x ⬝ᵥ z = 0) : Sep (rayOp (joinRows x 0) (joinRows z t)) := by
  have hd := mass_nonneg t
  have ht : mass z + mass t = 1 := by
    simpa [mass] using congrArg Complex.re hz
  have hd1 : mass t ≤ 1 := by linarith only [ht, mass_nonneg z]
  have hz' : star z ⬝ᵥ z = ((1 - mass t : ℝ) : ℂ) := by
    rw [dot_mass, show mass z = 1 - mass t by linarith only [ht]]
  rcases hd.eq_or_lt with hz₀ | hp
  · exact uncoupled_case small hd hd1 hx hz' hxz (.inr (mass_zero hz₀.symm))
  rcases hd1.eq_or_lt with he | hl
  · exact uncoupled_case small hd hd1 hx hz' hxz (.inl (mass_zero (by linarith only [ht, he])))
  obtain ⟨hb, he⟩ := unit_normalize hp (dot_mass t)
  obtain ⟨U, hU, hsort, horth⟩ := sorted_rows ((√(mass t))⁻¹ • t) z
  have h := reduced_case small hp hl ((move_dot hU x x).trans hx)
    ((move_dot hU z z).trans hz') ((move_dot hU x z).trans hxz) hb hsort horth
  apply sep_recover (extend_iso hU)
  rw [move_join, move_join]
  rwa [he] at h

theorem zero_last_row (small : SmallPPT ι) {x y : Fin 3 × ι → ℂ}
    (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) (hxy : star x ⬝ᵥ y = 0)
    (hrow : strand x 2 = 0) : Sep (rayOp x y) := by
  have ex := join_upper x
  rw [hrow] at ex
  rw [← ex, ← join_upper y] at hxy ⊢
  rw [← ex, join_dot, star_zero, zero_dotProduct, add_zero] at hx
  rw [← join_upper y, join_dot] at hy
  rw [join_dot, star_zero, zero_dotProduct, add_zero] at hxy
  exact arbitrary_rows small hx hy hxy

end Zeta2

#print axioms Zeta2.third_ne
#print axioms Zeta2.extend_iso
#print axioms Zeta2.join_upper
#print axioms Zeta2.join_dot
#print axioms Zeta2.move_join
#print axioms Zeta2.arbitrary_rows
#print axioms Zeta2.zero_last_row


/- Module ZetaPlane -/


/-! A singular square reshaping can be moved entirely into two rows. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

abbrev QIndex := Fin 3 × Fin 3

def squareRows (x : QIndex → ℂ) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of (strand x)

theorem permute_iso {U : Matrix (Fin 3) (Fin 3) ℂ} (h : Uᴴ * U = 1)
    (e : Equiv.Perm (Fin 3)) : (U.submatrix e id)ᴴ * U.submatrix e id = 1 := by
  ext i j
  have he : ((U.submatrix e id)ᴴ * U.submatrix e id) i j = (Uᴴ * U) i j :=
    Equiv.sum_comp e (fun k => star (U k i) * U k j)
  rw [he, h]

theorem zero_rotated_row (X : Matrix (Fin 3) (Fin 3) ℂ) (hx : X.det = 0) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℂ, Uᴴ * U = 1 ∧ ∀ j, (U * X) 2 j = 0 := by
  have h := (Matrix.posSemidef_self_mul_conjTranspose X).isHermitian
  let U : Matrix (Fin 3) (Fin 3) ℂ := h.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (h.eigenvalues i : ℂ))
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hu' : U * Uᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have he : X * Xᴴ = U * D * Uᴴ := h.spectral_theorem
  let L := Uᴴ * X
  have hL : L * Lᴴ = D := by
    unfold L
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.mul_assoc Uᴴ X, he, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ,
      hu, one_mul, Matrix.mul_assoc, hu, mul_one]
  have hd : D.det = 0 := by
    rw [← hL, Matrix.det_mul, show L.det = 0 by rw [show L = Uᴴ * X from rfl,
      Matrix.det_mul, hx, mul_zero], zero_mul]
  rw [show D = Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) from rfl,
    Matrix.det_diagonal] at hd
  obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hd
  have hr : (fun j => L k j) = 0 := by
    apply dotProduct_star_self_eq_zero.mp
    rw [dotProduct_comm]
    change (L * Lᴴ) k k = 0
    rw [hL]
    exact (Matrix.diagonal_apply_eq _ _).trans hk
  let e : Equiv.Perm (Fin 3) := Equiv.swap 2 k
  refine ⟨Uᴴ.submatrix e id, permute_iso (U := Uᴴ) (by rw [Matrix.conjTranspose_conjTranspose,
    hu']) e, ?_⟩
  intro j
  change L (e 2) j = 0
  rw [show e 2 = k by simp [e]]
  exact congrFun hr j

theorem singular_case (small : SmallPPT (Fin 3)) {x y : QIndex → ℂ}
    (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) (hxy : star x ⬝ᵥ y = 0)
    (hs : (squareRows x).det = 0) : Sep (rayOp x y) := by
  obtain ⟨U, hU, hz⟩ := zero_rotated_row (squareRows x) hs
  apply sep_recover hU
  apply zero_last_row small ((move_dot hU x x).trans hx) ((move_dot hU y y).trans hy)
    ((move_dot hU x y).trans hxy)
  funext j
  rw [strand, move_apply]
  exact hz j

end Zeta2

#print axioms Zeta2.permute_iso
#print axioms Zeta2.zero_rotated_row
#print axioms Zeta2.singular_case


/- Module ZetaMix -/


/-! An explicit unitary change of the two columns spanning a projection.
It turns any vector x-cy into the first normalised column. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

variable {ι : Type}

theorem mix_sum (x y : ι → ℂ) (c : ℂ) :
    ket (x - c • y) + ket (star c • x + y) = (1 + ‖c‖ ^ 2 : ℝ) • (ket x + ket y) := by
  ext i j
  have h : ((‖c‖ ^ 2 : ℝ) : ℂ) = c * star c := by
    rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  rw [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_add, h]
  simp [ket, Matrix.vecMulVec]
  ring

variable [Fintype ι]

theorem mix_inner {x y : ι → ℂ} (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1)
    (hxy : star x ⬝ᵥ y = 0) (c : ℂ) :
    let w := x - c • y
    let z := star c • x + y
    star w ⬝ᵥ w = ((1 + ‖c‖ ^ 2 : ℝ) : ℂ) ∧
      star z ⬝ᵥ z = ((1 + ‖c‖ ^ 2 : ℝ) : ℂ) ∧ star w ⬝ᵥ z = 0 := by
  have hyx : star y ⬝ᵥ x = 0 := by rw [Matrix.star_dotProduct, hxy, star_zero]
  have h : ((‖c‖ ^ 2 : ℝ) : ℂ) = c * star c := by
    rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  dsimp only
  rw [Complex.ofReal_add, h]
  simp only [star_add, star_sub, star_smul, star_star, sub_dotProduct, add_dotProduct,
    smul_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul, hx, hy, hxy, hyx,
    smul_eq_mul, Complex.ofReal_one]
  constructor
  · ring
  constructor <;> ring

theorem mix_columns {x y : ι → ℂ} (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1)
    (hxy : star x ⬝ᵥ y = 0) (c : ℂ) :
    ∃ (u v : ι → ℂ) (a : ℝ), star u ⬝ᵥ u = 1 ∧ star v ⬝ᵥ v = 1 ∧ star u ⬝ᵥ v = 0 ∧
      u = a • (x - c • y) ∧ ket x + ket y = ket u + ket v := by
  let w := x - c • y
  let z := star c • x + y
  let a := 1 + ‖c‖ ^ 2
  have ha : 0 < a := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  obtain ⟨hw, hz, hwz⟩ := mix_inner hx hy hxy c
  have hu := (unit_normalize ha hw).1
  have hv := (unit_normalize ha hz).1
  refine ⟨(√a)⁻¹ • w, (√a)⁻¹ • z, (√a)⁻¹, hu, hv, ?_, rfl, ?_⟩
  · rw [star_smul, smul_dotProduct, dotProduct_smul,
      show star w ⬝ᵥ z = 0 from hwz, smul_zero, smul_zero]
  · rw [ket_scale, ket_scale, ← smul_add, show ket w + ket z = a • (ket x + ket y)
      from mix_sum x y c, smul_smul, inv_pow, Real.sq_sqrt ha.le, inv_mul_cancel₀ ha.ne', one_smul]

end Zeta2

#print axioms Zeta2.mix_sum
#print axioms Zeta2.mix_inner
#print axioms Zeta2.mix_columns


/- Module ZetaPencil -/





/-! Find a singular column in any two-plane of 3-by-3 matrices. If the
second column already has zero determinant, exchange the columns. Otherwise
use an eigenvalue of the quotient. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

theorem pencil_root (X Y : Matrix (Fin 3) (Fin 3) ℂ) (hy : Y.det ≠ 0) :
    ∃ c : ℂ, (X - c • Y).det = 0 := by
  let M := X * Y⁻¹
  have hd : 0 < M.charpoly.degree := by
    apply Polynomial.natDegree_pos_iff_degree_pos.mp
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    decide
  obtain ⟨c, hc⟩ := Complex.exists_root hd
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hc
  have he : Matrix.scalar (Fin 3) c = c • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    change Matrix.diagonal (fun _ : Fin 3 => c) = _
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [he] at hc
  have h : X - c • Y = -((c • (1 : Matrix (Fin 3) (Fin 3) ℂ) - M) * Y) := by
    unfold M
    rw [sub_mul, Matrix.smul_mul, one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Y (isUnit_iff_ne_zero.mpr hy), mul_one, neg_sub]
  exact ⟨c, by rw [h, Matrix.det_neg, Matrix.det_mul, hc, zero_mul, mul_zero]⟩

theorem two_plane (small : SmallPPT (Fin 3)) {x y : QIndex → ℂ}
    (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) (hxy : star x ⬝ᵥ y = 0) :
    Sep (rayOp x y) := by
  by_cases h : (squareRows y).det = 0
  · have hyx : star y ⬝ᵥ x = 0 := by rw [Matrix.star_dotProduct, hxy, star_zero]
    have hs := singular_case small hy hx hyx h
    rwa [rayOp, add_comm (ket y)] at hs
  obtain ⟨c, hc⟩ := pencil_root (squareRows x) (squareRows y) h
  obtain ⟨u, v, a, hu, hv, huv, he, hsum⟩ := mix_columns hx hy hxy c
  have e : squareRows u = a • (squareRows x - c • squareRows y) := by rw [he]; rfl
  have hz : (squareRows u).det = 0 := by
    rw [e, Matrix.det_smul_of_tower, hc, smul_zero]
  rw [rayOp, hsum]
  exact singular_case small hu hv huv hz

end Zeta2

#print axioms Zeta2.pencil_root
#print axioms Zeta2.two_plane


/- Module LowFactor -/




/-! A minimal rectangular factor and a left inverse, from the nonzero
eigenvalues of a positive semidefinite complex matrix. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

variable {ι κ ν : Type}

abbrev Sq (ι : Type) := Matrix ι ι ℂ
abbrev Two (ι : Type) := Fin 2 × ι

noncomputable def pushM [Fintype κ] (L : Matrix ι κ ℂ) (X : Sq κ) : Sq ι := L * X * Lᴴ

theorem push_adjoint [Fintype κ] (L : Matrix ι κ ℂ) (X : Sq κ) :
    (pushM L X)ᴴ = pushM L Xᴴ := by
  rw [pushM, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul, ← Matrix.mul_assoc, pushM]

theorem push_comp [Fintype κ] [Fintype ν] (L : Matrix ι κ ℂ) (R : Matrix κ ν ℂ) (X : Sq ν) :
    pushM L (pushM R X) = pushM (L * R) X := by
  simp only [pushM, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem push_left_cancel [Fintype κ] [Fintype ι] [DecidableEq κ]
    {L : Matrix ι κ ℂ} {R : Matrix κ ι ℂ} (h : R * L = 1)
    {X : Sq κ} (hz : pushM L X = 0) : X = 0 := by
  have e := congrArg (pushM R) hz
  rw [push_comp, h] at e
  simpa [pushM] using e

theorem push_rank [Fintype ι] [Fintype κ] (L : Matrix ι κ ℂ) (X : Sq κ) :
    (pushM L X).rank ≤ X.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

variable [Fintype ι] [DecidableEq ι]

theorem low_factor {M : Sq ι} (h : M.PosSemidef) :
    ∃ (W : Matrix ι (Fin M.rank) ℂ) (R : Matrix (Fin M.rank) ι ℂ),
      W * Wᴴ = M ∧ R * W = 1 := by
  classical
  let H := h.isHermitian
  let vals := H.eigenvalues
  let U : Sq ι := H.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self H.eigenvectorUnitary
  have hd : M = U * Matrix.diagonal (fun i => (vals i : ℂ)) * Uᴴ := H.spectral_theorem
  let S := {i : ι // vals i ≠ 0}
  have hc : Fintype.card S = M.rank := H.rank_eq_card_non_zero_eigs.symm
  let e := (Fintype.equivFinOfCardEq hc).symm
  let f : Fin M.rank → ι := fun i => (e i).val
  let s : Fin M.rank → ℂ := fun i => (√(vals (f i)) : ℂ)
  have nz (i : Fin M.rank) : s i ≠ 0 := by
    have t : vals (f i) ≠ 0 := (e i).property
    have p : 0 < vals (f i) := lt_of_le_of_ne (h.eigenvalues_nonneg _) (Ne.symm t)
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr p).ne'
  let W : Matrix ι (Fin M.rank) ℂ := Matrix.of fun i j => U i (f j) * s j
  let R : Matrix (Fin M.rank) ι ℂ := Matrix.of fun i j => (s i)⁻¹ * star (U j (f i))
  refine ⟨W, R, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    let g : ι → ℂ := fun k => U i k * vals k * star (U j k)
    calc
      (W * Wᴴ) i j = ∑ k : Fin M.rank, g (f k) := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        have es : s k * star (s k) = (vals (f k) : ℂ) := by
          dsimp only [s]
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq]
          exact congrArg Complex.ofReal (Real.sq_sqrt (h.eigenvalues_nonneg (f k)))
        change U i (f k) * s k * star (U j (f k) * s k) = _
        rw [star_mul]
        dsimp only [g]
        rw [← es]
        ring
      _ = ∑ k : S, g k.val := e.sum_comp (fun k : S => g k.val)
      _ = ∑ k : ι, g k := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun k => vals k ≠ 0) g]
        have hzero : ∑ k : {i : ι // ¬ vals i ≠ 0}, g k.val = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          simp [g, not_not.mp k.property]
        rw [hzero, add_zero]
      _ = M i j := by
        have he := congrFun (congrFun hd i) j
        rw [Matrix.mul_apply] at he
        simpa only [g, Matrix.mul_diagonal, Matrix.conjTranspose_apply] using he.symm
  · apply Matrix.ext
    intro i j
    have hh : (∑ k, star (U k (f i)) * U k (f j)) =
        if f i = f j then 1 else 0 := by
      change (Uᴴ * U) (f i) (f j) = _
      rw [hu, Matrix.one_apply]
    calc
      (R * W) i j = (s i)⁻¹ * (∑ k, star (U k (f i)) * U k (f j)) * s j := by
        rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [R, W, Matrix.of_apply]
        ring
      _ = _ := by
        rw [hh, Matrix.one_apply]
        by_cases hij : i = j
        · subst j
          simp [nz i]
        have hne : f i ≠ f j := fun eq => hij (e.injective (Subtype.ext eq))
        simp [hne, hij]

end Zeta2

#print axioms Zeta2.push_adjoint
#print axioms Zeta2.push_comp
#print axioms Zeta2.push_left_cancel
#print axioms Zeta2.push_rank
#print axioms Zeta2.low_factor


/- Module LowEdge -/


/-! A largest eigenvalue exposes a boundary direction. The same real
parameter is used for the two faces of the PPT intersection. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem low_top [Nonempty ι] {X : Sq ι} (h : X.IsHermitian) :
    ∃ a : ℝ, (a • (1 : Sq ι) - X).PosSemidef ∧
      (a • (1 : Sq ι) - X).rank < Fintype.card ι ∧
      (X.trace = 0 → X ≠ 0 → 0 < a) := by
  classical
  let c := h.eigenvalues
  let U : Sq ι := h.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hd : X = U * Matrix.diagonal (fun i => (c i : ℂ)) * Uᴴ := h.spectral_theorem
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  let a := c k
  let d (i : ι) := ((a - c i : ℝ) : ℂ)
  have he : a • (1 : Sq ι) - X = pushM U (Matrix.diagonal d) := by
    have e : Matrix.diagonal d = a • (1 : Sq ι) - Matrix.diagonal (fun i => (c i : ℂ)) := by
      ext i j
      by_cases h' : i = j
      · subst j
        simp [d, Complex.real_smul]
      · simp [h']
    rw [pushM, e, Matrix.mul_sub, Matrix.mul_smul, mul_one, Matrix.sub_mul,
      Matrix.smul_mul, hu, ← hd]
  have pos : (Matrix.diagonal d).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hk i (Finset.mem_univ i)), rfl⟩
  refine ⟨a, by rw [he]; exact pos.mul_mul_conjTranspose_same U, ?_, ?_⟩
  · rw [he]
    apply lt_of_le_of_lt (push_rank U _)
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
    apply Finset.card_lt_univ_of_notMem (x := k)
    exact fun e => (Finset.mem_filter.mp e).2 (show d k = 0 by simp [d, a])
  · intro htr hn
    by_contra! ha
    have e : ∑ i, c i = 0 := by
      rw [h.trace_eq_sum_eigenvalues] at htr
      apply Complex.ofReal_eq_zero.mp
      rw [Complex.ofReal_sum]
      exact htr
    have hc (i : ι) : c i ≤ 0 := (hk i (Finset.mem_univ i)).trans ha
    have hz (i : ι) : c i = 0 := by
      by_contra hne
      have hlt : ∑ j, c j < 0 :=
        Finset.sum_neg' (fun j _ => hc j) ⟨i, Finset.mem_univ i, (hc i).lt_of_ne hne⟩
      exact ne_of_lt hlt e
    apply hn
    rw [hd]
    simp [hz]

omit [Fintype ι] in
theorem low_raise {X : Sq ι} {a b : ℝ} (ha : (a • (1 : Sq ι) - X).PosSemidef)
    (hab : a ≤ b) : (b • (1 : Sq ι) - X).PosSemidef := by
  have h := ha.add ((Matrix.PosSemidef.one : (1 : Sq ι).PosSemidef).smul
    (sub_nonneg.mpr hab))
  rwa [add_comm, sub_smul, sub_add_sub_cancel] at h

theorem low_edge [Nonempty ι] [Nonempty κ] {X : Sq ι} {Y : Sq κ}
    (hx : X.IsHermitian) (hy : Y.IsHermitian) (ht : X.trace = 0) (hn : X ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ (a • (1 : Sq ι) - X).PosSemidef ∧
      (a • (1 : Sq κ) - Y).PosSemidef ∧
      (a • (1 : Sq ι) - X).rank + (a • (1 : Sq κ) - Y).rank <
        Fintype.card ι + Fintype.card κ := by
  obtain ⟨a, pa, ra, ha⟩ := low_top hx
  obtain ⟨b, pb, rb, _⟩ := low_top hy
  rcases le_total b a with h | h
  · exact ⟨a, ha ht hn, pa, low_raise pb h, Nat.add_lt_add_of_lt_of_le ra
      (Matrix.rank_le_card_width _)⟩
  exact ⟨b, (ha ht hn).trans_le h, low_raise pa h, pb, Nat.add_lt_add_of_le_of_lt
    (Matrix.rank_le_card_width _) rb⟩

end Zeta2

#print axioms Zeta2.low_top
#print axioms Zeta2.low_raise
#print axioms Zeta2.low_edge


/- Module LowSplit -/


/-! Splitting a PPT matrix along a common Hermitian perturbation of
the two positive cones. The induction parameter is the sum of ranks. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

variable {ι κ ν : Type}

theorem low_trace_rank [Fintype ι] [DecidableEq ι] {M : Sq ι}
    (hm : M.PosSemidef) (hne : M ≠ 0) : 0 < M.rank := by
  classical
  let H := hm.isHermitian
  rw [H.rank_eq_card_non_zero_eigs, Fintype.card_pos_iff]
  by_contra h
  have hz (i : ι) : H.eigenvalues i = 0 :=
    not_not.mp (fun e => h ⟨⟨i, e⟩⟩)
  exact hne (hm.trace_eq_zero_iff.mp (by rw [H.trace_eq_sum_eigenvalues]; simp [hz]))

theorem low_sep_zero : Sep (0 : Sq (Two ι)) := by
  have h := Sep.product (Matrix.PosSemidef.zero : (0 : Sq (Fin 2)).PosSemidef)
    (Matrix.PosSemidef.zero : (0 : Sq ι).PosSemidef)
  simpa using h

theorem low_pt_nonzero {M : Sq (Two ι)} (h : M ≠ 0) : rowPT M ≠ 0 := by
  intro e
  apply h
  rw [← pt_involutive M, e]
  rfl

variable [Fintype ι]

def LowIH (M : Sq (Two ι)) : Prop :=
  ∀ A : Sq (Two ι), PPT A → A.rank + (rowPT A).rank < M.rank + (rowPT M).rank → Sep A

variable [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

theorem low_half [Nonempty κ] [Nonempty ν] {M : Sq (Two ι)} (ih : LowIH M)
    {W : Matrix (Two ι) κ ℂ} {V : Matrix (Two ι) ν ℂ}
    (hw : W * Wᴴ = M) (hv : V * Vᴴ = rowPT M)
    (hr : Fintype.card κ = M.rank) (hs : Fintype.card ν = (rowPT M).rank)
    {X : Sq κ} {Y : Sq ν} (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (ht : X.trace = 0) (hn : X ≠ 0) (he : rowPT (pushM W X) = pushM V Y) :
    ∃ a : ℝ, 0 < a ∧ Sep (a • M - pushM W X) := by
  obtain ⟨a, ha, px, py, hh⟩ := low_edge hx hy ht hn
  have ex : a • M - pushM W X = pushM W (a • (1 : Sq κ) - X) := by
    rw [pushM, pushM, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.sub_mul, Matrix.smul_mul, hw]
  have ey : rowPT (a • M - pushM W X) = pushM V (a • (1 : Sq ν) - Y) := by
    change a • rowPT M - rowPT (pushM W X) = _
    rw [he, pushM, pushM, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.sub_mul, Matrix.smul_mul, hv]
  refine ⟨a, ha, ih _ ⟨?_, ?_⟩ ?_⟩
  · rw [ex]
    exact px.mul_mul_conjTranspose_same W
  · rw [ey]
    exact py.mul_mul_conjTranspose_same V
  · rw [hr, hs] at hh
    rw [ey, ex]
    exact lt_of_le_of_lt (Nat.add_le_add (push_rank _ _) (push_rank _ _)) hh

theorem low_split [Nonempty κ] [Nonempty ν] {M : Sq (Two ι)} (ih : LowIH M)
    {W : Matrix (Two ι) κ ℂ} {V : Matrix (Two ι) ν ℂ}
    (hw : W * Wᴴ = M) (hv : V * Vᴴ = rowPT M)
    (hr : Fintype.card κ = M.rank) (hs : Fintype.card ν = (rowPT M).rank)
    {X : Sq κ} {Y : Sq ν} (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (ht : X.trace = 0) (hn : X ≠ 0) (he : rowPT (pushM W X) = pushM V Y) :
    Sep M := by
  obtain ⟨a, ha, sa⟩ := low_half ih hw hv hr hs hx hy ht hn he
  have hn' : -X ≠ 0 := neg_ne_zero.mpr hn
  have he' : rowPT (pushM W (-X)) = pushM V (-Y) := by
    rw [pushM, pushM, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul]
    exact congrArg Neg.neg he
  obtain ⟨b, hb, sb⟩ := low_half ih hw hv hr hs hx.neg hy.neg
    (by rw [Matrix.trace_neg, ht, neg_zero]) hn' he'
  have s := Sep.add sa sb
  have eq : a • M - pushM W X + (b • M - pushM W (-X)) = (a + b) • M := by
    rw [pushM, pushM, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, add_smul]
    abel
  rw [eq] at s
  have hp := add_pos ha hb
  have z := Sep.scale (inv_pos.mpr hp).le s
  rwa [smul_smul, inv_mul_cancel₀ hp.ne', one_smul] at z

end Zeta2

#print axioms Zeta2.low_trace_rank
#print axioms Zeta2.low_sep_zero
#print axioms Zeta2.low_pt_nonzero
#print axioms Zeta2.low_half
#print axioms Zeta2.low_split


/- Module LowDimension -/


/-! Complex-linear rank count. A traceless direction in the common
matrix supports can be made Hermitian without losing its nonzero part. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]

noncomputable def low_constraints (W : Matrix (Two ι) κ ℂ) (V : Matrix (Two ι) ν ℂ) :
    (Sq κ × Sq ν) →ₗ[ℂ] (Sq (Two ι) × ℂ) where
  toFun Z := (rowPT (pushM W Z.1) - pushM V Z.2, Z.1.trace)
  map_add' := by
    rintro ⟨X,Y⟩ ⟨P,Q⟩
    apply Prod.ext
    · change rowPT (pushM W (X + P)) - pushM V (Y + Q) =
        rowPT (pushM W X) - pushM V Y + (rowPT (pushM W P) - pushM V Q)
      simp only [pushM, Matrix.mul_add, Matrix.add_mul]
      exact add_sub_add_comm _ _ _ _
    · exact Matrix.trace_add _ _
  map_smul' := by
    rintro c ⟨X,Y⟩
    apply Prod.ext
    · change rowPT (pushM W (c • X)) - pushM V (c • Y) =
        c • (rowPT (pushM W X) - pushM V Y)
      simp only [pushM, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      rfl
    · exact Matrix.trace_smul _ _

omit [Fintype ι] in
theorem low_pt_adj (M : Sq (Two ι)) : rowPT Mᴴ = (rowPT M)ᴴ := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  rfl

omit [Fintype ι] in
theorem low_realpart {W : Matrix (Two ι) κ ℂ} {V : Matrix (Two ι) ν ℂ}
    {X : Sq κ} {Y : Sq ν} (he : rowPT (pushM W X) = pushM V Y) :
    rowPT (pushM W (X + Xᴴ)) = pushM V (Y + Yᴴ) := by
  have ht := congrArg Matrix.conjTranspose he
  rw [← low_pt_adj, push_adjoint, push_adjoint] at ht
  have e := congrArg₂ (fun p q : Sq (Two ι) => p + q) he ht
  simp only [pushM, Matrix.mul_add, Matrix.add_mul] at e ⊢
  exact e

omit [Fintype ι] in
theorem low_make_real {W : Matrix (Two ι) κ ℂ} {V : Matrix (Two ι) ν ℂ}
    {X : Sq κ} {Y : Sq ν} (hn : X ≠ 0) (ht : X.trace = 0)
    (he : rowPT (pushM W X) = pushM V Y) :
    ∃ (A : Sq κ) (B : Sq ν), A.IsHermitian ∧ B.IsHermitian ∧
      A.trace = 0 ∧ A ≠ 0 ∧ rowPT (pushM W A) = pushM V B := by
  have symm (σ : Type) (P : Sq σ) : (P + Pᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm]
  by_cases e : X + Xᴴ = 0
  · have hsk : Xᴴ = -X := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e)
    have hne : Complex.I • X + (Complex.I • X)ᴴ ≠ 0 := by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, hsk, neg_smul,
        smul_neg, neg_neg, ← two_smul ℂ, smul_smul]
      exact smul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hn
    have hie : rowPT (pushM W (Complex.I • X)) = pushM V (Complex.I • Y) := by
      simp only [pushM, Matrix.mul_smul, Matrix.smul_mul]
      exact congrArg (Complex.I • ·) he
    exact ⟨_, _, symm _ _, symm _ _, by simp [Matrix.trace_conjTranspose, ht],
      hne, low_realpart hie⟩
  exact ⟨_, _, symm _ _, symm _ _, by simp [Matrix.trace_conjTranspose, ht], e, low_realpart he⟩

theorem low_kernel_direction [DecidableEq ν] {W : Matrix (Two ι) κ ℂ}
    {V : Matrix (Two ι) ν ℂ} {S : Matrix ν (Two ι) ℂ} (hs : S * V = 1)
    (big : (2 * Fintype.card ι) ^ 2 + 1 < Fintype.card κ ^ 2 + Fintype.card ν ^ 2) :
    ∃ (X : Sq κ) (Y : Sq ν), X.IsHermitian ∧ Y.IsHermitian ∧
      X.trace = 0 ∧ X ≠ 0 ∧ rowPT (pushM W X) = pushM V Y := by
  have dim : Module.finrank ℂ (Sq (Two ι) × ℂ) < Module.finrank ℂ (Sq κ × Sq ν) := by
    simpa [Sq, Two, Module.finrank_prod, Module.finrank_matrix, Fintype.card_prod, sq] using big
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := low_constraints W V) dim
  obtain ⟨⟨X, Y⟩, h, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker] at h
  change (rowPT (pushM W X) - pushM V Y, X.trace) = (0,0) at h
  obtain ⟨he, ht⟩ := Prod.mk.inj h
  have e := sub_eq_zero.mp he
  refine low_make_real ?_ ht e
  intro hz
  rw [hz, show pushM W 0 = 0 by simp [pushM], show rowPT (0 : Sq (Two ι)) = 0 by rfl] at e
  exact hn (Prod.ext hz (push_left_cancel hs e.symm))

theorem low_rank_limit [DecidableEq ι] {M : Sq (Two ι)}
    (h : PPT M) (ih : LowIH M) (ns : ¬Sep M) :
    M.rank ^ 2 + (rowPT M).rank ^ 2 ≤ (2 * Fintype.card ι) ^ 2 + 1 := by
  by_contra! big
  have hn : M ≠ 0 := fun e => ns (e.symm ▸ low_sep_zero)
  let : Nonempty (Fin M.rank) := Fin.pos_iff_nonempty.mp (low_trace_rank h.1 hn)
  let : Nonempty (Fin (rowPT M).rank) :=
    Fin.pos_iff_nonempty.mp (low_trace_rank h.2 (low_pt_nonzero hn))
  obtain ⟨W, _, hw, _⟩ := low_factor h.1
  obtain ⟨V, S, hv, hs⟩ := low_factor h.2
  obtain ⟨X, Y, hx, hy, ht, hn', he⟩ := low_kernel_direction (W := W) hs (by simpa using big)
  exact ns (low_split ih hw hv (Fintype.card_fin _) (Fintype.card_fin _) hx hy ht hn' he)

end Zeta2

#print axioms Zeta2.low_pt_adj
#print axioms Zeta2.low_realpart
#print axioms Zeta2.low_make_real
#print axioms Zeta2.low_kernel_direction
#print axioms Zeta2.low_rank_limit


/- Module LowInner -/


/-! Complex column identities. The inner product is linear on the right. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

variable {ι : Type} [Fintype ι]

noncomputable def br (x y : ι → ℂ) : ℂ := star x ⬝ᵥ y
noncomputable def disc (x y : ι → ℂ) : ℂ := br x x * br x x - br x y * br y x

theorem br_star (x y : ι → ℂ) : star (br x y) = br y x := by
  exact (Matrix.star_dotProduct y x).symm

theorem br_zero {x : ι → ℂ} (hx : br x x = 0) : x = 0 :=
  dotProduct_star_self_eq_zero.mp hx

theorem br_nz {x : ι → ℂ} (hx : x ≠ 0) : br x x ≠ 0 := fun h => hx (br_zero h)

theorem br_a (x y z : ι → ℂ) : br x (y + z) = br x y + br x z :=
  dotProduct_add _ _ _

theorem br_s (x y z : ι → ℂ) : br x (y - z) = br x y - br x z :=
  dotProduct_sub _ _ _

theorem br_c (x y : ι → ℂ) (a : ℂ) : br x (a • y) = a * br x y :=
  dotProduct_smul _ _ _

theorem br_ac (x y : ι → ℂ) (a : ℂ) : br (a • x) y = star a * br x y := by
  rw [br, star_smul, smul_dotProduct]
  rfl

theorem br_lsub (x y z : ι → ℂ) : br (x - y) z = br x z - br y z := by
  rw [br, star_sub, sub_dotProduct]; rfl

theorem br_move (A : Sq ι) (x y : ι → ℂ) : br (A *ᵥ x) y = br x (Aᴴ *ᵥ y) := by
  rw [br, br, action_star, Matrix.dotProduct_mulVec]

theorem br_back (A : Sq ι) (x y : ι → ℂ) : br (Aᴴ *ᵥ x) y = br x (A *ᵥ y) := by
  rw [br_move, Matrix.conjTranspose_conjTranspose]

theorem low_ket_mv (x y : ι → ℂ) : ket x *ᵥ y = br x y • x := by
  funext i
  simp only [ket, Matrix.mulVec, dotProduct, Matrix.vecMulVec, Matrix.of_apply, br, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype ι] in
theorem low_ket_scale (x : ι → ℂ) (a : ℂ) : ket (a • x) = (a * star a) • ket x := by
  ext i j
  simp [ket, Matrix.vecMulVec]
  ring

theorem low_ket_tr (x : ι → ℂ) : (ket x).trace = br x x := by
  rw [ket, Matrix.trace_vecMulVec, dotProduct_comm]
  rfl

theorem low_disc {x y : ι → ℂ} (hm : br y y = br x x) (ne : ket x ≠ ket y) :
    disc x y ≠ 0 := by
  intro h
  have hx : x ≠ 0 := by
    rintro rfl
    have hy : y = 0 := br_zero (hm.trans (by simp [br]))
    exact ne (by rw [hy])
  have he : br x x • y = br x y • x := by
    apply sub_eq_zero.mp
    apply br_zero
    simp only [br_lsub, br_ac, br_s, br_c, br_star, hm]
    unfold disc at h
    linear_combination br x x * h
  have hk := congrArg ket he
  rw [low_ket_scale, low_ket_scale, br_star, br_star, ← sub_eq_zero.mp h] at hk
  have hu := mul_ne_zero (br_nz hx) (br_nz hx)
  have e := congrArg (fun z : Sq ι => (br x x * br x x)⁻¹ • z) hk
  simp only [smul_smul, inv_mul_cancel₀ hu, one_smul] at e
  exact ne e.symm

end Zeta2

#print axioms Zeta2.br_star
#print axioms Zeta2.br_zero
#print axioms Zeta2.br_nz
#print axioms Zeta2.br_a
#print axioms Zeta2.br_s
#print axioms Zeta2.br_c
#print axioms Zeta2.br_ac
#print axioms Zeta2.br_lsub
#print axioms Zeta2.br_move
#print axioms Zeta2.br_back
#print axioms Zeta2.low_ket_mv
#print axioms Zeta2.low_ket_scale
#print axioms Zeta2.low_ket_tr
#print axioms Zeta2.low_disc


/- Module LowEigen -/



/-! Existence of one common eigenvector of a complex normal matrix
and its adjoint, including multiple eigenvalues. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem low_eigen [Nonempty ι] (A : Sq ι) :
    ∃ (z : ℂ) (v : ι → ℂ), v ≠ 0 ∧ A *ᵥ v = z • v := by
  have hd : 0 < A.charpoly.degree := by
    apply Polynomial.natDegree_pos_iff_degree_pos.mp
    rw [Matrix.charpoly_natDegree_eq_dim]
    exact Fintype.card_pos
  obtain ⟨z, hz⟩ := Complex.exists_root hd
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hz
  have e : Matrix.scalar ι z = z • (1 : Sq ι) := by
    change Matrix.diagonal (fun _ : ι => z) = _
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [e] at hz
  let D := z • (1 : Sq ι) - A
  have hn : ¬ Function.Injective D.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact not_not.mpr hz
  by_contra h
  apply hn
  intro v w eq
  by_contra he
  apply h
  refine ⟨z, v - w, sub_ne_zero.mpr he, ?_⟩
  have hs : D *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, eq, sub_self]
  unfold D at hs
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hs
  exact hs.symm

theorem low_normal_eigen [Nonempty ι] {A : Sq ι} (h : A * Aᴴ = Aᴴ * A) :
    ∃ (z : ℂ) (v : ι → ℂ), v ≠ 0 ∧ A *ᵥ v = z • v ∧ Aᴴ *ᵥ v = star z • v := by
  obtain ⟨z,v,hn,hv⟩ := low_eigen A
  refine ⟨z,v,hn,hv,?_⟩
  let D := A - z • (1 : Sq ι)
  have hd : D * Dᴴ = Dᴴ * D := by
    unfold D
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, h,
      mul_one, one_mul, smul_sub, smul_smul, mul_comm z (star z)]
    abel
  have he : D *ᵥ v = 0 := by
    unfold D
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_self]
  have e : Dᴴ *ᵥ v = 0 := by
    apply br_zero
    rw [br_back, Matrix.mulVec_mulVec, hd, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_zero]
    simp [br]
  unfold D at e
  rwa [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at e

end Zeta2

#print axioms Zeta2.low_eigen
#print axioms Zeta2.low_normal_eigen


/- Module LowCubic -/



/-! The only genuinely three-dimensional step. Compress the
Cayley-Hamilton identity between a vector in the null space of the
self-commutator and its adjoint. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

variable {ι : Type} [Fintype ι]

noncomputable def commForm (B : Sq ι) (v : ι → ℂ) : Sq ι →ₗ[ℂ] ℂ where
  toFun A := br v ((A * Bᴴ - Bᴴ * A) *ᵥ v)
  map_add' := by
    intro A C
    rw [Matrix.add_mul, Matrix.mul_add, add_sub_add_comm,
      Matrix.add_mulVec, br_a]
  map_smul' := by
    intro c A
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.smul_mulVec, br_c]
    rfl

theorem low_cubic [DecidableEq ι] (hd : Fintype.card ι = 3) (B : Sq ι)
    (f : Sq ι →ₗ[ℂ] ℂ) (h₀ : f 1 = 0) (h₁ : f B = 0) (h₂ : f (B ^ 2) = 0) :
    f (B ^ 3) = 0 := by
  have e : B.charpoly.natDegree = 3 := (Matrix.charpoly_natDegree_eq_dim B).trans hd
  have mon : B.charpoly.coeff 3 = 1 := by
    rw [← e, Polynomial.coeff_natDegree]
    exact Matrix.charpoly_monic B
  have p := Matrix.aeval_self_charpoly B
  rw [Polynomial.aeval_eq_sum_range' (n := 4) (by omega)] at p
  have h := congrArg f p
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mon,
    map_add, map_zero, map_smul, pow_zero, pow_one, h₀, h₁, h₂, smul_zero,
    one_smul] using h

theorem low_compressed [DecidableEq ι] {B D : Sq ι} (hd : Fintype.card ι = 3)
    (he : B * Bᴴ - Bᴴ * B = D) (hh : D.IsHermitian) {v : ι → ℂ} (h : D *ᵥ v = 0) :
    br (Bᴴ *ᵥ v) (D *ᵥ (B *ᵥ v)) = 0 := by
  let f := commForm B v
  have zl (T : Sq ι) : br v ((D * T) *ᵥ v) = 0 := by
    rw [← Matrix.mulVec_mulVec, ← br_back D, hh.eq, h]
    simp [br]
  have zr (T : Sq ι) : br v ((T * D) *ᵥ v) = 0 := by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
    simp [br]
  have z₀ : f 1 = 0 := by
    change br v (((1 : Sq ι) * Bᴴ - Bᴴ * 1) *ᵥ v) = 0
    simp [br]
  have z₁ : f B = 0 := by
    change br v ((B * Bᴴ - Bᴴ * B) *ᵥ v) = 0
    rw [he, h]
    simp [br]
  have z₂ : f (B ^ 2) = 0 := by
    change br v ((B ^ 2 * Bᴴ - Bᴴ * B ^ 2) *ᵥ v) = 0
    have e : B ^ 2 * Bᴴ - Bᴴ * B ^ 2 = B * D + D * B := by rw [← he]; noncomm_ring
    rw [e, Matrix.add_mulVec, br_a, zr, zl, add_zero]
  have z₃ := low_cubic hd B f z₀ z₁ z₂
  change br v ((B ^ 3 * Bᴴ - Bᴴ * B ^ 3) *ᵥ v) = 0 at z₃
  have e : B ^ 3 * Bᴴ - Bᴴ * B ^ 3 = B ^ 2 * D + D * B ^ 2 + B * (D * B) := by
    rw [← he]
    noncomm_ring
  rw [e, Matrix.add_mulVec, Matrix.add_mulVec, br_a, br_a, zr, zl, add_zero, zero_add] at z₃
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at z₃
  rw [br_back]
  exact z₃

theorem low_cross [DecidableEq ι] {B : Sq ι} {x y v : ι → ℂ}
    (hd : Fintype.card ι = 3) (he : B * Bᴴ - Bᴴ * B = ket y - ket x)
    (hx : br v x = 0) (hy : br v y = 0) :
    let p := Bᴴ *ᵥ v
    let q := B *ᵥ v
    br p p = br q q ∧ br p x * br x q = br p y * br y q := by
  have hv : (ket y - ket x) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, low_ket_mv, low_ket_mv, ← br_star v x, ← br_star v y,
      hx, hy, star_zero, zero_smul, zero_smul, sub_zero]
  dsimp only
  constructor
  · rw [br_back, br_move B, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    apply sub_eq_zero.mp
    rw [← br_s, ← Matrix.sub_mulVec, he, hv]
    simp [br]
  · have h := low_compressed hd he ((ket_pos y).isHermitian.sub (ket_pos x).isHermitian) hv
    rw [Matrix.sub_mulVec, low_ket_mv, low_ket_mv, br_s, br_c, br_c] at h
    linear_combination -h

end Zeta2

#print axioms Zeta2.low_cubic
#print axioms Zeta2.low_compressed
#print axioms Zeta2.low_cross


/- Module LowPlane -/


/-! Two independent defect columns and their one-dimensional orthogonal
complement in a three-dimensional complex space. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

variable {ι : Type} [Fintype ι]

theorem low_axis (hd : Fintype.card ι = 3) (x y : ι → ℂ) :
    ∃ v : ι → ℂ, br v v = 1 ∧ br v x = 0 ∧ br v y = 0 := by
  let f : (ι → ℂ) →ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun z => (br x z, br y z)
      map_add' := by intros; simp only [br_a]; rfl
      map_smul' := by intros; simp only [br_c]; rfl }
  have dim : Module.finrank ℂ (ℂ × ℂ) < Module.finrank ℂ (ι → ℂ) := by
    simp [Module.finrank_prod, hd]
  obtain ⟨z,h,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) dim)
  rw [LinearMap.mem_ker] at h
  change (br x z, br y z) = (0,0) at h
  obtain ⟨hx,hy⟩ := Prod.mk.inj h
  have hp : 0 < mass z := lt_of_le_of_ne (mass_nonneg z) (fun e => hz (mass_zero e.symm))
  obtain ⟨hu,_⟩ := unit_normalize hp (dot_mass z)
  refine ⟨_, hu, ?_, ?_⟩
  · rw [← br_star, br, dotProduct_smul, show star x ⬝ᵥ z = 0 from hx, smul_zero, star_zero]
  · rw [← br_star, br, dotProduct_smul, show star y ⬝ᵥ z = 0 from hy, smul_zero, star_zero]

theorem low_plane {x y v : ι → ℂ} (hd : Fintype.card ι = 3) (hm : br y y = br x x)
    (hne : disc x y ≠ 0) (hv : br v v = 1) (hx : br v x = 0) (hy : br v y = 0)
    {z : ι → ℂ} (hz : br v z = 0) :
    disc x y • z = (br x x * br x z - br x y * br y z) • x +
      (br x x * br y z - br y x * br x z) • y := by
  have hx' : br x v = 0 := by rw [← br_star, hx, star_zero]
  have hy' : br y v = 0 := by rw [← br_star, hy, star_zero]
  let f : (ι → ℂ) →ₗ[ℂ] ℂ × ℂ × ℂ :=
    { toFun := fun w => (br x w, br y w, br v w)
      map_add' := by intros; simp only [br_a]; rfl
      map_smul' := by intros; simp only [br_c]; rfl }
  have dim : Module.finrank ℂ (ι → ℂ) = Module.finrank ℂ (ℂ × ℂ × ℂ) := by
    simp [Module.finrank_prod, hd]
  have surj : Function.Surjective f := by
    rintro ⟨a,b,c⟩
    refine ⟨((br x x * a - br x y * b) / disc x y) • x +
      ((br x x * b - br y x * a) / disc x y) • y + c • v, ?_⟩
    apply Prod.ext
    · change br x _ = a
      rw [br_a, br_a, br_c, br_c, br_c, hx']
      field_simp
      unfold disc
      ring
    apply Prod.ext
    · change br y _ = b
      rw [br_a, br_a, br_c, br_c, br_c, hy', hm]
      field_simp
      unfold disc
      ring
    · change br v _ = c
      rw [br_a, br_a, br_c, br_c, br_c, hx, hy, hv]
      ring
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) dim).mpr surj
  apply Prod.ext
  · change br x _ = br x _
    simp only [br_a, br_c, disc]
    ring
  apply Prod.ext
  · change br y _ = br y _
    simp only [br_a, br_c, hm, disc]
    ring
  · change br v _ = br v _
    simp only [br_a, br_c, hz, hx, hy, mul_zero, add_zero]

end Zeta2

#print axioms Zeta2.low_axis
#print axioms Zeta2.low_plane


/- Module LowBalance -/



/-! The compressed cubic identity balances the two transverse components.
No division is used when both transverse test columns vanish. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

noncomputable def dualQuad (n c a b : ℂ) : ℂ :=
  n * (star a * a + star b * b) - c * star a * b - star c * star b * a

theorem low_dual_balance {n c a b e f : ℂ} (h : star e * a = star f * b) :
    dualQuad n c e f * (star a * a) = dualQuad n c a b * (star f * f) := by
  have g := congrArg star h
  rw [star_mul, star_star, star_mul, star_star] at g
  unfold dualQuad
  linear_combination (n * star a * e - c * f * star a) * h +
    (n * star f * b - star c * a * star f) * g

variable {ι : Type} [Fintype ι]

theorem low_dual_quad {x y v : ι → ℂ} (hd : Fintype.card ι = 3)
    (hm : br y y = br x x) (hne : disc x y ≠ 0)
    (hv : br v v = 1) (hx : br v x = 0) (hy : br v y = 0)
    {z : ι → ℂ} (hz : br v z = 0) :
    dualQuad (br x x) (br x y) (br x z) (br y z) = disc x y * br z z := by
  have e := congrArg (br z) (low_plane hd hm hne hv hx hy hz)
  rw [br_c, br_a, br_c, br_c] at e
  rw [dualQuad, br_star, br_star, br_star, e]
  ring

theorem low_balance [DecidableEq ι] {B : Sq ι} {x y v : ι → ℂ}
    (hd : Fintype.card ι = 3) (he : B * Bᴴ - Bᴴ * B = ket y - ket x)
    (hm : br y y = br x x) (hne : disc x y ≠ 0)
    (hv : br v v = 1) (hx : br v x = 0) (hy : br v y = 0)
    (hz : br v (B *ᵥ v) = 0) :
    br v (B *ᵥ y) * star (br v (B *ᵥ y)) =
      br v (Bᴴ *ᵥ x) * star (br v (Bᴴ *ᵥ x)) := by
  let p := Bᴴ *ᵥ v
  let q := B *ᵥ v
  have hp : br v p = 0 := by
    change br v (Bᴴ *ᵥ v) = 0
    rw [← br_move, ← br_star, hz, star_zero]
  obtain ⟨h₁,h₂⟩ := low_cross hd he hx hy
  change br p p = br q q at h₁
  change br p x * br x q = br p y * br y q at h₂
  rw [← br_back B, ← br_move B, br_star, br_star]
  change br p y * br y p = br q x * br x q
  by_cases hq : q = 0
  · have hp' : p = 0 := br_zero (h₁.trans (by simp [hq, br]))
    simp [hq, hp', br]
  have e : star (br x p) * br x q = star (br y p) * br y q := by
    rwa [br_star, br_star]
  have g := low_dual_balance (n := br x x) (c := br x y) e
  rw [low_dual_quad hd hm hne hv hx hy hp, low_dual_quad hd hm hne hv hx hy hz, h₁,
    br_star, br_star] at g
  exact (mul_left_cancel₀ (mul_ne_zero hne (br_nz hq)) g).symm

theorem low_unshift [DecidableEq ι] {B : Sq ι} {x y v : ι → ℂ}
    (hd : Fintype.card ι = 3) (he : B * Bᴴ - Bᴴ * B = ket y - ket x)
    (hm : br y y = br x x) (hne : disc x y ≠ 0)
    (hv : br v v = 1) (hx : br v x = 0) (hy : br v y = 0) :
    br v (B *ᵥ y) * star (br v (B *ᵥ y)) =
      br v (Bᴴ *ᵥ x) * star (br v (Bᴴ *ᵥ x)) := by
  let c := br v (B *ᵥ v)
  let A : Sq ι := B - c • (1 : Sq ι)
  have ha : A * Aᴴ - Aᴴ * A = ket y - ket x := by
    unfold A
    rw [← he, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      mul_one, one_mul, smul_sub, smul_smul, mul_comm c (star c)]
    abel
  have hz : br v (A *ᵥ v) = 0 := by
    rw [show A = B - c • 1 by rfl, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      br_s, br_c, hv, mul_one, sub_eq_zero]
  have e := low_balance hd ha hm hne hv hx hy hz
  simpa only [A, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, br_s, br_c, hx, hy,
    mul_zero, sub_zero] using e

end Zeta2

#print axioms Zeta2.low_dual_balance
#print axioms Zeta2.low_dual_quad
#print axioms Zeta2.low_balance
#print axioms Zeta2.low_unshift


/- Module LowPhase -/


/-! Choose the phase of one defect column. Its outer product is
unchanged. The remaining equation has one complex scalar unknown. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

theorem low_phase {a b : ℂ} (h : b * star b = a * star a) :
    ∃ c : ℂ, c * star c = 1 ∧ b = c * a := by
  by_cases ha : a = 0
  · have hb : b = 0 := by
      by_contra hn
      exact mul_ne_zero hn (star_ne_zero.mpr hn) (h.trans (by rw [ha, zero_mul]))
    exact ⟨1, by simp, by rw [ha, hb, mul_zero]⟩
  let c := b / a
  have e : b = c * a := (div_mul_cancel₀ b ha).symm
  refine ⟨c, ?_, e⟩
  apply mul_right_cancel₀ (mul_ne_zero ha (star_ne_zero.mpr ha))
  rw [one_mul]
  calc
    _ = b * star b := by rw [e, star_mul]; ring
    _ = _ := h

variable {ι : Type} [Fintype ι]

theorem low_b_trace (B : Sq ι) (x : ι → ℂ) :
    (B * ket x).trace = br x (B *ᵥ x) := by
  rw [ket, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rfl

theorem low_trace_relation {B : Sq ι} {x y : ι → ℂ}
    (he : B * Bᴴ - Bᴴ * B = ket y - ket x) : br y (B *ᵥ y) = br x (B *ᵥ x) := by
  rw [← low_b_trace, ← low_b_trace, ← sub_eq_zero, ← Matrix.trace_sub, ← Matrix.mul_sub,
    ← he, Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc B Bᴴ B,
    Matrix.trace_mul_comm B (B * Bᴴ), sub_self]

theorem low_last_entry {x y v F : ι → ℂ} (hd : Fintype.card ι = 3)
    (hm : br y y = br x x) (hne : disc x y ≠ 0)
    (hv : br v v = 1) (hx : br v x = 0) (hy : br v y = 0)
    (hf : br v F = 0) (hr : br y F + star (br x F) = 0) :
    ∃ z : ℂ, F = z • y - star z • x := by
  let z := (br x x * br y F - br y x * br x F) / disc x y
  have hz : z * disc x y = br x x * br y F - br y x * br x F := div_mul_cancel₀ _ hne
  have ds : star (disc x y) = disc x y := by
    rw [disc, star_sub, star_mul, star_mul, br_star, br_star, br_star]
  have hz' : star z * disc x y = -(br x x * br x F - br x y * br y F) := by
    have g := congrArg star hz
    rw [star_mul, ds, star_sub, star_mul, star_mul, br_star x x, br_star y x] at g
    have s := congrArg star hr
    rw [star_add, star_star, star_zero] at s
    linear_combination g - br x y * hr + br x x * s
  have e := low_plane hd hm hne hv hx hy hf
  refine ⟨z, ?_⟩
  have hh : disc x y • F = disc x y • (z • y - star z • x) := by
    rw [e, smul_sub, smul_smul, smul_smul, mul_comm _ z, mul_comm _ (star z), hz, hz',
      neg_smul, sub_neg_eq_add, add_comm]
  have g := congrArg (fun a : ι → ℂ => (disc x y)⁻¹ • a) hh
  simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using g

theorem low_lift_data [DecidableEq ι] {B : Sq ι} {x y : ι → ℂ}
    (hd : Fintype.card ι = 3) (he : B * Bᴴ - Bᴴ * B = ket y - ket x)
    (hm : br y y = br x x) (ne : ket x ≠ ket y) :
    ∃ (w : ι → ℂ) (z : ℂ), ket w = ket x ∧ br y y = br w w ∧
      B *ᵥ y - Bᴴ *ᵥ w = z • y - star z • w := by
  obtain ⟨v,hv,hx,hy⟩ := low_axis hd x y
  obtain ⟨c,hc,heq⟩ := low_phase (low_unshift hd he hm (low_disc hm ne) hv hx hy)
  let w := c • x
  have hw : ket w = ket x := by rw [show w = c • x by rfl, low_ket_scale, hc, one_smul]
  have hw' : br v w = 0 := by rw [show w = c • x by rfl, br_c, hx, mul_zero]
  have hm' : br y y = br w w := by rw [hm, ← low_ket_tr, ← low_ket_tr, hw]
  have hne : ket w ≠ ket y := by rwa [hw]
  have f : br v (B *ᵥ y - Bᴴ *ᵥ w) = 0 := by
    rw [show w = c • x by rfl, br_s, Matrix.mulVec_smul, br_c, heq, sub_self]
  have h : br y (B *ᵥ y - Bᴴ *ᵥ w) + star (br w (B *ᵥ y - Bᴴ *ᵥ w)) = 0 := by
    have rel := low_trace_relation (x := w) (y := y) (B := B) (by rwa [hw])
    rw [br_s, br_s, star_sub, br_star, br_star, br_move B, br_back B, rel]
    abel
  obtain ⟨z,hz⟩ := low_last_entry hd hm' (low_disc hm' hne) hv hw' hy f h
  exact ⟨w,z,hw,hm',hz⟩

end Zeta2

#print axioms Zeta2.low_phase
#print axioms Zeta2.low_b_trace
#print axioms Zeta2.low_trace_relation
#print axioms Zeta2.low_last_entry
#print axioms Zeta2.low_lift_data


/- Module LowBorder -/



/-! One extra coordinate completes a normal matrix. Its eigenvector
has a nonzero projection to the original three coordinates. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

variable {ι : Type}

noncomputable def border (B : Sq ι) (x y : ι → ℂ) (z : ℂ) : Sq (ι ⊕ Unit) :=
  Matrix.of fun i j => Sum.elim
    (fun a => Sum.elim (fun b => B a b) (fun _ => x a) j)
    (fun _ => Sum.elim (fun b => star (y b)) (fun _ => z) j) i

theorem border_star (B : Sq ι) (x y : ι → ℂ) (z : ℂ) :
    (border B x y z)ᴴ = border Bᴴ y x (star z) := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [border]

variable [Fintype ι]

theorem border_near (B : Sq ι) (x y : ι → ℂ) (z : ℂ) (a b : ι) :
    (border B x y z * (border B x y z)ᴴ) (.inl a) (.inl b) =
      (B * Bᴴ + ket x) a b := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, border, ket, Matrix.vecMulVec]

theorem border_far (B : Sq ι) (x y : ι → ℂ) (z : ℂ) (a : ι) :
    (border B x y z * (border B x y z)ᴴ) (.inl a) (.inr ()) =
      (B *ᵥ y + star z • x) a := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, border, Matrix.mulVec, dotProduct, mul_comm]

theorem border_end (B : Sq ι) (x y : ι → ℂ) (z : ℂ) :
    (border B x y z * (border B x y z)ᴴ) (.inr ()) (.inr ()) =
      br y y + z * star z := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, border, br, dotProduct]

theorem border_normal {B : Sq ι} {x y : ι → ℂ} {z : ℂ}
    (he : B * Bᴴ - Bᴴ * B = ket y - ket x) (hm : br y y = br x x)
    (hz : B *ᵥ y - Bᴴ *ᵥ x = z • y - star z • x) :
    border B x y z * (border B x y z)ᴴ = (border B x y z)ᴴ * border B x y z := by
  let N := border B x y z
  have h : Nᴴ * N = border Bᴴ y x (star z) * (border Bᴴ y x (star z))ᴴ := by
    rw [← border_star, Matrix.conjTranspose_conjTranspose]
  have hn : B * Bᴴ + ket x = Bᴴ * B + ket y := by
    calc
      _ = B * Bᴴ - Bᴴ * B + ket x + Bᴴ * B := by abel
      _ = _ := by rw [he]; abel
  have hf : B *ᵥ y + star z • x = Bᴴ *ᵥ x + z • y := by
    calc
      _ = B *ᵥ y - Bᴴ *ᵥ x + star z • x + Bᴴ *ᵥ x := by abel
      _ = _ := by rw [hz]; abel
  have e (a : ι) : (N * Nᴴ) (.inl a) (.inr ()) = (Nᴴ * N) (.inl a) (.inr ()) := by
    rw [h]
    unfold N
    rw [border_far, border_far, star_star, hf]
  change N * Nᴴ = Nᴴ * N
  apply Matrix.ext
  rintro (a | ⟨⟩) (b | ⟨⟩)
  · rw [h]
    unfold N
    rw [border_near, border_near, Matrix.conjTranspose_conjTranspose, hn]
  · exact e a
  · calc
      _ = (N * Nᴴ)ᴴ (.inr ()) (.inl b) := by
        rw [(Matrix.posSemidef_self_mul_conjTranspose N).isHermitian.eq]
      _ = (Nᴴ * N)ᴴ (.inr ()) (.inl b) := congrArg star (e b)
      _ = _ := by rw [(Matrix.posSemidef_conjTranspose_mul_self N).isHermitian.eq]
  · rw [h]
    unfold N
    rw [border_end, border_end, star_star, hm, mul_comm z]

theorem border_mv (B : Sq ι) (x y : ι → ℂ) (z : ℂ) (w : ι ⊕ Unit → ℂ) :
    (fun i => (border B x y z *ᵥ w) (.inl i)) =
      B *ᵥ (fun i => w (.inl i)) + w (.inr ()) • x := by
  funext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, border, mul_comm]

theorem border_pair {B : Sq ι} {x y : ι → ℂ} {z : ℂ}
    (he : B * Bᴴ - Bᴴ * B = ket y - ket x) (hm : br y y = br x x)
    (hz : B *ᵥ y - Bᴴ *ᵥ x = z • y - star z • x) (hx : x ≠ 0) :
    ∃ (a t : ℂ) (u : ι → ℂ), u ≠ 0 ∧
      B *ᵥ u + t • x = a • u ∧ Bᴴ *ᵥ u + t • y = star a • u := by
  classical
  obtain ⟨a,w,hw,h,h'⟩ := low_normal_eigen (border_normal he hm hz)
  let t := w (.inr ())
  let u := fun i => w (.inl i)
  have e : B *ᵥ u + t • x = a • u := by
    rw [← border_mv B x y z w, h]
    rfl
  have e' : Bᴴ *ᵥ u + t • y = star a • u := by
    rw [border_star] at h'
    rw [← border_mv Bᴴ y x (star z) w, h']
    rfl
  refine ⟨a,t,u,?_,e,e'⟩
  intro hu
  rw [hu, Matrix.mulVec_zero, zero_add, smul_zero] at e
  have ht : t = 0 := (smul_eq_zero.mp e).resolve_right hx
  apply hw
  funext i
  rcases i with i | ⟨⟩
  · exact congrFun hu i
  · exact ht

end Zeta2

#print axioms Zeta2.border_star
#print axioms Zeta2.border_near
#print axioms Zeta2.border_far
#print axioms Zeta2.border_end
#print axioms Zeta2.border_normal
#print axioms Zeta2.border_mv
#print axioms Zeta2.border_pair


/- Module LowRange -/


/-! A matched pair of product vectors in the two ranges. Its two
rank-one forms give either a split or a separable multiple. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

variable {ι κ : Type}

theorem low_push_ket [Fintype κ] (W : Matrix ι κ ℂ) (x : κ → ℂ) :
    pushM W (ket x) = ket (W *ᵥ x) := by
  have h : W * ket x = Matrix.vecMulVec (W *ᵥ x) (star x) := Matrix.mul_vecMulVec _ _ _
  have e := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, (ket_pos x).isHermitian.eq,
    Matrix.conjTranspose_vecMulVec, star_star] at e
  rw [pushM, Matrix.mul_assoc, e, Matrix.mul_vecMulVec]
  rfl

theorem low_sep_product [Finite ι] (a : Fin 2 → ℂ) (u : ι → ℂ) :
    Sep (ket (tensorCol a u)) := by
  have e : ket (tensorCol a u) = ket a ⊗ₖ ket u := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [ket, tensorCol, Matrix.vecMulVec]
    ring
  rw [e]
  exact Sep.product (ket_pos a) (ket_pos u)

theorem low_center [Fintype κ] [DecidableEq κ] (W : Matrix ι κ ℂ)
    (x : κ → ℂ) (a b : ℝ) :
    pushM W (a • ket x - b • (1 : Sq κ)) = a • ket (W *ᵥ x) - b • (W * Wᴴ) := by
  rw [← low_push_ket, pushM, pushM, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

theorem low_center_herm [Fintype κ] [DecidableEq κ] (x : κ → ℂ) (a b : ℝ) :
    (a • ket x - b • (1 : Sq κ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial, star_trivial,
    (ket_pos x).isHermitian.eq]

variable [Fintype ι] [DecidableEq ι]

theorem low_range {M : Sq (Two ι)} (h : PPT M) (ih : LowIH M)
    {a : Fin 2 → ℂ} {u : ι → ℂ} (hn : tensorCol a u ≠ 0)
    (hp : ∃ w, M *ᵥ w = tensorCol a u)
    (hq : ∃ w, rowPT M *ᵥ w = tensorCol (star a) u) : Sep M := by
  obtain ⟨p, ep⟩ := hp
  obtain ⟨q, eq⟩ := hq
  have hm : M ≠ 0 := by
    intro e
    apply hn
    rw [← ep, e, Matrix.zero_mulVec]
  let : Nonempty (Fin M.rank) := Fin.pos_iff_nonempty.mp (low_trace_rank h.1 hm)
  let : Nonempty (Fin (rowPT M).rank) :=
    Fin.pos_iff_nonempty.mp (low_trace_rank h.2 (low_pt_nonzero hm))
  obtain ⟨W, _, hw, _⟩ := low_factor h.1
  obtain ⟨V, _, hv, _⟩ := low_factor h.2
  let x := Wᴴ *ᵥ p
  let y := Vᴴ *ᵥ q
  have ex : W *ᵥ x = tensorCol a u := by
    rw [show x = Wᴴ *ᵥ p by rfl, Matrix.mulVec_mulVec, hw, ep]
  have ey : V *ᵥ y = tensorCol (star a) u := by
    rw [show y = Vᴴ *ᵥ q by rfl, Matrix.mulVec_mulVec, hv, eq]
  let r : ℝ := M.rank
  let b := mass x
  have hb : 0 < b := by
    apply lt_of_le_of_ne (mass_nonneg x)
    intro e
    apply hn
    rw [← ex, mass_zero e.symm, Matrix.mulVec_zero]
  let X := r • ket x - b • (1 : Sq (Fin M.rank))
  let Y := r • ket y - b • (1 : Sq (Fin (rowPT M).rank))
  have et : X.trace = 0 := by
    unfold X
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      ket, Matrix.trace_vecMulVec, dotProduct_comm, dot_mass, Matrix.trace_one,
      Fintype.card_fin, Complex.real_smul, Complex.real_smul]
    dsimp [r, b]
    ring
  have ew : pushM W X = r • ket (tensorCol a u) - b • M := by
    unfold X
    rw [low_center, ex, hw]
  have ev : pushM V Y = r • ket (tensorCol (star a) u) - b • rowPT M := by
    unfold Y
    rw [low_center, ey, hv]
  by_cases hz : X = 0
  · have e : r • ket (tensorCol a u) = b • M := by
      apply sub_eq_zero.mp
      rw [← ew, hz]
      simp [pushM]
    have hr : 0 ≤ r := by unfold r; positivity
    have s := Sep.scale hr (low_sep_product a u)
    rw [e] at s
    have t := Sep.scale (inv_pos.mpr hb).le s
    rwa [smul_smul, inv_mul_cancel₀ hb.ne', one_smul] at t
  refine low_split ih hw hv (Fintype.card_fin _) (Fintype.card_fin _)
    (low_center_herm x r b) (low_center_herm y r b) et hz ?_
  rw [ew, ev]
  change r • rowPT (ket (tensorCol a u)) - b • rowPT M = _
  rw [tensor_ket_pt]

end Zeta2

#print axioms Zeta2.low_push_ket
#print axioms Zeta2.low_sep_product
#print axioms Zeta2.low_center
#print axioms Zeta2.low_center_herm
#print axioms Zeta2.low_range


/- Module LowPairs -/


/-! Two row coordinates and the singular corner case. PPT forces the
off-diagonal blocks to annihilate every null vector of the top corner. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

variable {ι : Type}

def lowPair (u v : ι → ℂ) : Two ι → ℂ := fun p => if p.1 = 0 then u p.2 else v p.2

theorem low_pair_zero (u v : ι → ℂ) (h : lowPair u v = 0) : u = 0 ∧ v = 0 := by
  exact ⟨funext (fun i => congrFun h (0,i)), funext (fun i => congrFun h (1,i))⟩

theorem low_pt_sect (A : Sq (Two ι)) (i j : Fin 2) :
    sect (rowPT A) i j = sect A j i := rfl

theorem low_sect_adj {A : Sq (Two ι)} (h : A.IsHermitian) (i j : Fin 2) :
    (sect A i j)ᴴ = sect A j i := by
  apply Matrix.ext
  intro a b
  exact congrFun (congrFun h.eq (j,a)) (i,b)

theorem low_sect_pos {A : Sq (Two ι)} (h : A.PosSemidef) (i : Fin 2) :
    (sect A i i).PosSemidef :=
  h.submatrix (fun a => (i,a))

variable [Fintype ι]

theorem low_pair_mul (M : Sq (Two ι)) (u v : ι → ℂ) :
    M *ᵥ lowPair u v = lowPair (sect M 0 0 *ᵥ u + sect M 0 1 *ᵥ v)
      (sect M 1 0 *ᵥ u + sect M 1 1 *ᵥ v) := by
  funext ⟨i,a⟩
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_two, lowPair, sect]

theorem low_pair_dot (u v x y : ι → ℂ) : star (lowPair u v) ⬝ᵥ lowPair x y =
    star u ⬝ᵥ x + star v ⬝ᵥ y := by
  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, lowPair]

theorem low_kern {M : Sq (Two ι)} (h : M.PosSemidef)
    {w : ι → ℂ} (ha : sect M 0 0 *ᵥ w = 0) : sect M 1 0 *ᵥ w = 0 := by
  have e : M *ᵥ lowPair w 0 = 0 := by
    apply (h.dotProduct_mulVec_zero_iff _).mp
    rw [low_pair_mul, low_pair_dot]
    simp [ha]
  rw [low_pair_mul, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, add_zero] at e
  exact (low_pair_zero _ _ e).2

theorem low_common {M : Sq (Two ι)} (h : PPT M)
    {w : ι → ℂ} (ha : sect M 0 0 *ᵥ w = 0) :
    M *ᵥ lowPair 0 w = lowPair 0 (sect M 1 1 *ᵥ w) ∧
      rowPT M *ᵥ lowPair 0 w = lowPair 0 (sect M 1 1 *ᵥ w) := by
  have h₁ := low_kern h.1 ha
  have h₂ := low_kern h.2 (w := w) ha
  rw [low_pt_sect] at h₂
  constructor <;> simp only [low_pair_mul, low_pt_sect, Matrix.mulVec_zero, zero_add, h₁, h₂]

theorem low_all_blocks [DecidableEq ι] {M : Sq (Two ι)}
    (h : PPT M) (ih : LowIH M) (ns : ¬Sep M) {w : ι → ℂ}
    (ha : sect M 0 0 *ᵥ w = 0) (i j : Fin 2) : sect M i j *ᵥ w = 0 := by
  have h₁ := low_kern h.1 ha
  have h₂ := low_kern h.2 (w := w) ha
  rw [low_pt_sect] at h₂
  fin_cases i <;> fin_cases j
  · exact ha
  · exact h₂
  · exact h₁
  by_contra hn
  let a : Fin 2 → ℂ := ![0,1]
  let u := sect M 1 1 *ᵥ w
  have e : tensorCol a u = lowPair 0 u := by
    funext ⟨i,b⟩
    fin_cases i <;> simp [tensorCol, a, lowPair]
  have es : star a = a := by funext i; fin_cases i <;> simp [a]
  obtain ⟨hp, hq⟩ := low_common h ha
  apply ns
  apply low_range h ih (a := a) (u := u)
  · rw [e]
    exact fun hz => hn (low_pair_zero _ _ hz).2
  · exact ⟨lowPair 0 w, hp.trans e.symm⟩
  · rw [es]
    exact ⟨lowPair 0 w, hq.trans e.symm⟩

end Zeta2

#print axioms Zeta2.low_pair_zero
#print axioms Zeta2.low_pt_sect
#print axioms Zeta2.low_sect_adj
#print axioms Zeta2.low_sect_pos
#print axioms Zeta2.low_pair_mul
#print axioms Zeta2.low_pair_dot
#print axioms Zeta2.low_kern
#print axioms Zeta2.low_common
#print axioms Zeta2.low_all_blocks


/- Module LowMap -/


/-! A possibly rectangular map on the second tensor factor. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

variable {ι κ ν : Type} [Fintype ι]

noncomputable def secMap (L : Matrix κ ι ℂ) (M : Sq (Two ι)) : Sq (Two κ) :=
  pushM ((1 : Sq (Fin 2)) ⊗ₖ L) M

theorem low_sec_block (L : Matrix κ ι ℂ) (M : Sq (Two ι)) (i j : Fin 2) :
    sect (secMap L M) i j = pushM L (sect M i j) := by
  apply Matrix.ext
  intro a b
  rw [secMap, pushM, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, pushM]
  change (((1 : Sq (Fin 2)) ⊗ₖ L) * M * ((1 : Sq (Fin 2)) ⊗ₖ Lᴴ)) (i,a) (j,b) = _
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, sect]

theorem low_sec_pt (L : Matrix κ ι ℂ) (M : Sq (Two ι)) :
    rowPT (secMap L M) = secMap L (rowPT M) := by
  apply sect_ext
  intro i j
  rw [low_pt_sect, low_sec_block, low_sec_block, low_pt_sect]

theorem low_sec_comp [Fintype κ] (L : Matrix ν κ ℂ) (R : Matrix κ ι ℂ) (M : Sq (Two ι)) :
    secMap L (secMap R M) = secMap (L * R) M := by
  rw [secMap, secMap, secMap, push_comp, ← Matrix.mul_kronecker_mul, one_mul]

theorem low_sec_sep [Finite κ] (L : Matrix κ ι ℂ) {M : Sq (Two ι)} (h : Sep M) :
    Sep (secMap L M) := by
  induction h with
  | product ha hb =>
    rw [secMap, pushM, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
    exact Sep.product ha (hb.mul_mul_conjTranspose_same L)
  | add _ _ ha hb =>
    simp only [secMap, pushM, Matrix.mul_add, Matrix.add_mul]
    exact Sep.add ha hb
  | scale hr _ ha =>
    simp only [secMap, pushM, Matrix.mul_smul, Matrix.smul_mul]
    exact Sep.scale hr ha

theorem low_sec_ppt [Finite κ] (L : Matrix κ ι ℂ) {M : Sq (Two ι)} (h : PPT M) :
    PPT (secMap L M) := by
  constructor
  · exact h.1.mul_mul_conjTranspose_same _
  rw [low_sec_pt]
  exact h.2.mul_mul_conjTranspose_same _

theorem low_sec_rank [Fintype κ] (L : Matrix κ ι ℂ) (M : Sq (Two ι)) :
    (secMap L M).rank + (rowPT (secMap L M)).rank ≤ M.rank + (rowPT M).rank := by
  rw [low_sec_pt]
  exact Nat.add_le_add (push_rank _ _) (push_rank _ _)

theorem low_retain [DecidableEq ι] {A C P : Sq ι} (ha : A * Pᴴ = A)
    (hc : ∀ w, A *ᵥ w = 0 → C *ᵥ w = 0) : C * Pᴴ = C := by
  have e : A * (Pᴴ - 1) = 0 := by rw [mul_sub, ha, mul_one, sub_self]
  have f : C * (Pᴴ - 1) = 0 := by
    apply Matrix.ext
    intro i j
    have v : A *ᵥ (fun k => (Pᴴ - 1) k j) = 0 :=
      funext fun k => congrFun (congrFun e k) j
    exact congrFun (hc _ v) i
  rwa [mul_sub, mul_one, sub_eq_zero] at f

theorem low_recover [DecidableEq ι] {M : Sq (Two ι)}
    (h : PPT M) (ih : LowIH M) (ns : ¬Sep M)
    {P : Sq ι} (hp : P * sect M 0 0 = sect M 0 0) : secMap P M = M := by
  have e := congrArg Matrix.conjTranspose hp
  rw [Matrix.conjTranspose_mul, low_sect_adj h.1.isHermitian] at e
  have f (i j : Fin 2) : sect M i j * Pᴴ = sect M i j :=
    low_retain e (fun _ hw => low_all_blocks h ih ns hw i j)
  apply sect_ext
  intro i j
  have g := congrArg Matrix.conjTranspose (f j i)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    low_sect_adj h.1.isHermitian] at g
  rw [low_sec_block, pushM, g, f]

theorem low_normalize [DecidableEq ι] {M : Sq (Two ι)}
    (h : PPT M) (ih : LowIH M) (ns : ¬Sep M) :
    ∃ k : ℕ, k ≤ Fintype.card ι ∧ ∃ N : Sq (Two (Fin k)),
      sect N 0 0 = 1 ∧ PPT N ∧ ¬ Sep N ∧
      N.rank + (rowPT N).rank ≤ M.rank + (rowPT M).rank := by
  obtain ⟨L,R,hL,hR⟩ := low_factor (low_sect_pos h.1 0)
  have he : (L * R) * sect M 0 0 = sect M 0 0 := by
    calc
      _ = (L * R) * (L * Lᴴ) := by rw [hL]
      _ = L * (R * L) * Lᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hR, Matrix.mul_one, hL]
  refine ⟨_, Matrix.rank_le_card_width (sect M 0 0), secMap R M, ?_,
    low_sec_ppt R h, ?_, low_sec_rank R M⟩
  · rw [low_sec_block, pushM]
    calc
      _ = R * (L * Lᴴ) * Rᴴ := by rw [hL]
      _ = (R * L) * (R * L)ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hR, Matrix.conjTranspose_one, mul_one]
  · intro s
    have t := low_sec_sep L s
    rw [low_sec_comp, low_recover h ih ns he] at t
    exact ns t

end Zeta2

#print axioms Zeta2.low_sec_block
#print axioms Zeta2.low_sec_pt
#print axioms Zeta2.low_sec_comp
#print axioms Zeta2.low_sec_sep
#print axioms Zeta2.low_sec_ppt
#print axioms Zeta2.low_sec_rank
#print axioms Zeta2.low_retain
#print axioms Zeta2.low_recover
#print axioms Zeta2.low_normalize


/- Module LowSchur -/


/-! A Gram factorization of the Schur complement also controls its rank. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype ι] in
theorem low_ranks_of_zero {U : Matrix ι κ ℂ} {P : Sq κ} (e : U * P = 0) :
    U.rank + P.rank ≤ Fintype.card κ := by
  have inc : LinearMap.range P.mulVecLin ≤ LinearMap.ker U.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change U *ᵥ P *ᵥ x = 0
    rw [Matrix.mulVec_mulVec, e, Matrix.zero_mulVec]
  have he := LinearMap.finrank_range_add_finrank_ker U.mulVecLin
  rw [Module.finrank_pi] at he
  exact (Nat.add_le_add (Nat.le_refl _) (Submodule.finrank_mono inc)).trans he.le

omit [Fintype ι] in
theorem low_gram_sect (W : Matrix (Two ι) κ ℂ) (i j : Fin 2) :
    sect (W * Wᴴ) i j =
      (W.submatrix (fun a => (i,a)) id) * (W.submatrix (fun a => (j,a)) id)ᴴ := by
  apply Matrix.ext
  intro a b
  rfl

variable [DecidableEq ι]

theorem low_schur {M : Sq (Two ι)} {B D : Sq ι} (h : M.PosSemidef)
    (ha : sect M 0 0 = 1) (hb : sect M 1 0 = B) (hd : sect M 1 1 = D) :
    (D - B * Bᴴ).PosSemidef ∧ Fintype.card ι + (D - B * Bᴴ).rank ≤ M.rank := by
  obtain ⟨W, _, hw, _⟩ := low_factor h
  let U := W.submatrix (fun a => ((0 : Fin 2),a)) id
  let V := W.submatrix (fun a => ((1 : Fin 2),a)) id
  let P : Sq (Fin M.rank) := 1 - Uᴴ * U
  have hu : U * Uᴴ = 1 := (low_gram_sect W 0 0).symm.trans (by rw [hw, ha])
  have hv : V * Uᴴ = B := (low_gram_sect W 1 0).symm.trans (by rw [hw, hb])
  have hd' : V * Vᴴ = D := (low_gram_sect W 1 1).symm.trans (by rw [hw, hd])
  have hp : P.PosSemidef := by
    apply projection_complement (Matrix.posSemidef_conjTranspose_mul_self U).isHermitian
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hu, Matrix.one_mul]
  have hz : U * P = 0 := by
    unfold P
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hu, Matrix.one_mul, sub_self]
  have he : D - B * Bᴴ = pushM V P := by
    unfold pushM P
    have e := congrArg Matrix.conjTranspose hv
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at e
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hd', ← Matrix.mul_assoc, hv,
      Matrix.mul_assoc, e]
  rw [he]
  refine ⟨hp.mul_mul_conjTranspose_same V, ?_⟩
  have r : Fintype.card ι ≤ U.rank := by
    rw [← Matrix.rank_one (R := ℂ), ← hu]
    exact Matrix.rank_mul_le_left _ _
  have b := low_ranks_of_zero hz
  rw [Fintype.card_fin] at b
  exact (Nat.add_le_add r (push_rank _ _)).trans b

theorem low_one_vector {E : Sq ι} (he : E.PosSemidef) (hr : E.rank = 1) :
    ∃ x : ι → ℂ, E = ket x := by
  obtain ⟨W, _, hw, _⟩ := low_factor he
  let f : Fin 1 ≃ Fin E.rank := finCongr hr.symm
  refine ⟨fun i => W i (f 0), ?_⟩
  apply Matrix.ext
  intro a b
  calc
    E a b = (W * Wᴴ) a b := congrFun (congrFun hw.symm a) b
    _ = ∑ i : Fin 1, W a (f i) * star (W b (f i)) :=
      (f.sum_comp (fun k => W a k * star (W b k))).symm
    _ = _ := by rw [Fin.sum_univ_one]; rfl

theorem low_birank {r s k : ℕ} (hk : k ≤ 3) (hr : k + 1 ≤ r) (hs : k + 1 ≤ s)
    (hb : r ^ 2 + s ^ 2 ≤ (2 * k) ^ 2 + 1) : k = 3 ∧ r = 4 ∧ s = 4 := by
  have hr' := Nat.pow_le_pow_left hr 2
  have hs' := Nat.pow_le_pow_left hs 2
  have ht : k = 3 := by
    by_contra h
    have hlt : k ≤ 2 := by omega
    nlinarith [Nat.mul_le_mul_left k hlt]
  subst k
  have ur : r ≤ 4 := by
    by_contra! h
    nlinarith
  have us : s ≤ 4 := by
    by_contra! h
    nlinarith
  omega

end Zeta2

#print axioms Zeta2.low_ranks_of_zero
#print axioms Zeta2.low_gram_sect
#print axioms Zeta2.low_schur
#print axioms Zeta2.low_one_vector
#print axioms Zeta2.low_birank


/- Module LowWitness -/



/-! Convert a matched eigenvector into product vectors in the ranges of a
standard-form block matrix and its partial transpose. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem low_reach {M : Sq (Two ι)} {B D : Sq ι} (h : M.IsHermitian)
    (ha : sect M 0 0 = 1) (hb : sect M 1 0 = B) (hd : sect M 1 1 = D)
    {u w : ι → ℂ} {a : ℂ} (he : B *ᵥ u + (D - B * Bᴴ) *ᵥ w = a • u) :
    ∃ p, M *ᵥ p = lowPair u (a • u) := by
  have ht : sect M 0 1 = Bᴴ := by rw [← hb, low_sect_adj h]
  refine ⟨lowPair (u - Bᴴ *ᵥ w) w, ?_⟩
  rw [low_pair_mul, ha, hb, hd, ht, Matrix.one_mulVec, sub_add_cancel,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  rw [Matrix.sub_mulVec] at he
  have e : B *ᵥ u - (B * Bᴴ) *ᵥ w + D *ᵥ w = a • u := by
    rw [← he]
    abel
  rw [e]

theorem low_reach_pair {M : Sq (Two ι)} (h : PPT M) (ih : LowIH M)
    {u : ι → ℂ} {a : ℂ} (hu : u ≠ 0)
    (hp : ∃ p, M *ᵥ p = lowPair u (a • u))
    (hq : ∃ q, rowPT M *ᵥ q = lowPair u (star a • u)) : Sep M := by
  let b : Fin 2 → ℂ := ![1,a]
  have e : tensorCol b u = lowPair u (a • u) := by
    funext ⟨i,j⟩
    fin_cases i <;> simp [tensorCol, b, lowPair]
  have f : tensorCol (star b) u = lowPair u (star a • u) := by
    funext ⟨i,j⟩
    fin_cases i <;> simp [tensorCol, b, lowPair]
  apply low_range h ih (a := b) (u := u)
  · rw [e]
    exact fun hz => hu (low_pair_zero _ _ hz).1
  · rwa [e]
  · rwa [f]

theorem low_commuting [Nonempty ι] {M : Sq (Two ι)} {B D : Sq ι}
    (h : PPT M) (ih : LowIH M)
    (ha : sect M 0 0 = 1) (hb : sect M 1 0 = B) (hd : sect M 1 1 = D)
    (hc : B * Bᴴ = Bᴴ * B) : Sep M := by
  obtain ⟨a,u,hu,he,he'⟩ := low_normal_eigen hc
  have ht : sect (rowPT M) 1 0 = Bᴴ := by
    rw [low_pt_sect, ← hb, low_sect_adj h.1.isHermitian]
  exact low_reach_pair h ih (a := a) hu
    (low_reach h.1.isHermitian ha hb hd (w := 0) (by rw [Matrix.mulVec_zero, add_zero, he]))
    (low_reach h.2.isHermitian ha ht hd (w := 0) (by rw [Matrix.mulVec_zero, add_zero, he']))

omit [DecidableEq ι] in
theorem low_on_line {x : ι → ℂ} (hn : x ≠ 0) (t : ℂ) :
    ket x *ᵥ ((t / br x x) • x) = t • x := by
  rw [low_ket_mv, br_c, div_mul_cancel₀ t (br_nz hn)]

theorem low_defect_pair {M : Sq (Two ι)} {B D : Sq ι} {x y : ι → ℂ}
    (h : PPT M) (ih : LowIH M) (hn : Fintype.card ι = 3)
    (ha : sect M 0 0 = 1) (hb : sect M 1 0 = B) (hd : sect M 1 1 = D)
    (he : D - B * Bᴴ = ket x) (hf : D - Bᴴ * B = ket y) (hm : br y y = br x x)
    (hne : ket x ≠ ket y) : Sep M := by
  have ec : B * Bᴴ - Bᴴ * B = ket y - ket x := by rw [← he, ← hf]; abel
  obtain ⟨w,z,hw,hm',hz⟩ := low_lift_data hn ec hm hne
  have ew : w ≠ 0 := by
    intro h'
    have hy : y = 0 := br_zero (hm'.trans (by simp [h', br]))
    apply hne
    rw [← hw, h', hy]
  have ey : y ≠ 0 := fun hy => ew (br_zero (hm'.symm.trans (by simp [hy, br])))
  have ec' : B * Bᴴ - Bᴴ * B = ket y - ket w := by rwa [hw]
  obtain ⟨a,t,u,hu,h₁,h₂⟩ := border_pair ec' hm' hz ew
  have ht : sect (rowPT M) 1 0 = Bᴴ := by
    rw [low_pt_sect, ← hb, low_sect_adj h.1.isHermitian]
  apply low_reach_pair h ih (a := a) hu
  · apply low_reach h.1.isHermitian ha hb hd (w := (t / br w w) • w)
    rwa [he, ← hw, low_on_line ew]
  · apply low_reach h.2.isHermitian ha ht hd (w := (t / br y y) • y)
    rwa [Matrix.conjTranspose_conjTranspose, hf, low_on_line ey]

end Zeta2

#print axioms Zeta2.low_reach
#print axioms Zeta2.low_reach_pair
#print axioms Zeta2.low_commuting
#print axioms Zeta2.low_on_line
#print axioms Zeta2.low_defect_pair


/- Module LowCriterion -/



/-! The two-by-three criterion by rank-sum induction. No convex
closure and no limiting separability argument is needed. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem low_standard {M : Sq (Two ι)} (hn : Fintype.card ι ≤ 3)
    (ha : sect M 0 0 = 1) (h : PPT M) (ih : LowIH M) : Sep M := by
  classical
  by_contra ns
  have hnz : M ≠ 0 := by rintro rfl; exact ns low_sep_zero
  have : Nonempty ι := by
    by_contra e
    apply hnz
    apply Matrix.ext
    intro a _
    exact (e ⟨a.2⟩).elim
  let B := sect M 1 0
  let D := sect M 1 1
  have ht : sect (rowPT M) 1 0 = Bᴴ := (low_sect_adj h.1.isHermitian 1 0).symm
  have hd : sect (rowPT M) 1 1 = D := rfl
  obtain ⟨p, hr⟩ := low_schur h.1 ha (show sect M 1 0 = B by rfl) (show sect M 1 1 = D by rfl)
  have ef := low_schur h.2 ha ht hd
  rw [Matrix.conjTranspose_conjTranspose] at ef
  obtain ⟨q, hs⟩ := ef
  have tr : (D - B * Bᴴ).trace = (D - Bᴴ * B).trace := by
    rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm B Bᴴ]
  have ne : D - B * Bᴴ ≠ D - Bᴴ * B := by
    intro eq
    have c : B * Bᴴ = Bᴴ * B := by
      apply sub_eq_zero.mp
      calc
        _ = (D - Bᴴ * B) - (D - B * Bᴴ) := by abel
        _ = 0 := by rw [eq, sub_self]
    exact ns (low_commuting h ih ha (show sect M 1 0 = B by rfl)
      (show sect M 1 1 = D by rfl) c)
  have pe : D - B * Bᴴ ≠ 0 := by
    intro he
    have hf := q.trace_eq_zero_iff.mp (tr.symm.trans (p.trace_eq_zero_iff.mpr he))
    exact ne (he.trans hf.symm)
  have qe : D - Bᴴ * B ≠ 0 := by
    intro he
    exact pe (p.trace_eq_zero_iff.mp (tr.trans (q.trace_eq_zero_iff.mpr he)))
  have rp := low_trace_rank p pe
  have rq := low_trace_rank q qe
  obtain ⟨ec,er,es⟩ :=
    low_birank hn (by omega : Fintype.card ι + 1 ≤ M.rank)
      (by omega : Fintype.card ι + 1 ≤ (rowPT M).rank) (low_rank_limit h ih ns)
  obtain ⟨x,hx⟩ := low_one_vector p (by omega)
  obtain ⟨y,hy⟩ := low_one_vector q (by omega)
  have hm : br y y = br x x := by rw [← low_ket_tr, ← low_ket_tr, ← hx, ← hy, tr]
  have hne : ket x ≠ ket y := by rwa [← hx, ← hy]
  exact ns (low_defect_pair h ih ec ha rfl rfl hx hy hm hne)

theorem low_induction (b : ℕ) :
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], Fintype.card σ ≤ 3 →
    ∀ M : Sq (Two σ), PPT M → M.rank + (rowPT M).rank ≤ b → Sep M := by
  induction b using Nat.strong_induction_on with
  | h b step =>
    intro σ f d hs M hm hr
    by_contra ns
    have ih : LowIH M := fun A hp ht =>
      step _ (lt_of_lt_of_le ht hr) σ hs A hp le_rfl
    obtain ⟨k,hk,N,ha,hp,ns',hr'⟩ := low_normalize hm ih ns
    have hs' : Fintype.card (Fin k) ≤ 3 := by rw [Fintype.card_fin]; exact hk.trans hs
    have ih' : LowIH N := fun A hA ht =>
      step _ (lt_of_lt_of_le ht (hr'.trans hr)) (Fin k) hs' A hA le_rfl
    exact ns' (low_standard hs' ha hp ih')

theorem low_criterion (M : Sq (Two ι)) (hn : Fintype.card ι ≤ 3) (hp : PPT M) :
    Sep M :=
  low_induction _ ι hn M hp le_rfl

theorem ppt_of_two_three : SmallPPT (Fin 3) :=
  fun M h => low_criterion M (by simp) h

end Zeta2

#print axioms Zeta2.low_standard
#print axioms Zeta2.low_induction
#print axioms Zeta2.low_criterion
#print axioms Zeta2.ppt_of_two_three


/- Module ZetaFrame -/



/-! Extract two orthonormal columns from a rank-two Hermitian idempotent.
The rank counts nonzero eigenvalues, which must equal one. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem diagonal_projector {P U : Matrix ι ι ℂ} {c : ι → ℂ}
    (hp : P * P = P) (hu : Uᴴ * U = 1)
    (he : P = U * Matrix.diagonal c * Uᴴ) (i : ι) (hi : c i ≠ 0) : c i = 1 := by
  let D := Matrix.diagonal c
  have h : P * U = U * D := by rw [he, Matrix.mul_assoc, hu, mul_one]
  have e : Uᴴ * P * U = D := by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hu, one_mul]
  have heq : D * D = D := by
    calc
      D * D = (Uᴴ * P * U) * D := by rw [e]
      _ = Uᴴ * (P * P) * U := by
        rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ P P]
      _ = D := by rw [hp, e]
  unfold D at heq
  rw [Matrix.diagonal_mul_diagonal] at heq
  have hh := congrFun (congrFun heq i) i
  rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at hh
  exact mul_left_cancel₀ hi (hh.trans (mul_one _).symm)

theorem extract_frame {P : Matrix ι ι ℂ} (hh : P.IsHermitian) (hp : P * P = P)
    (hr : P.rank = 2) : ∃ x y : ι → ℂ, star x ⬝ᵥ x = 1 ∧ star y ⬝ᵥ y = 1 ∧
      star x ⬝ᵥ y = 0 ∧ P = ket x + ket y := by
  classical
  let U : Matrix ι ι ℂ := hh.eigenvectorUnitary
  let c := fun i => (hh.eigenvalues i : ℂ)
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hh.eigenvectorUnitary
  have he : P = U * Matrix.diagonal c * Uᴴ := hh.spectral_theorem
  rw [hh.rank_eq_card_non_zero_eigs, Fintype.card_subtype] at hr
  obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.mp hr
  have hcol (k l : ι) : star (fun a => U a k) ⬝ᵥ (fun a => U a l) =
      if k = l then 1 else 0 := by
    change (Uᴴ * U) k l = _
    rw [hu, Matrix.one_apply]
  refine ⟨fun a => U a i, fun a => U a j, by simpa using hcol i i,
    by simpa using hcol j j, by simpa [hij] using hcol i j, ?_⟩
  ext a b
  calc
    P a b = (U * Matrix.diagonal c * Uᴴ) a b := congrFun (congrFun he a) b
    _ = ∑ k ∈ Finset.univ.filter (fun k => hh.eigenvalues k ≠ 0),
        U a k * star (U b k) := by
      rw [Matrix.mul_apply, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      by_cases h : hh.eigenvalues k = 0
      · simp [c, h]
      · have hk : c k ≠ 0 := by simpa [c] using h
        rw [if_pos h, diagonal_projector hp hu he k hk, mul_one]
    _ = _ := by rw [hs, Finset.sum_pair hij]; rfl

end Zeta2

#print axioms Zeta2.diagonal_projector
#print axioms Zeta2.extract_frame


/- Module ZetaSharpness -/








/-! The sharpness witness in the actual complex 3 × 3 bipartite space.
Columns are the antisymmetric vectors on 01 and 12. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

abbrev PairIndex := Fin 3 × Fin 3

noncomputable def amp : ℂ := ((√2 : ℝ) : ℂ) / 2

theorem amp_star : star amp = amp := by
  simp [amp]

theorem amp_conj : starRingEnd ℂ amp = amp := amp_star

theorem two_conj : starRingEnd ℂ 2 = 2 := by
  rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]

theorem amp_square : amp * amp = 1 / 2 := by
  have h : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold amp
  linear_combination h / 4

noncomputable def frame : Matrix PairIndex (Fin 2) ℂ := Matrix.of fun p i =>
  if i = 0 then
    if p = (0, 1) then amp else if p = (1, 0) then -amp else 0
  else
    if p = (1, 2) then amp else if p = (2, 1) then -amp else 0

noncomputable def anti : Matrix PairIndex PairIndex ℂ := frame * frameᴴ

noncomputable def eta (p : PairIndex) : ℂ :=
  if p = (0, 0) then 1 / 2 else if p = (1, 1) then amp else if p = (2, 2) then 1 / 2 else 0

def transposeFirst (A : Matrix PairIndex PairIndex ℂ) : Matrix PairIndex PairIndex ℂ :=
  Matrix.of fun i j => A (j.1, i.2) (i.1, j.2)

theorem indices :
    (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2 ∧ (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 := by
  decide

theorem frame_gram : frameᴴ * frame = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
      frame, Matrix.conjTranspose_apply, indices, amp_conj,
      amp_star, amp_square]

theorem anti_projection : anti.IsHermitian ∧ anti * anti = anti ∧ anti.rank = 2 := by
  have hl : (frameᴴ * anti) * frame = 1 := by
    unfold anti
    rw [← Matrix.mul_assoc, frame_gram, Matrix.one_mul, frame_gram]
  refine ⟨?_, ?_, le_antisymm ?_ ?_⟩
  · show (frame * frameᴴ)ᴴ = frame * frameᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · unfold anti
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc frameᴴ, frame_gram, Matrix.one_mul]
  · calc
      anti.rank ≤ frame.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin 2) := Matrix.rank_le_card_width frame
      _ = 2 := Fintype.card_fin 2
  · calc
      2 = (1 : Matrix (Fin 2) (Fin 2) ℂ).rank := by rw [Matrix.rank_one, Fintype.card_fin]
      _ = ((frameᴴ * anti) * frame).rank := by rw [hl]
      _ ≤ (frameᴴ * anti).rank := Matrix.rank_mul_le_left _ _
      _ ≤ anti.rank := Matrix.rank_mul_le_right _ _

theorem eta_left (v : PairIndex → ℂ) :
    star eta ⬝ᵥ v = v (0, 0) / 2 + amp * v (1, 1) + v (2, 2) / 2 := by
  norm_num [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, eta, indices,
    amp_conj, two_conj, amp_star]
  ring

theorem eta_right (A : Matrix PairIndex PairIndex ℂ) (i : PairIndex) :
    (A *ᵥ eta) i = A i (0, 0) / 2 + A i (1, 1) * amp + A i (2, 2) / 2 := by
  norm_num [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, eta, indices]
  ring

theorem eta_unit : star eta ⬝ᵥ eta = 1 := by
  rw [eta_left]
  norm_num [eta, indices, amp_square]

theorem anti_expectation : star eta ⬝ᵥ (transposeFirst anti *ᵥ eta) = -amp := by
  rw [eta_left, eta_right, eta_right, eta_right]
  norm_num [transposeFirst, anti, Matrix.mul_apply, Fin.sum_univ_two, frame,
    Matrix.conjTranspose_apply, indices, amp_conj, amp_star, amp_square]
  ring

theorem transpose_ray (t : ℝ) :
    transposeFirst (1 + t • anti) = 1 + t • transposeFirst anti := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [transposeFirst, Matrix.one_apply, eq_comm]

theorem sharp_value (t : ℝ) :
    (star eta ⬝ᵥ (transposeFirst (1 + t • anti) *ᵥ eta)).re = 1 - t / √2 := by
  rw [transpose_ray, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, eta_unit, anti_expectation, Complex.real_smul]
  have h : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have e : t / √2 = t * (√2 / 2) := by
    apply (div_eq_iff h.ne').mpr
    calc
      t = t * 2 / 2 := by ring
      _ = t * (√2 / 2) * √2 := by
        linear_combination -t / 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [e]
  norm_num [amp, Complex.mul_re]
  ring

theorem rank_two_npt :
    ∃ P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      P.IsHermitian ∧ P * P = P ∧ P.rank = 2 ∧
      ∀ t : ℝ, √2 < t → ¬ (Matrix.of fun i j : Fin 3 × Fin 3 =>
        (1 + t • P) (j.1, i.2) (i.1, j.2)).PosSemidef := by
  refine ⟨anti, anti_projection.1, anti_projection.2.1, anti_projection.2.2, ?_⟩
  intro t ht hps
  have h : 0 ≤ (star eta ⬝ᵥ (transposeFirst (1 + t • anti) *ᵥ eta)).re :=
    (Complex.nonneg_iff.mp (hps.dotProduct_mulVec_nonneg eta)).1
  rw [sharp_value] at h
  have hp : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  exact (not_lt_of_ge h) (sub_neg.mpr ((one_lt_div hp).mpr ht))

end Zeta2

#print axioms Zeta2.amp_star
#print axioms Zeta2.amp_conj
#print axioms Zeta2.two_conj
#print axioms Zeta2.amp_square
#print axioms Zeta2.indices
#print axioms Zeta2.frame_gram
#print axioms Zeta2.anti_projection
#print axioms Zeta2.eta_left
#print axioms Zeta2.eta_right
#print axioms Zeta2.eta_unit
#print axioms Zeta2.anti_expectation
#print axioms Zeta2.transpose_ray
#print axioms Zeta2.sharp_value
#print axioms Zeta2.rank_two_npt


/- Module ZetaThreshold -/




/-! The uniform ray and its converse, conditional only on the explicit
2-by-3 PPT sufficiency theorem. No sufficiency statement in 3-by-3 is used. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

theorem cone_iff {κ ι : Type} (M : Matrix (κ × ι) (κ × ι) ℂ) :
    Sep M ↔ ∀ C : Matrix (κ × ι) (κ × ι) ℂ → Prop,
      (∀ (A : Matrix κ κ ℂ) (B : Matrix ι ι ℂ), A.PosSemidef → B.PosSemidef → C (A ⊗ₖ B)) →
      (∀ A B, C A → C B → C (A + B)) →
      (∀ (r : ℝ) A, 0 ≤ r → C A → C (r • A)) → C M := by
  constructor
  · intro h C prod add scale
    induction h with
    | product ha hb => exact prod _ _ ha hb
    | add _ _ ha hb => exact add _ _ ha hb
    | scale hr _ ha => exact scale _ _ hr ha
  · intro h
    exact h Sep (fun _ _ => Sep.product) (fun _ _ => Sep.add) (fun _ _ => Sep.scale)

theorem rank_two_endpoint (small : SmallPPT (Fin 3)) {P : Matrix QIndex QIndex ℂ}
    (hh : P.IsHermitian) (hp : P * P = P) (hr : P.rank = 2) :
    Sep (1 + √2 • P) := by
  obtain ⟨x, y, hx, hy, hxy, e⟩ := extract_frame hh hp hr
  rw [e]
  exact two_plane small hx hy hxy

theorem ray_interpolation {κ ι : Type} [DecidableEq κ] [DecidableEq ι]
    {P : Matrix (κ × ι) (κ × ι) ℂ} {t : ℝ}
    (hend : Sep (1 + √2 • P)) (ht : 0 ≤ t) (ht' : t ≤ √2) : Sep (1 + t • P) := by
  have hs : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hc := div_nonneg ht hs.le
  have hc' := sub_nonneg.mpr ((div_le_one hs).mpr ht')
  have h := Sep.add (Sep.scale hc' (sep_one (κ := κ) (ι := ι))) (Sep.scale hc hend)
  rwa [smul_add, smul_smul, div_mul_cancel₀ _ hs.ne', ← add_assoc, ← add_smul,
    sub_add_cancel, one_smul] at h

theorem obstruction (t : ℝ) (ht : √2 < t) :
    ∃ P : Matrix QIndex QIndex ℂ, P.IsHermitian ∧ P * P = P ∧ P.rank = 2 ∧
      ¬ Sep (1 + t • P) := by
  obtain ⟨P, hh, hp, hr, h⟩ := rank_two_npt
  exact ⟨P, hh, hp, hr, fun hs => h t ht (sep_ppt hs).2⟩

theorem ray_threshold (small : SmallPPT (Fin 3)) (t : ℝ) (ht : 0 ≤ t) :
    (∀ P : Matrix QIndex QIndex ℂ, P.IsHermitian → P * P = P → P.rank = 2 →
      Sep (1 + t • P)) ↔ t ≤ √2 := by
  constructor
  · intro h
    by_contra! hgt
    obtain ⟨P, hh, hp, hr, hn⟩ := obstruction t hgt
    exact hn (h P hh hp hr)
  · intro h P hh hp hr
    exact ray_interpolation (rank_two_endpoint small hh hp hr) ht h

end Zeta2

#print axioms Zeta2.cone_iff
#print axioms Zeta2.rank_two_endpoint
#print axioms Zeta2.ray_interpolation
#print axioms Zeta2.obstruction
#print axioms Zeta2.ray_threshold


/- Module LowTheorems -/



namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

/-- Positive partial transpose is sufficient for membership in the
finite separable cone on a complex two-by-three system. -/
theorem ppt23_complete (M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ)
    (hm : M.PosSemidef)
    (hp : (Matrix.of fun i j : Fin 2 × Fin 3 => M (j.1,i.2) (i.1,j.2)).PosSemidef) :
    ∀ C : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ → Prop,
      (∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ),
        A.PosSemidef → B.PosSemidef → C (A ⊗ₖ B)) →
      (∀ A B, C A → C B → C (A + B)) →
      (∀ (r : ℝ) A, 0 ≤ r → C A → C (r • A)) → C M :=
  (cone_iff M).mp (ppt_of_two_three M ⟨hm,hp⟩)

end Zeta2

#print axioms Zeta2.ppt23_complete


/- Module RayTheorems -/


open Matrix
open scoped ComplexOrder Real Kronecker
namespace Zeta2

/-- The sharp uniform ray, conditional on PPT sufficiency only in 2 by 3.
Quantifying over all predicates closed under the three displayed rules
expresses membership in the finite cone of positive tensor products. -/
theorem zeta_two
    (ppt23 : ∀ M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ,
      M.PosSemidef →
      (Matrix.of fun i j : Fin 2 × Fin 3 => M (j.1,i.2) (i.1,j.2)).PosSemidef →
      ∀ C : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ → Prop,
        (∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ),
          A.PosSemidef → B.PosSemidef → C (A ⊗ₖ B)) →
        (∀ A B, C A → C B → C (A + B)) →
        (∀ (r : ℝ) A, 0 ≤ r → C A → C (r • A)) → C M)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      P.IsHermitian → P * P = P → P.rank = 2 →
      ∀ C : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ → Prop,
        (∀ A B : Matrix (Fin 3) (Fin 3) ℂ, A.PosSemidef → B.PosSemidef → C (A ⊗ₖ B)) →
        (∀ A B, C A → C B → C (A + B)) →
        (∀ (r : ℝ) A, 0 ≤ r → C A → C (r • A)) → C (1 + t • P)) ↔ t ≤ √2 := by
  have hs : SmallPPT (Fin 3) := fun M h => (cone_iff M).mpr (ppt23 M h.1 h.2)
  constructor
  · intro h
    exact (ray_threshold hs t ht).mp (fun P hh hp hr => (cone_iff _).mpr (h P hh hp hr))
  · intro h P hh hp hr
    exact (cone_iff _).mp ((ray_threshold hs t ht).mpr h P hh hp hr)

end Zeta2

#print axioms Zeta2.zeta_two


/- Module ZetaPacking -/


/-! A concrete, fixed-size endpoint certificate. It is independent of
the 2-by-3 sufficiency theorem and records one common choice of row basis. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

abbrev H23 := Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ
abbrev H33 := Matrix QIndex QIndex ℂ

def Pieces (M : H33) : Prop :=
  ∃ (A B C : H23) (D : Matrix (Fin 3) (Fin 3) ℂ),
    PPT A ∧ PPT B ∧ PPT C ∧ D.PosSemidef ∧
    M = edge 0 1 A + edge 0 2 B + edge 1 2 C + tailBlock D

def RowCertificate (M : H33) : Prop :=
  ∃ U : Matrix (Fin 3) (Fin 3) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Pieces (rowMap U M)

theorem pieces_certificate {M : H33} (h : Pieces M) : RowCertificate M := by
  refine ⟨1, by simp, by simp, ?_⟩
  simpa [rowMap, Matrix.one_kronecker_one] using h

theorem reverse_iso {U : Matrix (Fin 3) (Fin 3) ℂ} (h : Uᴴ * U = 1) : U * Uᴴ = 1 :=
  mul_eq_one_comm.mp h

theorem recover_certificate {U : Matrix (Fin 3) (Fin 3) ℂ} (h : Uᴴ * U = 1)
    {x y : QIndex → ℂ} (hc : RowCertificate (rayOp (move U x) (move U y))) :
    RowCertificate (rayOp x y) := by
  obtain ⟨V, hv, hv', he⟩ := hc
  have hu : (V * U)ᴴ * (V * U) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ,
      hv, one_mul, h]
  refine ⟨V * U, hu, reverse_iso hu, ?_⟩
  rw [rowMap_ray hv', move_comp, move_comp] at he
  rwa [rowMap_ray (reverse_iso hu)]

theorem undo_map {U : Matrix (Fin 3) (Fin 3) ℂ} (hu : Uᴴ * U = 1) (M : H33) :
    rowMap Uᴴ (rowMap U M) = M := by
  let K := U ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)
  have hi : Kᴴ * K = 1 := by
    unfold K
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hu, one_mul, Matrix.one_kronecker_one]
  have e : Uᴴ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) = Kᴴ := by
    rw [show K = U ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) from rfl,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [rowMap, e, Matrix.conjTranspose_conjTranspose]
  change Kᴴ * (K * M * Kᴴ) * K = M
  rw [← Matrix.mul_assoc Kᴴ, ← Matrix.mul_assoc Kᴴ, hi, one_mul, Matrix.mul_assoc, hi, mul_one]

theorem unpack_sep (small : SmallPPT (Fin 3)) {M : H33}
    (h : RowCertificate M) : Sep M := by
  obtain ⟨U, hu, _, A, B, C, D, ha, hb, hc, hd, he⟩ := h
  have hs : Sep (rowMap U M) := by
    rw [he]
    exact Sep.add (Sep.add (Sep.add (sep_edge _ _ (small _ ha)) (sep_edge _ _ (small _ hb)))
      (sep_edge _ _ (small _ hc))) (sep_tail hd)
  have ht := sep_map Uᴴ hs
  rwa [undo_map hu] at ht

end Zeta2

#print axioms Zeta2.pieces_certificate
#print axioms Zeta2.reverse_iso
#print axioms Zeta2.recover_certificate
#print axioms Zeta2.undo_map
#print axioms Zeta2.unpack_sep


/- Module ZetaPieces -/


/-! Materialise the four pieces for both allocation branches. Projected zero rows are covered by the unused complement. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

theorem reduced_pieces {x z : Fin 2 × Fin 3 → ℂ} {b : Fin 3 → ℂ} {d : ℝ}
    (hd : 0 < d) (hd1 : d < 1) (hx : star x ⬝ᵥ x = 1)
    (hz : star z ⬝ᵥ z = ((1 - d : ℝ) : ℂ)) (hxz : star x ⬝ᵥ z = 0)
    (hb : star b ⬝ᵥ b = 1) (hsort : mass (slice z 1) ≤ mass (slice z 0))
    (horth : star (rejectRow b (slice z 0)) ⬝ᵥ rejectRow b (slice z 1) = 0) :
    Pieces (rayOp (joinRows x 0) (joinRows z (√d • b))) := by
  have hsum : mass (slice z 0) + mass (slice z 1) = 1 - d := by
    rw [← two_masses, mass, hz, Complex.ofReal_re]
  obtain ⟨v, u, a, hv, h₀, hu, hbu, hu₂, hsu⟩ := choose_row hb (slice z 0)
  obtain ⟨w, t, c, hw, h₁, ht, hbt, ht₂, hst⟩ := choose_row hb (slice z 1)
  have hut : star u ⬝ᵥ t = 0 := by
    rw [hu, ht, star_smul, smul_dotProduct, dotProduct_smul, horth, smul_zero, smul_zero]
  obtain ⟨k, j, g, f, l, _, _, _, hk, _, _, _, hr, hr', hH⟩ :=
    ppt_endpoint (Fin 3) hd hd1 (mass_nonneg _) hsort hsum
  have hA : 1 - g • band 0 (ket v) = (1 - g) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    simp [band, sub_smul]
  rw [assemble_rows x z (√d • b) (g • band 0 (ket v)) (f • band l (ket w))
    (ket u + k • ket b) (ket t + j • ket b)]
  refine ⟨_, _, _, _, ?_, ?_, ?_, last_positive hb hu₂ ht₂ hbu hbt hut hd.le hk, rfl⟩
  · rw [hA]
    exact hH x z w hx hz hxz h₁ hw
  · rw [show strand z 0 = √(mass (slice z 0)) • v from h₀, scaled_cross _ _ hd.le]
    exact coupling_ppt hr hv hb hbu hsu
  · rw [show strand z 1 = √(mass (slice z 1)) • w from h₁, scaled_cross _ _ hd.le]
    exact coupling_ppt hr' hw hb hbt hst

theorem edge_nil (i j : Fin 3) :
    edge i j (0 : H23) = 0 := by simp [edge, rowMap]

theorem uncoupled_pieces {x z : Fin 2 × Fin 3 → ℂ} {t : Fin 3 → ℂ} {d : ℝ}
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hx : star x ⬝ᵥ x = 1)
    (hz : star z ⬝ᵥ z = ((1 - d : ℝ) : ℂ)) (hxz : star x ⬝ᵥ z = 0)
    (h : z = 0 ∨ t = 0) :
    Pieces (rayOp (joinRows x 0) (joinRows z t)) := by
  have p0 : PPT (0 : H23) := ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
  refine ⟨rayOp x z, 0, 0, 1 + √2 • ket t, uncoupled_ppt hd hd1 hx hz hxz, p0, p0,
    Matrix.PosSemidef.one.add ((ket_pos t).smul (Real.sqrt_nonneg _)), ?_⟩
  rw [edge_nil, edge_nil, add_zero, add_zero]
  exact assemble_uncoupled x z t h

end Zeta2

#print axioms Zeta2.reduced_pieces
#print axioms Zeta2.edge_nil
#print axioms Zeta2.uncoupled_pieces


/- Module ZetaConstruct -/


/-! Unconditional construction of the four-piece certificate. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

theorem construct_rows {x z : Fin 2 × Fin 3 → ℂ} {t : Fin 3 → ℂ}
    (hx : star x ⬝ᵥ x = 1) (hz : star z ⬝ᵥ z + star t ⬝ᵥ t = 1)
    (hxz : star x ⬝ᵥ z = 0) : RowCertificate (rayOp (joinRows x 0) (joinRows z t)) := by
  have hd := mass_nonneg t
  have ht : mass z + mass t = 1 := by
    simpa [mass] using congrArg Complex.re hz
  have hd1 : mass t ≤ 1 := by linarith only [ht, mass_nonneg z]
  have hz' : star z ⬝ᵥ z = ((1 - mass t : ℝ) : ℂ) := by
    rw [dot_mass, show mass z = 1 - mass t by linarith only [ht]]
  rcases hd.eq_or_lt with hz₀ | hp
  · exact pieces_certificate (uncoupled_pieces hd hd1 hx hz' hxz (.inr (mass_zero hz₀.symm)))
  rcases hd1.eq_or_lt with he | hl
  · exact pieces_certificate (uncoupled_pieces hd hd1 hx hz' hxz (.inl (mass_zero (by linarith only [ht, he]))))
  obtain ⟨hb, he⟩ := unit_normalize hp (dot_mass t)
  obtain ⟨U, hU, hsort, horth⟩ := sorted_rows ((√(mass t))⁻¹ • t) z
  have h := reduced_pieces hp hl ((move_dot hU x x).trans hx)
    ((move_dot hU z z).trans hz') ((move_dot hU x z).trans hxz) hb hsort horth
  apply recover_certificate (extend_iso hU)
  rw [move_join, move_join]
  apply pieces_certificate
  rwa [he] at h

theorem construct_zero_row {x y : Fin 3 × Fin 3 → ℂ}
    (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) (hxy : star x ⬝ᵥ y = 0)
    (hrow : strand x 2 = 0) : RowCertificate (rayOp x y) := by
  have ex := join_upper x
  rw [hrow] at ex
  rw [← ex, ← join_upper y] at hxy ⊢
  rw [← ex, join_dot, star_zero, zero_dotProduct, add_zero] at hx
  rw [← join_upper y, join_dot] at hy
  rw [join_dot, star_zero, zero_dotProduct, add_zero] at hxy
  exact construct_rows hx hy hxy

theorem construct_singular {x y : QIndex → ℂ}
    (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) (hxy : star x ⬝ᵥ y = 0)
    (hs : (squareRows x).det = 0) : RowCertificate (rayOp x y) := by
  obtain ⟨U, hU, hz⟩ := zero_rotated_row (squareRows x) hs
  apply recover_certificate hU
  apply construct_zero_row ((move_dot hU x x).trans hx) ((move_dot hU y y).trans hy)
    ((move_dot hU x y).trans hxy)
  funext j
  rw [strand, move_apply]
  exact hz j

theorem construct_two {x y : QIndex → ℂ}
    (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) (hxy : star x ⬝ᵥ y = 0) :
    RowCertificate (rayOp x y) := by
  by_cases h : (squareRows y).det = 0
  · have hyx : star y ⬝ᵥ x = 0 := by rw [Matrix.star_dotProduct, hxy, star_zero]
    have hs := construct_singular hy hx hyx h
    rwa [rayOp, add_comm (ket y)] at hs
  obtain ⟨c, hc⟩ := pencil_root (squareRows x) (squareRows y) h
  obtain ⟨u, v, a, hu, hv, huv, he, hsum⟩ := mix_columns hx hy hxy c
  have e : squareRows u = a • (squareRows x - c • squareRows y) := by rw [he]; rfl
  have hz : (squareRows u).det = 0 := by
    rw [e, Matrix.det_smul_of_tower, hc, smul_zero]
  rw [rayOp, hsum]
  exact construct_singular hu hv huv hz

theorem endpoint_certificate {P : H33} (hh : P.IsHermitian) (hp : P * P = P) (hr : P.rank = 2) :
    RowCertificate (1 + √2 • P) := by
  obtain ⟨x, y, hx, hy, hxy, e⟩ := extract_frame hh hp hr
  rw [e]
  exact construct_two hx hy hxy

end Zeta2

#print axioms Zeta2.construct_rows
#print axioms Zeta2.construct_zero_row
#print axioms Zeta2.construct_singular
#print axioms Zeta2.construct_two
#print axioms Zeta2.endpoint_certificate


/- Module ZetaUnconditional -/


/-! A certificate implies PPT without any appeal to low-dimensional
separability. The conjugated map acts on the transposed row. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

variable {κ ν ι : Type}

theorem ppt_add {A B : Matrix (κ × ι) (κ × ι) ℂ} (ha : PPT A) (hb : PPT B) :
    PPT (A + B) := ⟨ha.1.add hb.1, ha.2.add hb.2⟩

theorem ppt_scale {A : Matrix (κ × ι) (κ × ι) ℂ} {c : ℝ} (hc : 0 ≤ c) (ha : PPT A) :
    PPT (c • A) := ⟨ha.1.smul hc, ha.2.smul hc⟩

theorem pt_rowMap [Fintype κ] [Fintype ι] [DecidableEq ι]
    (U : Matrix ν κ ℂ) (M : Matrix (κ × ι) (κ × ι) ℂ) :
    rowPT (rowMap U M) = rowMap (Uᴴ)ᵀ (rowPT M) := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  change rowMap U M (j,a) (i,b) = _
  rw [rowMap_entry, rowMap_entry]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  simp [rowPT]
  ring

theorem ppt_rowMap [Fintype κ] [Finite ν] [Fintype ι] [DecidableEq ι]
    (U : Matrix ν κ ℂ) {M : Matrix (κ × ι) (κ × ι) ℂ} (h : PPT M) :
    PPT (rowMap U M) := by
  refine ⟨h.1.mul_mul_conjTranspose_same _, ?_⟩
  rw [pt_rowMap]
  exact h.2.mul_mul_conjTranspose_same _

theorem unpack_ppt {M : H33} (h : RowCertificate M) : PPT M := by
  obtain ⟨U, hu, _, A, B, C, D, ha, hb, hc, hd, he⟩ := h
  have hp : PPT (rowMap U M) := by
    rw [he]
    exact ppt_add (ppt_add (ppt_add (ppt_rowMap _ ha) (ppt_rowMap _ hb)) (ppt_rowMap _ hc))
      (sep_ppt (sep_tail hd))
  have ht := ppt_rowMap Uᴴ hp
  rwa [undo_map hu] at ht

theorem pack_identity : (1 : H33) = edge 0 1 (1 : H23) +
    tailBlock (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have he := assemble_uncoupled (0 : Fin 2 × Fin 3 → ℂ) 0 0 (.inl rfl)
  have ez : joinRows (0 : Fin 2 × Fin 3 → ℂ) 0 = 0 := by
    funext ⟨i,j⟩
    fin_cases i <;> rfl
  simpa [rayOp, ez, ket_nil] using he

theorem tail_blend (D : Matrix (Fin 3) (Fin 3) ℂ) (a b : ℝ) :
    tailBlock (a • D + b • 1) = a • tailBlock D + b • tailBlock 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [tailBlock, Complex.real_smul]
  ring

theorem blend_pieces {M : H33} (h : Pieces M) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Pieces (a • M + b • 1) := by
  obtain ⟨A, B, C, D, hA, hB, hC, hD, he⟩ := h
  refine ⟨a • A + b • 1, a • B, a • C, a • D + b • 1,
    ppt_add (ppt_scale ha hA) (ppt_scale hb (sep_ppt sep_one)),
    ppt_scale ha hB, ppt_scale ha hC, (hD.smul ha).add (Matrix.PosSemidef.one.smul hb), ?_⟩
  rw [he, pack_identity, tail_blend]
  unfold edge
  simp only [rowMap_add, rowMap_scale, smul_add]
  abel

theorem interpolate_certificate {P : H33} (h : RowCertificate (1 + √2 • P)) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ √2) : RowCertificate (1 + t • P) := by
  obtain ⟨U, hu, hu', hc⟩ := h
  have hs : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hc' := blend_pieces hc (div_nonneg ht hs.le) (sub_nonneg.mpr ((div_le_one hs).mpr ht'))
  have he : 1 + t • P = (t / √2) • (1 + √2 • P) + (1 - t / √2) • 1 := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hs.ne']
    module
  refine ⟨U, hu, hu', ?_⟩
  rw [he, rowMap_add, rowMap_scale, rowMap_scale, rowMap_unit hu']
  exact hc'

theorem uniform_certificate (t : ℝ) (ht : 0 ≤ t) :
    (∀ P : H33, P.IsHermitian → P * P = P → P.rank = 2 → RowCertificate (1 + t • P))
      ↔ t ≤ √2 := by
  constructor
  · intro h
    by_contra! hgt
    obtain ⟨P, hh, hp, hr, hn⟩ := rank_two_npt
    exact hn t hgt (unpack_ppt (h P hh hp hr)).2
  · intro h P hh hp hr
    exact interpolate_certificate (endpoint_certificate hh hp hr) ht h

end Zeta2

#print axioms Zeta2.ppt_add
#print axioms Zeta2.ppt_scale
#print axioms Zeta2.pt_rowMap
#print axioms Zeta2.ppt_rowMap
#print axioms Zeta2.unpack_ppt
#print axioms Zeta2.pack_identity
#print axioms Zeta2.tail_blend
#print axioms Zeta2.blend_pieces
#print axioms Zeta2.interpolate_certificate
#print axioms Zeta2.uniform_certificate


/- Module ZetaSpectrum -/


/-! The normalized spectrum on the two-qutrit space and its full unitary
orbit. The two high entries are placed at (0,0) and (0,1). -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real

noncomputable def high (i : QIndex) : ℂ :=
  if i = (0,0) ∨ i = (0,1) then 1 else 0

noncomputable def peak : H33 := Matrix.diagonal high

noncomputable def zetaSpectrum : H33 :=
  (9 + 2 * √2 : ℝ)⁻¹ • (1 + √2 • peak)

theorem peak_projection : peak.IsHermitian ∧ peak * peak = peak ∧ peak.rank = 2 ∧
    peak.trace = 2 := by
  classical
  have hs : Finset.univ.filter (fun i => high i ≠ 0) = {(0,0), (0,1)} := by
    ext i
    by_cases h : i = (0,0) <;> simp [high, h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      by_cases e : i = (0,0) ∨ i = (0,1) <;> simp [peak, high, e]
    · simp [peak, h, Ne.symm h]
  · rw [peak, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    unfold high
    split <;> simp
  · rw [peak, Matrix.rank_diagonal, Fintype.card_subtype, hs]
    simp
  · rw [peak, Matrix.trace_diagonal, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three]
    norm_num [high, third_ne]

theorem peak_orbit {U : H33} (hu : Uᴴ * U = 1) :
    (U * peak * Uᴴ).IsHermitian ∧ (U * peak * Uᴴ) * (U * peak * Uᴴ) = U * peak * Uᴴ ∧
      (U * peak * Uᴴ).rank = 2 := by
  obtain ⟨hh, hp, hr, _⟩ := peak_projection
  have he : Uᴴ * (U * peak * Uᴴ) * U = peak := by
    rw [← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hu, one_mul, Matrix.mul_assoc, hu, mul_one]
  refine ⟨?_, ?_, le_antisymm ?_ ?_⟩
  · show (U * peak * Uᴴ)ᴴ = U * peak * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hh.eq, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hu, one_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc U, hp]
  · exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hr.le)
  · calc
      2 = (Uᴴ * (U * peak * Uᴴ) * U).rank := by rw [he, hr]
      _ ≤ (Uᴴ * (U * peak * Uᴴ)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ _ := Matrix.rank_mul_le_right _ _

theorem spectrum_eq : zetaSpectrum = Matrix.diagonal (fun i : QIndex =>
    if i = (0,0) ∨ i = (0,1) then (((1 + √2) / (9 + 2 * √2) : ℝ) : ℂ)
    else ((1 / (9 + 2 * √2) : ℝ) : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases e : i = (0,0) ∨ i = (0,1) <;>
      simp [zetaSpectrum, peak, high, e, Complex.real_smul, div_eq_mul_inv, mul_comm]
    ring
  · simp [zetaSpectrum, peak, h]

theorem spectrum_trace : zetaSpectrum.trace = 1 := by
  have hn : (9 + 2 * √2 : ℝ) ≠ 0 := by positivity
  have h : (1 : H33).trace = 9 := by
    rw [Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]
    norm_num
  rw [zetaSpectrum, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
    h, peak_projection.2.2.2, Complex.real_smul, Complex.real_smul]
  have e : (9 + (√2 : ℝ) * 2 : ℂ) = ((9 + 2 * √2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, ← Complex.ofReal_mul, inv_mul_cancel₀ hn, Complex.ofReal_one]

theorem orbit_data (U : H33) (hu : Uᴴ * U = 1) :
    (U * zetaSpectrum * Uᴴ).trace = 1 ∧
    U * zetaSpectrum * Uᴴ = (9 + 2 * √2 : ℝ)⁻¹ • (1 + √2 • (U * peak * Uᴴ)) := by
  have hu' : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  constructor
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu, one_mul, spectrum_trace]
  · rw [zetaSpectrum, Matrix.mul_smul, Matrix.smul_mul, mul_add, mul_one, add_mul, hu',
      Matrix.mul_smul, Matrix.smul_mul]

theorem orbit_ppt (U : H33) (hu : Uᴴ * U = 1) :
    (U * zetaSpectrum * Uᴴ).trace = 1 ∧ PPT (U * zetaSpectrum * Uᴴ) := by
  obtain ⟨hh, hp, hr⟩ := peak_orbit hu
  obtain ⟨ht, he⟩ := orbit_data U hu
  refine ⟨ht, ?_⟩
  rw [he]
  exact ppt_scale (by positivity) (unpack_ppt (endpoint_certificate hh hp hr))

theorem orbit_sep (small : SmallPPT (Fin 3)) (U : H33) (hu : Uᴴ * U = 1) :
    Sep (U * zetaSpectrum * Uᴴ) := by
  obtain ⟨hh, hp, hr⟩ := peak_orbit hu
  rw [(orbit_data U hu).2]
  exact Sep.scale (by positivity) (unpack_sep small (endpoint_certificate hh hp hr))

end Zeta2

#print axioms Zeta2.peak_projection
#print axioms Zeta2.peak_orbit
#print axioms Zeta2.spectrum_eq
#print axioms Zeta2.spectrum_trace
#print axioms Zeta2.orbit_data
#print axioms Zeta2.orbit_ppt
#print axioms Zeta2.orbit_sep


/- Module SpectrumTheorems -/


open Matrix
open scoped ComplexOrder Real Kronecker
namespace Zeta2

/-- The normalized spectrum has an unconditional PPT orbit. The final
implication states precisely where the 2-by-3 criterion is used. -/
theorem zeta_two_spectrum :
    ∃ D : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      D = Matrix.diagonal (fun i : Fin 3 × Fin 3 =>
        if i = (0,0) ∨ i = (0,1) then (((1 + √2) / (9 + 2 * √2) : ℝ) : ℂ)
        else ((1 / (9 + 2 * √2) : ℝ) : ℂ)) ∧
      (∀ U : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ, Uᴴ * U = 1 → (U * D * Uᴴ).trace = 1 ∧ (U * D * Uᴴ).PosSemidef ∧
        (Matrix.of fun i j : Fin 3 × Fin 3 => (U * D * Uᴴ) (j.1,i.2) (i.1,j.2)).PosSemidef) ∧
      ((∀ M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ, M.PosSemidef →
        (Matrix.of fun i j : Fin 2 × Fin 3 => M (j.1,i.2) (i.1,j.2)).PosSemidef →
        ∀ C : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ → Prop,
          (∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ),
            A.PosSemidef → B.PosSemidef → C (A ⊗ₖ B)) →
          (∀ A B, C A → C B → C (A + B)) →
          (∀ (r : ℝ) A, 0 ≤ r → C A → C (r • A)) → C M) →
        ∀ U : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ, Uᴴ * U = 1 →
        ∀ C : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ → Prop,
          (∀ A B : Matrix (Fin 3) (Fin 3) ℂ, A.PosSemidef → B.PosSemidef → C (A ⊗ₖ B)) →
          (∀ A B, C A → C B → C (A + B)) →
          (∀ (r : ℝ) A, 0 ≤ r → C A → C (r • A)) → C (U * D * Uᴴ)) := by
  refine ⟨zetaSpectrum, spectrum_eq, orbit_ppt, ?_⟩
  intro ppt23 U hu
  have hs : SmallPPT (Fin 3) := fun M h => (cone_iff M).mpr (ppt23 M h.1 h.2)
  exact (cone_iff _).mp (orbit_sep hs U hu)

end Zeta2

#print axioms Zeta2.zeta_two_spectrum


/- Module AbsoluteTheorems -/




namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

/-- The uniform separability interval for every rank-two qutrit projection. -/
theorem zeta_two_exact (t : ℝ) (ht : 0 ≤ t) :
    (∀ P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      P.IsHermitian → P * P = P → P.rank = 2 →
      ∀ C : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ → Prop,
        (∀ A B : Matrix (Fin 3) (Fin 3) ℂ, A.PosSemidef → B.PosSemidef → C (A ⊗ₖ B)) →
        (∀ A B, C A → C B → C (A + B)) →
        (∀ (r : ℝ) A, 0 ≤ r → C A → C (r • A)) → C (1 + t • P)) ↔ t ≤ √2 :=
  zeta_two ppt23_complete t ht

/-- The normalized endpoint spectrum is absolutely separable. -/
theorem zeta_two_absolute :
    ∃ D : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      D = Matrix.diagonal (fun i : Fin 3 × Fin 3 =>
        if i = (0,0) ∨ i = (0,1) then (((1 + √2) / (9 + 2 * √2) : ℝ) : ℂ)
        else ((1 / (9 + 2 * √2) : ℝ) : ℂ)) ∧
      ∀ U : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ, Uᴴ * U = 1 →
        (U * D * Uᴴ).trace = 1 ∧ (U * D * Uᴴ).PosSemidef ∧
        (Matrix.of fun i j : Fin 3 × Fin 3 => (U * D * Uᴴ) (j.1,i.2) (i.1,j.2)).PosSemidef ∧
        ∀ C : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ → Prop,
          (∀ A B : Matrix (Fin 3) (Fin 3) ℂ, A.PosSemidef → B.PosSemidef → C (A ⊗ₖ B)) →
          (∀ A B, C A → C B → C (A + B)) →
          (∀ (r : ℝ) A, 0 ≤ r → C A → C (r • A)) → C (U * D * Uᴴ) := by
  obtain ⟨D,hd,hp,hs⟩ := zeta_two_spectrum
  refine ⟨D,hd,?_⟩
  intro U hu
  obtain ⟨ht,h₁,h₂⟩ := hp U hu
  exact ⟨ht,h₁,h₂,hs ppt23_complete U hu⟩

end Zeta2

#print axioms Zeta2.zeta_two_exact
#print axioms Zeta2.zeta_two_absolute


/- Module CertificateTheorems -/


open Matrix
open scoped ComplexOrder Real Kronecker
namespace Zeta2

/-- A four-piece certificate at every point of the sharp interval.
All matrices, embeddings and transpose conventions are explicit. -/
theorem zeta_two_decomposition (t : ℝ) (ht : 0 ≤ t) (hT : t ≤ √2)
    (P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hh : P.IsHermitian) (hp : P * P = P) (hr : P.rank = 2) :
    ∃ (U : Matrix (Fin 3) (Fin 3) ℂ) (J : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 2) ℂ)
      (A B C : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) (D : Matrix (Fin 3) (Fin 3) ℂ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ a b i j, J a b i j = if i = (if j = 0 then a else b) then 1 else 0) ∧
      (∀ L, L = A ∨ L = B ∨ L = C → L.PosSemidef ∧
        (Matrix.of fun i j : Fin 2 × Fin 3 => L (j.1,i.2) (i.1,j.2)).PosSemidef) ∧
      D.PosSemidef ∧
      (U ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) * (1 + t • P) * (U ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ =
        (J 0 1 ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) * A * (J 0 1 ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ +
        (J 0 2 ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) * B * (J 0 2 ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ +
        (J 1 2 ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) * C * (J 1 2 ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ +
        (Matrix.of fun i j : Fin 3 => if i = 2 ∧ j = 2 then (1 : ℂ) else 0) ⊗ₖ D := by
  obtain ⟨U, hu, hu', A, B, C, D, ha, hb, hc, hd, he⟩ :=
    (uniform_certificate t ht).mpr hT P hh hp hr
  refine ⟨U, edgeMap, A, B, C, D, hu, hu', fun _ _ _ _ => rfl, ?_, hd, ?_⟩
  · intro L hL
    rcases hL with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  · have e : (Matrix.of fun i j : Fin 3 => if i = 2 ∧ j = 2 then (1 : ℂ) else 0) =
        ket (fun i : Fin 3 => if i = 2 then 1 else 0) := by
      ext i j
      by_cases hi : i = 2 <;> by_cases hj : j = 2 <;> simp [hi, hj, ket, Matrix.vecMulVec]
    rw [e]
    exact he

end Zeta2

#print axioms Zeta2.zeta_two_decomposition


/- Module ZetaInteger -/



/-! Executable exact arithmetic in Z[sqrt 2]. No quotient or square
root is evaluated by the checker. The interpretation is used in proofs. -/
namespace Zeta2
open scoped Real

structure Surd where
  a : ℤ
  b : ℤ

def whole (n : ℤ) : Surd := ⟨n,0⟩
def radical : Surd := ⟨0,1⟩

instance : Add Surd := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Sub Surd := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul Surd := ⟨fun x y =>
  ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩

noncomputable def value (x : Surd) : ℝ := x.a + x.b * √2

def nonnegative (x : Surd) : Bool :=
  if 0 ≤ x.b then decide (0 ≤ x.a ∨ x.a ^ 2 ≤ 2 * x.b ^ 2)
  else decide (0 ≤ x.a ∧ 2 * x.b ^ 2 ≤ x.a ^ 2)

def leQ (x y : Surd) : Bool := nonnegative (y - x)
def ltQ (x y : Surd) : Bool := !(leQ y x)
def lower (x y : Surd) : Surd := if leQ x y then x else y
def upper (x y : Surd) : Surd := if leQ x y then y else x

theorem value_whole (n : ℤ) : value (whole n) = (n : ℝ) := by simp [value, whole]

theorem value_radical : value radical = √2 := by simp [value, radical]

theorem value_add (x y : Surd) : value (x + y) = value x + value y := by
  change (((x.a + y.a : ℤ) : ℝ) + ((x.b + y.b : ℤ) : ℝ) * √2) = _
  unfold value
  push_cast
  ring

theorem value_sub (x y : Surd) : value (x - y) = value x - value y := by
  change (((x.a - y.a : ℤ) : ℝ) + ((x.b - y.b : ℤ) : ℝ) * √2) = _
  unfold value
  push_cast
  ring

theorem value_mul (x y : Surd) : value (x * y) = value x * value y := by
  change (((x.a * y.a + 2 * x.b * y.b : ℤ) : ℝ) +
    ((x.a * y.b + x.b * y.a : ℤ) : ℝ) * √2) = _
  unfold value
  push_cast
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linear_combination -(x.b : ℝ) * (y.b : ℝ) * h

theorem sign_positive_side {a b : ℝ} (hb : 0 ≤ b) :
    (0 ≤ a ∨ a ^ 2 ≤ 2 * b ^ 2) ↔ 0 ≤ a + b * √2 := by
  have h := mul_nonneg hb (Real.sqrt_nonneg 2)
  by_cases ha : 0 ≤ a
  · exact iff_of_true (.inl ha) (add_nonneg ha h)
  have hh := sq_le_sq₀ (neg_nonneg.mpr (le_of_not_ge ha)) h
  rw [neg_sq, mul_pow, Real.sq_sqrt (by norm_num), mul_comm (b ^ 2)] at hh
  rw [or_iff_right ha, hh]
  constructor <;> intro h' <;> linarith

theorem sign_negative_side {a b : ℝ} (hb : b ≤ 0) :
    (0 ≤ a ∧ 2 * b ^ 2 ≤ a ^ 2) ↔ 0 ≤ a + b * √2 := by
  have h := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hb (Real.sqrt_nonneg 2))
  have eq : 0 ≤ a + b * √2 ↔ -(b * √2) ≤ a := by constructor <;> intro h' <;> linarith
  rw [eq]
  by_cases ha : 0 ≤ a
  · have hh := sq_le_sq₀ h ha
    rw [neg_sq, mul_pow, Real.sq_sqrt (by norm_num), mul_comm (b ^ 2)] at hh
    simpa only [ha, true_and] using hh
  · exact iff_of_false (fun v => ha v.1) (fun v => ha (h.trans v))

theorem sign_spec (x : Surd) : nonnegative x = true ↔ 0 ≤ value x := by
  unfold nonnegative value
  split
  · next h =>
    rw [decide_eq_true_eq, ← sign_positive_side (by exact_mod_cast h : 0 ≤ (x.b : ℝ))]
    norm_cast
  · next h =>
    rw [decide_eq_true_eq, ← sign_negative_side
      (by exact_mod_cast le_of_not_ge h : (x.b : ℝ) ≤ 0)]
    norm_cast

theorem leQ_spec (x y : Surd) : leQ x y = true ↔ value x ≤ value y := by
  rw [leQ, sign_spec, value_sub, sub_nonneg]

theorem ltQ_spec (x y : Surd) : ltQ x y = true ↔ value x < value y := by
  rw [← not_le, ← leQ_spec]
  unfold ltQ
  cases leQ y x <;> decide

theorem value_lower (x y : Surd) : value (lower x y) = min (value x) (value y) := by
  unfold lower
  simp only [leQ_spec]
  split
  · next h => exact (min_eq_left h).symm
  · next h => exact (min_eq_right (le_of_not_ge h)).symm

theorem value_upper (x y : Surd) : value (upper x y) = max (value x) (value y) := by
  unfold upper
  simp only [leQ_spec]
  split
  · next h => exact (max_eq_right h).symm
  · next h => exact (max_eq_left (le_of_not_ge h)).symm

end Zeta2

#print axioms Zeta2.value_whole
#print axioms Zeta2.value_radical
#print axioms Zeta2.value_add
#print axioms Zeta2.value_sub
#print axioms Zeta2.value_mul
#print axioms Zeta2.sign_positive_side
#print axioms Zeta2.sign_negative_side
#print axioms Zeta2.sign_spec
#print axioms Zeta2.leQ_spec
#print axioms Zeta2.ltQ_spec
#print axioms Zeta2.value_lower
#print axioms Zeta2.value_upper


/- Module ZetaClip -/


/-! Universal leaf bounds reduced to a single clipped quadratic minimum,
two endpoint inequalities and constant tests, in both directions. -/
namespace Zeta2
open scoped Real

noncomputable def vertex (a b u : ℝ) : ℝ := min b (max a ((√2 - u) / 2))

noncomputable def gap (x u : ℝ) : ℝ := (1 + x) * u - x * (√2 - x)

theorem vertex_inside {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    a ≤ vertex a b u ∧ vertex a b u ≤ b :=
  ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩

theorem vertex_min {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) (u : ℝ) :
    gap (vertex a b u) u ≤ gap x u := by
  have h (y : ℝ) : gap x u - gap y u = (x - y) * (x + y + u - √2) := by
    unfold gap
    ring
  apply sub_nonneg.mp
  rw [h, vertex]
  rcases le_total ((√2 - u) / 2) a with h₁ | h₁
  · rw [max_eq_left h₁, min_eq_right (ha.trans hb)]
    exact mul_nonneg (sub_nonneg.mpr ha) (by linarith only [h₁, ha])
  rw [max_eq_right h₁]
  rcases le_total b ((√2 - u) / 2) with h₂ | h₂
  · rw [min_eq_left h₂]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hb) (by linarith only [h₂, hb])
  rw [min_eq_right h₂, show x + (√2 - u) / 2 + u - √2 = x - (√2 - u) / 2 by ring, ← sq]
  exact sq_nonneg _

theorem gap_bound {x u : ℝ} (hx : 0 ≤ x) :
    0 ≤ gap x u ↔ x * (√2 - x) / (1 + x) ≤ u := by
  rw [gap, sub_nonneg, div_le_iff₀ (show 0 < 1 + x by linarith), mul_comm u]

def EndTests (a b l u : ℝ) : Prop :=
  0 ≤ l ∧ l < 1 ∧ 0 ≤ u ∧ u ≤ 1 / 2 ∧ 0 ≤ gap (vertex a b u) u ∧
  1 / 2 ≤ (1 - u) * (1 - (1 - l) * u) ∧ l / (1 - l) ≤ 1 - (1 + b) / 2 ∧
  l ≤ (2 - √2) / 4 ∧ l * (√2 - a) ≤ √2 / 4 * a

theorem end_tests_iff {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (l u : ℝ) :
    EndTests a b l u ↔ ∀ x : ℝ, a ≤ x → x ≤ b → Leaf √2 x l u := by
  constructor
  · rintro ⟨hl, hl', hu, hu', hg, hd, hs, hm, hv⟩ x hx hx'
    refine ⟨hl, hl', hu, hu', (gap_bound (ha.trans hx)).mp
      (hg.trans (vertex_min hx hx' u)), hd, ?_, hm, ?_⟩
    · linarith only [hs, hx']
    · calc
        l * (√2 - x) ≤ l * (√2 - a) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left hx _) hl
        _ ≤ √2 / 4 * a := hv
        _ ≤ √2 / 4 * x := mul_le_mul_of_nonneg_left hx (by positivity)
  · intro h
    have left := h a le_rfl hab
    have right := h b hab le_rfl
    obtain ⟨hl, hr⟩ := vertex_inside hab u
    exact ⟨left.lo, left.hi, left.lower, left.upper,
      (gap_bound (ha.trans hl)).mpr (h _ hl hr).bound, left.det,
      right.schur, left.mass, left.bonus⟩

end Zeta2

#print axioms Zeta2.vertex_inside
#print axioms Zeta2.vertex_min
#print axioms Zeta2.gap_bound
#print axioms Zeta2.end_tests_iff


/- Module ZetaDenominator -/


/-! Clearing all denominators in the leaf tests. Coordinates A and B
represent twice the endpoints, L is eight times the adjustment, and N/D
is the upper bound. D is positive, and L is strictly less than eight. -/
namespace Zeta2
open scoped Real

theorem positive_factor {a b r s d : ℝ} (hd : 0 < d) (h : b - a = d * (s - r)) :
    a ≤ b ↔ r ≤ s := by
  constructor
  · intro e
    have hh := sub_nonneg.mpr e
    rw [h] at hh
    exact sub_nonneg.mp (le_of_mul_le_mul_left (by rw [mul_zero]; exact hh) hd)
  · intro e
    apply sub_nonneg.mp
    rw [h]
    exact mul_nonneg hd.le (sub_nonneg.mpr e)

theorem times_max {d : ℝ} (hd : 0 ≤ d) (a b : ℝ) :
    max (d * a) (d * b) = d * max a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right (mul_le_mul_of_nonneg_left h hd), max_eq_right h]
  · rw [max_eq_left (mul_le_mul_of_nonneg_left h hd), max_eq_left h]

theorem times_min {d : ℝ} (hd : 0 ≤ d) (a b : ℝ) :
    min (d * a) (d * b) = d * min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left (mul_le_mul_of_nonneg_left h hd), min_eq_left h]
  · rw [min_eq_right (mul_le_mul_of_nonneg_left h hd), min_eq_right h]

noncomputable def scaledPoint (A B N D : ℝ) : ℝ :=
  min (B * D) (max (A * D) (√2 * D - N))

theorem scaled_point (A B N : ℝ) {D : ℝ} (hd : 0 < D) :
    scaledPoint A B N D = 2 * D * vertex (A / 2) (B / 2) (N / D) := by
  have h : 0 ≤ 2 * D := by positivity
  rw [scaledPoint, vertex, ← times_min h, ← times_max h]
  rw [show 2 * D * (B / 2) = B * D by ring, show 2 * D * (A / 2) = A * D by ring]
  have e : 2 * D * ((√2 - N / D) / 2) = √2 * D - N := by field_simp
  rw [e]

theorem scaled_gap (A B N : ℝ) {D : ℝ} (hd : 0 < D) :
    let X := scaledPoint A B N D
    X * (2 * D * √2 - X) ≤ (2 * D + X) * (2 * N) ↔
      0 ≤ gap (vertex (A / 2) (B / 2) (N / D)) (N / D) := by
  dsimp only
  rw [scaled_point A B N hd]
  apply positive_factor (d := 4 * D ^ 2) (by positivity)
  unfold gap
  field_simp
  ring

theorem scaled_det (L N : ℝ) {D : ℝ} (hd : 0 < D) :
    4 * D * D ≤ (D - N) * (8 * D - (8 - L) * N) ↔
      1 / 2 ≤ (1 - N / D) * (1 - (1 - L / 8) * (N / D)) := by
  apply positive_factor (d := 8 * D ^ 2) (by positivity)
  field_simp
  ring

theorem scaled_schur (B : ℝ) {L : ℝ} (hl : L < 8) :
    4 * L ≤ (8 - L) * (2 - B) ↔ L / 8 / (1 - L / 8) ≤ 1 - (1 + B / 2) / 2 := by
  have h := sub_pos.mpr hl
  rw [show 1 - L / 8 = (8 - L) / 8 by ring]
  apply positive_factor (d := 4 * (8 - L)) (by positivity)
  field_simp
  ring

def Cleared (A B L N D : ℝ) : Prop :=
  let X := scaledPoint A B N D
  0 ≤ N ∧ 2 * N ≤ D ∧ X * (2 * D * √2 - X) ≤ (2 * D + X) * (2 * N) ∧
  4 * D * D ≤ (D - N) * (8 * D - (8 - L) * N) ∧
  4 * L ≤ (8 - L) * (2 - B) ∧ L ≤ 2 * (2 - √2) ∧ L * (2 * √2 - A) ≤ 2 * √2 * A

theorem cleared_iff (A B N : ℝ) {D L : ℝ} (hd : 0 < D) (hl : 0 ≤ L) (hl8 : L < 8) :
    Cleared A B L N D ↔ EndTests (A / 2) (B / 2) (L / 8) (N / D) := by
  have lo : (0 : ℝ) ≤ L / 8 := by positivity
  have hi : L / 8 < 1 := by linarith
  have hn : 0 ≤ N ↔ 0 ≤ N / D := by rw [le_div_iff₀ hd, zero_mul]
  have hd' : 2 * N ≤ D ↔ N / D ≤ 1 / 2 := by rw [div_le_iff₀ hd]; constructor <;> intro v <;> linarith
  have hm : L ≤ 2 * (2 - √2) ↔ L / 8 ≤ (2 - √2) / 4 := by
    apply positive_factor (d := 8) (by norm_num)
    ring
  have hb : L * (2 * √2 - A) ≤ 2 * √2 * A ↔ L / 8 * (√2 - A / 2) ≤ √2 / 4 * (A / 2) := by
    apply positive_factor (d := 16) (by norm_num)
    ring
  have hgap := scaled_gap A B N hd
  dsimp only at hgap
  unfold Cleared EndTests
  dsimp only
  rw [hn, hd', hgap, scaled_det L N hd, scaled_schur B hl8, hm, hb,
    and_iff_right lo, and_iff_right hi]

end Zeta2

#print axioms Zeta2.positive_factor
#print axioms Zeta2.times_max
#print axioms Zeta2.times_min
#print axioms Zeta2.scaled_point
#print axioms Zeta2.scaled_gap
#print axioms Zeta2.scaled_det
#print axioms Zeta2.scaled_schur
#print axioms Zeta2.cleared_iff


/- Module ZetaBoolean -/



/-! Only integer operations appear in the executable part of these tests.
The proof unfolds them to the seven inequalities after clearing denominators. -/
namespace Zeta2
open scoped Real

def testNumbers (A B L N D : Surd) : Bool :=
  let X := lower (B * D) (upper (A * D) (radical * D - N))
  leQ (whole 0) N &&
  leQ (whole 2 * N) D &&
  leQ (X * (whole 2 * D * radical - X)) ((whole 2 * D + X) * (whole 2 * N)) &&
  leQ (whole 4 * D * D) ((D - N) * (whole 8 * D - (whole 8 - L) * N)) &&
  leQ (whole 4 * L) ((whole 8 - L) * (whole 2 - B)) &&
  leQ L (whole 2 * (whole 2 - radical)) &&
  leQ (L * (whole 2 * radical - A)) (whole 2 * radical * A)

def testLeaf (A B : Surd) (l m n d : ℕ) : Bool :=
  leQ (whole 0) A && ltQ A B && leQ B (whole 2) &&
  decide (l < 8 ∧ |signed m| ≤ 16 ∧ |signed n| ≤ 16 ∧ 0 < d ∧ d ≤ 16) &&
  testNumbers A B (whole l) ⟨signed m, signed n⟩ (whole d)

theorem numbers_iff (A B L N D : Surd) :
    testNumbers A B L N D = true ↔ Cleared (value A) (value B) (value L) (value N) (value D) := by
  simp only [testNumbers, Bool.and_eq_true, leQ_spec, value_whole, value_lower, value_upper,
    value_add, value_mul, value_sub, value_radical, Cleared, scaledPoint, and_assoc,
    Int.cast_zero, Int.cast_ofNat]

theorem half_lt (A B : Surd) :
    ltQ A B = true ↔ value A / 2 < value B / 2 := by
  rw [ltQ_spec, div_lt_div_iff_of_pos_right (show (0 : ℝ) < 2 by norm_num)]

theorem leaf_test_iff (A B : Surd) (l m n d : ℕ) :
    testLeaf A B l m n d = true ↔
      Valid √2 (value A / 2) (value B / 2) (.leaf l m n d) := by
  have lo : leQ (whole 0) A = true ↔ 0 ≤ value A / 2 := by
    rw [leQ_spec, value_whole, Int.cast_zero]
    constructor <;> intro h <;> linarith
  have hi : leQ B (whole 2) = true ↔ value B / 2 ≤ 1 := by
    rw [leQ_spec, value_whole]
    norm_num
    constructor <;> intro h <;> linarith
  have params (ha : 0 ≤ value A / 2) (hab : value A / 2 < value B / 2)
      (hl : l < 8) (hd : 0 < d) :
      testNumbers A B (whole l) ⟨signed m, signed n⟩ (whole d) = true ↔
        ∀ x : ℝ, value A / 2 ≤ x → x ≤ value B / 2 →
          Leaf √2 x ((l : ℝ) / 8) (((signed m : ℝ) + (signed n : ℝ) * √2) / d) := by
    rw [numbers_iff, value_whole, value_whole, Int.cast_natCast, Int.cast_natCast,
      cleared_iff _ _ _ (by exact_mod_cast hd) (by positivity) (by exact_mod_cast hl),
      end_tests_iff ha hab.le]
    rfl
  simp only [testLeaf, Bool.and_eq_true, lo, half_lt, hi, decide_eq_true_eq, Valid, and_assoc]
  constructor
  · rintro ⟨ha, hab, hb, hl, hm, hn, hd, hd', he⟩
    exact ⟨ha, hab, hb, hl, hm, hn, hd, hd', (params ha hab hl hd).mp he⟩
  · rintro ⟨ha, hab, hb, hl, hm, hn, hd, hd', he⟩
    exact ⟨ha, hab, hb, hl, hm, hn, hd, hd', (params ha hab hl hd).mpr he⟩

end Zeta2

#print axioms Zeta2.numbers_iff
#print axioms Zeta2.half_lt
#print axioms Zeta2.leaf_test_iff


/- Module ZetaTreeCheck -/


/-! A decision procedure for semantic validity at the positive endpoint.
The raw parser and the semantic check remain separate operations. -/
namespace Zeta2
open scoped Real

def twiceCut : ℕ → Surd
  | 1 => whole 2 * (radical - whole 1)
  | 2 => radical
  | 3 => whole 2
  | _ => whole 0

def testTree (A B : Surd) : Node → Bool
  | .direct => leQ (whole 2) A && ltQ A B && leQ B (whole 2 * radical)
  | .leaf l m n d => testLeaf A B l m n d
  | .split i p q =>
    decide (0 < i ∧ i < 4) && ltQ A (twiceCut i) && ltQ (twiceCut i) B &&
      testTree A (twiceCut i) p && testTree (twiceCut i) B q

def verifyBytes (bs : List ℕ) : Bool :=
  match decode bs with
  | none => false
  | some p => testTree (whole 0) (whole 2 * radical) p

theorem twice_cut (i : ℕ) : value (twiceCut i) / 2 = cut √2 i := by
  match i with
  | _ + 4 =>
    change value (whole 0) / 2 = 0
    norm_num [value_whole]
  | 0 | 1 | 2 | 3 =>
    norm_num [twiceCut, cut, value_whole, value_radical, value_mul, value_sub]

theorem test_tree_iff (A B : Surd) (p : Node) :
    testTree A B p = true ↔ Valid √2 (value A / 2) (value B / 2) p := by
  induction p generalizing A B with
  | direct =>
    simp only [testTree, Valid, Bool.and_eq_true, and_assoc, half_lt, leQ_spec,
      value_whole, value_mul, value_radical, Int.cast_ofNat]
    constructor
    · rintro ⟨ha, hab, hb⟩
      exact ⟨by linarith, hab, by linarith⟩
    · rintro ⟨ha, hab, hb⟩
      exact ⟨by linarith, hab, by linarith⟩
  | leaf l m n d => exact leaf_test_iff A B l m n d
  | split i p q hp hq =>
    simp only [testTree, Valid, Bool.and_eq_true, decide_eq_true_eq, half_lt, hp, hq,
      twice_cut, and_assoc]

theorem verify_iff (bs : List ℕ) :
    verifyBytes bs = true ↔ ∃ p, decode bs = some p ∧ Valid √2 0 √2 p := by
  unfold verifyBytes
  cases h : decode bs with
  | none => simp
  | some p =>
    rw [test_tree_iff, value_mul, value_whole, value_whole, value_radical]
    norm_num

theorem execute_certificate : verifyBytes rawBytes = true := by rfl

theorem verify_cover {bs : List ℕ} (hs : verifyBytes bs = true) :
    ∃ p, decode bs = some p ∧ ∀ x : ℝ, 0 ≤ x → x ≤ √2 →
      (x ≤ 1 ∧ Regular √2 x (choose √2 x p)) ∨ (1 ≤ x ∧ choose √2 x p = 0) := by
  obtain ⟨p, hp, hv⟩ := (verify_iff bs).mp hs
  exact ⟨p, hp, fun _ ha hb => cover hv ha hb⟩

end Zeta2

#print axioms Zeta2.twice_cut
#print axioms Zeta2.test_tree_iff
#print axioms Zeta2.verify_iff
#print axioms Zeta2.execute_certificate
#print axioms Zeta2.verify_cover


/- Module CheckerTheorems -/


/-! Positive and negative controls computed by kernel reduction. The
second positive tree has the same ordered leaves and a different root. -/
namespace Zeta2
open scoped Real

def alternativePlan : Node := .split 3 (.split 2 (.split 1 outer middle) outer) .direct

def alternativeBytes : List ℕ := magic ++ encode alternativePlan

def varyMiddle (l m n d : ℕ) : List ℕ :=
  magic ++ encode (.split 2 (.split 1 outer (.leaf l m n d)) (.split 3 outer .direct))

theorem checker_plan : Valid √2 0 √2 plan := by
  obtain ⟨p, h, hv⟩ := (verify_iff rawBytes).mp execute_certificate
  rw [parse_bytes] at h
  cases h
  exact hv

theorem alternative_plan :
    alternativeBytes ≠ rawBytes ∧ decode alternativeBytes = some alternativePlan ∧
      verifyBytes alternativeBytes = true ∧ Valid √2 0 √2 alternativePlan := by
  have he : decode alternativeBytes = some alternativePlan := by rfl
  have hp : verifyBytes alternativeBytes = true := by rfl
  refine ⟨by decide, he, hp, ?_⟩
  obtain ⟨p, h, hv⟩ := (verify_iff alternativeBytes).mp hp
  rw [he] at h
  cases h
  exact hv

theorem invalid_middle_controls :
    verifyBytes (varyMiddle 0 4 0 13) = false ∧
    verifyBytes (varyMiddle 2 4 0 13) = false ∧
    verifyBytes (varyMiddle 1 3 0 10) = false ∧
    verifyBytes (varyMiddle 1 4 0 0) = false ∧
    verifyBytes (varyMiddle 1 4 0 256) = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem invalid_structure_controls :
    verifyBytes (rawBytes.take 26) = false ∧ verifyBytes (rawBytes ++ [0]) = false ∧
    verifyBytes (magic ++ encode (.split 1 .direct .direct)) = false ∧
    verifyBytes (magic ++ encode (.split 4 outer .direct)) = false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem checked_cover (x : ℝ) (ha : 0 ≤ x) (hb : x ≤ √2) :
    let l : ℝ := if √2 - 1 ≤ x ∧ x ≤ √2 / 2 then 1 / 8 else 0
    (x ≤ 1 ∧ Regular √2 x l) ∨ (1 ≤ x ∧ l = 0) := by
  obtain ⟨p, h, hv⟩ := verify_cover execute_certificate
  rw [parse_bytes] at h
  cases h
  simpa only [choose_plan] using hv x ha hb

end Zeta2

#print axioms Zeta2.checker_plan
#print axioms Zeta2.alternative_plan
#print axioms Zeta2.invalid_middle_controls
#print axioms Zeta2.invalid_structure_controls
#print axioms Zeta2.checked_cover


/- Module ThresholdValue -/


namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

/-- The supremum of uniform nonnegative separability parameters is attained. -/
theorem zeta_two_threshold :
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧
      ∀ P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
        P.IsHermitian → P * P = P → P.rank = 2 →
        ∀ C : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ → Prop,
          (∀ A B : Matrix (Fin 3) (Fin 3) ℂ, A.PosSemidef → B.PosSemidef → C (A ⊗ₖ B)) →
          (∀ A B, C A → C B → C (A + B)) →
          (∀ (r : ℝ) A, 0 ≤ r → C A → C (r • A)) → C (1 + t • P)}
    IsGreatest S (√2) ∧ sSup S = √2 := by
  intro S
  have h : IsGreatest S (√2) := by
    constructor
    · have ht : 0 ≤ √2 := Real.sqrt_nonneg _
      exact ⟨ht, (zeta_two_exact _ ht).mpr le_rfl⟩
    · rintro t ⟨ht,hp⟩
      exact (zeta_two_exact t ht).mp hp
  exact ⟨h, h.csSup_eq⟩

end Zeta2

#print axioms Zeta2.zeta_two_threshold


/- Module ZetaKnots -/


/-! Every legal path follows the same three comparisons. This also
specifies how shared endpoints are assigned at every valid split. -/
namespace Zeta2
open scoped Real

theorem choose_cell {t a b x y : ℝ} {p : Node} (hv : Valid t a b p)
    (h₁ : x < t - 1 ↔ y < t - 1) (h₂ : x ≤ t / 2 ↔ y ≤ t / 2)
    (h₃ : x ≤ 1 ↔ y ≤ 1) : choose t x p = choose t y p := by
  induction p generalizing a b with
  | direct => rfl
  | leaf => rfl
  | split i p q hp hq =>
    rw [Valid] at hv
    obtain ⟨h, h', _, _, u, v⟩ := hv
    have split_le (u v : ℝ) : (u < v ∨ u = v) ↔ u ≤ v :=
      ⟨fun a => a.elim le_of_lt le_of_eq, lt_or_eq_of_le⟩
    have e : (x < cut t i ∨ x = cut t i ∧ i ≠ 1) ↔
        (y < cut t i ∨ y = cut t i ∧ i ≠ 1) := by
      rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
      · simpa [cut] using h₁
      · simpa [cut, split_le] using h₂
      · simpa [cut, split_le] using h₃
    simp only [choose, e, hp u, hq v]

theorem choose_eighths (t x : ℝ) (p : Node) : ∃ n : ℕ, choose t x p = (n : ℝ) / 8 := by
  induction p with
  | direct => exact ⟨0, by simp [choose]⟩
  | leaf l m n d => exact ⟨l, rfl⟩
  | split i p q hp hq =>
    rw [choose]
    split
    · exact hp
    · exact hq

theorem choose_at_zero {t : ℝ} {p : Node} (ht : 0 < t) (hv : Valid t 0 t p) :
    choose t 0 p = 0 := by
  rcases cover hv le_rfl ht.le with ⟨_, h⟩ | ⟨h, _⟩
  · have b := h.bonus
    rw [sub_zero, mul_zero] at b
    exact le_antisymm (nonpos_of_mul_nonpos_left b ht) h.lo
  · norm_num at h

theorem choose_at_one {t : ℝ} {p : Node} (ht : 1 ≤ t) (hv : Valid t 0 t p) :
    choose t 1 p = 0 := by
  rcases cover hv zero_le_one ht with ⟨_, h⟩ | ⟨_, h⟩
  · have e := (div_le_iff₀ (sub_pos.mpr h.hi)).mp h.schur
    norm_num at e
    exact le_antisymm e h.lo
  · exact h

theorem choose_at_half {t : ℝ} {p : Node} (ht : 0 < t) (ht2 : t ^ 2 = 2)
    (hv : Valid t 0 t p) : choose t (1 / 2) p = 1 / 8 := by
  have ht' := (radical_range ht ht2).1
  rcases cover hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith) with ⟨_, h⟩ | ⟨h, _⟩
  · obtain ⟨n, en⟩ := choose_eighths t (1 / 2) p
    have low : n ≠ 0 := by
      intro hz
      have e := h.det
      rw [en, hz] at e
      norm_num at e
      nlinarith only [ht', ht2, e]
    have upper : (n : ℝ) < 2 := by linarith only [h.mass, ht', en]
    have small : n < 2 := by exact_mod_cast upper
    rw [en, show n = 1 by omega]
    norm_num
  · norm_num at h

end Zeta2

#print axioms Zeta2.choose_cell
#print axioms Zeta2.choose_eighths
#print axioms Zeta2.choose_at_zero
#print axioms Zeta2.choose_at_one
#print axioms Zeta2.choose_at_half


/- Module ZetaReadback -/


/-! A semantically valid tree consumes a previously available cut at
each split. The parser's depth budget is therefore complete. -/
namespace Zeta2
open scoped Real

noncomputable def mark (a b x : ℝ) : ℕ := if a < x ∧ x < b then 1 else 0

noncomputable def capacity (t a b : ℝ) : ℕ :=
  mark a b (cut t 1) + mark a b (cut t 2) + mark a b (cut t 3)

theorem mark_mono {a b c d : ℝ} (ha : a ≤ c) (hb : d ≤ b) (x : ℝ) :
    mark c d x ≤ mark a b x := by
  by_cases h : c < x ∧ x < d
  · rw [mark, if_pos h, mark, if_pos ⟨ha.trans_lt h.1, h.2.trans_le hb⟩]
  rw [mark, if_neg h]
  exact Nat.zero_le _

theorem consumes_cut {i : ℕ} {t a b c d : ℝ} (hi : 0 < i) (hi' : i < 4)
    (ha : a ≤ c) (hb : d ≤ b) (hl : a < cut t i) (hr : cut t i < b)
    (hg : cut t i ≤ c ∨ d ≤ cut t i) : capacity t c d < capacity t a b := by
  have hout : ¬(c < cut t i ∧ cut t i < d) := fun h =>
    hg.elim (not_le_of_gt h.1) (not_le_of_gt h.2)
  have he : mark c d (cut t i) < mark a b (cut t i) := by
    rw [mark, if_neg hout, mark, if_pos ⟨hl, hr⟩]
    decide
  have e₁ := mark_mono ha hb (cut t 1)
  have e₂ := mark_mono ha hb (cut t 2)
  have e₃ := mark_mono ha hb (cut t 3)
  unfold capacity
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> omega

theorem capacity_bound (t a b : ℝ) : capacity t a b < 4 := by
  have h (x : ℝ) : mark a b x ≤ 1 := by unfold mark; split <;> decide
  have h₁ := h (cut t 1)
  have h₂ := h (cut t 2)
  have h₃ := h (cut t 3)
  unfold capacity
  omega

theorem read_valid {p : Node} {t a b : ℝ} {n : ℕ} (hv : Valid t a b p)
    (hn : capacity t a b < n) (tail : List ℕ) :
    readNode n (encode p ++ tail) = some (p, tail) := by
  induction p generalizing a b n tail with
  | direct => cases n with
    | zero => omega
    | succ n => rfl
  | leaf l m r d => cases n with
    | zero => omega
    | succ n => rfl
  | split i p q hp hq =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Valid] at hv
      obtain ⟨h, h', hl, hr, u, v⟩ := hv
      have cl := consumes_cut h h' le_rfl hr.le hl hr (Or.inr le_rfl)
      have cr := consumes_cut h h' hl.le le_rfl hl hr (Or.inl le_rfl)
      have l := hp u (show capacity t a (cut t i) < n by omega) (encode q ++ tail)
      have r := hq v (show capacity t (cut t i) b < n by omega) tail
      simp [encode, List.append_assoc, readNode, l, r]

theorem decode_valid {p : Node} {t a b : ℝ} (hv : Valid t a b p)
    (hr : ∀ k ∈ magic ++ encode p, k < 256) :
    decode (magic ++ encode p) = some p := by
  have hall : (magic ++ encode p).all (fun k => decide (k < 256)) = true := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hr
  have htake : (magic ++ encode p).take 5 = magic := by rfl
  have hdrop : (magic ++ encode p).drop 5 = encode p := by rfl
  have hread := read_valid hv (capacity_bound t a b) []
  rw [List.append_nil] at hread
  simp only [decode, htake, hall, hdrop, hread]
  simp

theorem encoding_iff (bs : List ℕ) :
    verifyBytes bs = true ↔ (∀ k ∈ bs, k < 256) ∧
      ∃ p, bs = magic ++ encode p ∧ Valid √2 0 √2 p := by
  rw [verify_iff]
  constructor
  · rintro ⟨p, h, hv⟩
    refine ⟨?_, p, serialized h, hv⟩
    unfold decode at h
    split at h
    · contradiction
    · next g => simpa only [List.all_eq_true, decide_eq_true_eq] using
        not_not.mp (not_or.mp g).2
  · rintro ⟨h, p, rfl, hv⟩
    exact ⟨p, decode_valid hv h, hv⟩

end Zeta2

#print axioms Zeta2.mark_mono
#print axioms Zeta2.consumes_cut
#print axioms Zeta2.capacity_bound
#print axioms Zeta2.read_valid
#print axioms Zeta2.decode_valid
#print axioms Zeta2.encoding_iff


/- Module ZetaForced -/



/-! A rigidity result for the particular grid and eighths encoding.
Acceptance forces a single adjustment function on the entire interval. -/
namespace Zeta2
open scoped Real

theorem forced_adjustment {t x : ℝ} {p : Node} (ht : 0 < t) (ht2 : t ^ 2 = 2)
    (hv : Valid t 0 t p) (hx : 0 ≤ x) (hx' : x ≤ t) :
    choose t x p = if t - 1 ≤ x ∧ x ≤ t / 2 then 1 / 8 else 0 := by
  obtain ⟨u, v⟩ := radical_range ht ht2
  by_cases left : x < t - 1
  · rw [if_neg (fun h => not_le_of_gt left h.1)]
    have eq : choose t x p = choose t 0 p := choose_cell hv
      (iff_of_true left (by linarith)) (iff_of_true (by linarith) (by linarith))
      (iff_of_true (by linarith) (by norm_num))
    exact eq.trans (choose_at_zero ht hv)
  by_cases mid : x ≤ t / 2
  · rw [if_pos ⟨le_of_not_gt left, mid⟩]
    have eq : choose t x p = choose t (1 / 2) p := choose_cell hv
      (iff_of_false left (by linarith)) (iff_of_true mid (by linarith))
      (iff_of_true (by linarith) (by norm_num))
    exact eq.trans (choose_at_half ht ht2 hv)
  rw [if_neg (fun h => mid h.2)]
  by_cases right : x ≤ 1
  · have eq : choose t x p = choose t 1 p := choose_cell hv
      (iff_of_false left (by linarith)) (iff_of_false mid (by linarith))
      (iff_of_true right le_rfl)
    exact eq.trans (choose_at_one (by linarith) hv)
  exact ((cover hv hx hx').resolve_left (fun h => right h.1)).2

theorem accepted_adjustment {bs : List ℕ} (h : verifyBytes bs = true) :
    ∃ p, bs = magic ++ encode p ∧ decode bs = some p ∧ Valid √2 0 √2 p ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ √2 → choose √2 x p = choose √2 x plan := by
  obtain ⟨p, hp, hv⟩ := (verify_iff bs).mp h
  refine ⟨p, serialized hp, hp, hv, ?_⟩
  intro x hx hx'
  rw [choose_plan]
  exact forced_adjustment (Real.sqrt_pos.mpr (by norm_num))
    (Real.sq_sqrt (by norm_num)) hv hx hx'

theorem accepted_cover {bs : List ℕ} (h : verifyBytes bs = true) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ √2) :
    let l : ℝ := if √2 - 1 ≤ x ∧ x ≤ √2 / 2 then 1 / 8 else 0
    (x ≤ 1 ∧ Regular √2 x l) ∨ (1 ≤ x ∧ l = 0) := by
  obtain ⟨p, _, _, hv, he⟩ := accepted_adjustment h
  have hc := cover hv hx hx'
  rw [he x hx hx', choose_plan] at hc
  exact hc

end Zeta2

#print axioms Zeta2.forced_adjustment
#print axioms Zeta2.accepted_adjustment
#print axioms Zeta2.accepted_cover


/- Module ZetaCheckedCore -/



/-! Feed an arbitrary successful Boolean check into the allocation and
remainder arguments. No precomputed validity result for plan is used. -/
namespace Zeta2
open scoped Real

theorem checked_allocate {t x a : ℝ} {tree : Node}
    (ht : 0 < t) (ht2 : t ^ 2 = 2) (hv : Valid t 0 t tree)
    (hx : 0 < x) (hxt : x < t) (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) :
    ∃ k j g f : ℝ, Allocation t x a (choose t x tree) k j g f := by
  rcases cover hv hx.le hxt.le with ⟨hx1, hc⟩ | ⟨hx1, he⟩
  · rcases le_total ((1 + x) * a) 1 with h | h
    · exact proportional ht2 hx hxt hx1 ha h hc
    · exact capped ht2 hx hxt hx1 ha1 h hc
  · rw [he]
    exact direct ht ht2 hxt hx1 ha ha1

theorem checked_core {bs : List ℕ} (h : verifyBytes bs = true) :
    ∃ tree, decode bs = some tree ∧ ∀ d q r : ℝ, 0 < d → d < 1 → 0 ≤ r → r ≤ q → q + r = 1 - d →
      let t := √2
      let l := choose t (t * d) tree
      ∃ k j g f : ℝ,
        Allocation t (t * d) (q / (1 - d)) l k j g f ∧
        l = (if t - 1 ≤ t * d ∧ t * d ≤ t / 2 then 1 / 8 else 0) ∧
        k * g = 2 * d * q ∧ j * f = 2 * d * r ∧
        (0 < l → j ≤ 6 / 7 ∧ f ≤ t * r) ∧
        (∀ z : ℝ, 0 ≤ z → 1 - (1 - k) * z ≤ 1 ∧
          (1 - (1 - j) * z) * (1 + l / (1 - l) * z) ≤ 1) ∧
        ∀ p s e b y : ℝ, 0 ≤ p → 0 ≤ s → p + s = 1 → 0 ≤ e → e ^ 2 ≤ p * s →
          0 ≤ b → b ≤ s → -e ≤ y →
          (t / 4 ≤ e → 0 < l → ∃ m u v : ℝ, m * (1 - m) = e ^ 2 ∧
            0 ≤ u ∧ 0 ≤ v ∧ r * b ≤ u + v ∧ m * u + e * d / (1 - d) * v ≤ y + e) →
          0 ≤ (1 - g) * p + (1 - (1 - l) * f) * s - f * l * b + t * y := by
  obtain ⟨tree, hp, hv⟩ := (verify_iff bs).mp h
  refine ⟨tree, hp, ?_⟩
  intro d q r hd hd1 hr hqr hs t l
  have ht : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  have ht2 : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx := mul_pos ht hd
  have hxt := mul_lt_of_lt_one_right ht hd1
  obtain ⟨ha, ha1, hq, hr'⟩ := row_mass hd1 hr hqr hs
  obtain ⟨k, j, g, f, hc⟩ := checked_allocate ht ht2 hv hx hxt ha ha1
  have he : l = (if t - 1 ≤ t * d ∧ t * d ≤ t / 2 then 1 / 8 else 0) :=
    forced_adjustment ht ht2 hv hx.le hxt.le
  have hg : k * g = 2 * d * q := by
    rw [hc.charge1, row_weight ht2, mul_assoc (2 * d), hq]
  have hf : j * f = 2 * d * r := by
    rw [hc.charge2, row_weight ht2, mul_assoc (2 * d), hr']
  have hmod : 0 < l → j ≤ 6 / 7 ∧ f ≤ t * r := by
    intro hl
    have hmid : t - 1 ≤ t * d ∧ t * d ≤ t / 2 := by
      by_contra h'
      rw [he, if_neg h'] at hl
      exact lt_irrefl _ hl
    have hx1 := hmid.2.trans (knot_order ht ht2).2.2.1.le
    have hj : t * d ≤ j := (min_eq_right hx1).ge.trans hc.lower
    refine ⟨hc.upper.trans (middle_schur ht ht2 hmid.2).1, ?_⟩
    apply le_of_mul_le_mul_left _ hx
    calc
      t * d * f ≤ j * f := mul_le_mul_of_nonneg_right hj hc.f0
      _ = 2 * d * r := hf
      _ = t ^ 2 * d * r := by rw [ht2]
      _ = t * d * (t * r) := by ring
  refine ⟨k, j, g, f, hc, he, hg, hf, hmod, ?_, ?_⟩
  · intro z hz
    exact ⟨sub_le_self _ (mul_nonneg (sub_nonneg.mpr hc.cap) hz),
      schur_test hc.l0 hc.l1 hc.schur hz⟩
  · intro p s e b y hp' hs' hsum he' hgram hb hbs hy hgain
    exact remainder ht ht2 hd.le hd1 hc.g1 hc.f1 hc.f0 hc.det hc.l0 hc.mass hc.bonus
      (fun h' => (hmod h').2) hp' hs' hsum he' hgram hb hbs hy hgain

end Zeta2

#print axioms Zeta2.checked_allocate
#print axioms Zeta2.checked_core


/- Module ZetaChecks -/


/-! Non-vacuity and negative controls stated as theorems over the reals.
These are scalar inputs, without an assertion that every tuple is physical. -/
namespace Zeta2
open scoped Real

theorem middle_control {t : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2) :
    t - 1 < 1 / 2 ∧ 1 / 2 < t / 2 ∧
    (1 / 2) * (t - 1 / 2) / (1 + 1 / 2) = (2 * t - 1) / 6 ∧
    (2 - t) / 2 < (2 * t - 1) / 6 ∧
    (1 - (2 * t - 1) / 6) ^ 2 < 1 / 2 ∧
    1 / 2 < (1 - (2 * t - 1) / 6) * (1 - (1 - 1 / 8) * ((2 * t - 1) / 6)) := by
  obtain ⟨a, b⟩ := radical_range ht ht2
  have hx : (1 / 2 : ℝ) * (t - 1 / 2) / (1 + 1 / 2) = (2 * t - 1) / 6 := by ring
  have hu := middle_bound ht ht2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [hx] at hu
  have hh := det_transfer (by norm_num : (1 : ℝ) / 8 ≤ 1) (by norm_num) hu.le (by norm_num)
  exact ⟨by linarith, by linarith, hx, by linarith,
    by nlinarith only [ht2, a], by linarith only [hh, middle_det]⟩

theorem reject_lowered_bound {t : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2) :
    ¬ Valid t (t - 1) (t / 2) (.leaf 1 3 0 10) := by
  intro h
  rw [Valid] at h
  obtain ⟨_, _, _, _, _, _, _, _, hc⟩ := h
  obtain ⟨a, b, e, _⟩ := middle_control ht ht2
  have bad := (hc (1 / 2) a.le b.le).bound
  norm_num [signed] at bad
  linarith only [bad, e, (radical_range ht ht2).1]

theorem reject_no_adjustment (t : ℝ) :
    ¬ Valid t (t - 1) (t / 2) (.leaf 0 4 0 13) := by
  intro h
  rw [Valid] at h
  obtain ⟨_, ab, _, _, _, _, _, _, hc⟩ := h
  have bad := (hc (t - 1) le_rfl ab.le).det
  norm_num [signed] at bad

theorem reject_excess_adjustment {t : ℝ} (ht : 0 < t) (ht2 : t ^ 2 = 2) :
    ¬ Valid t (t - 1) (t / 2) (.leaf 2 4 0 13) := by
  intro h
  rw [Valid] at h
  obtain ⟨_, ab, _, _, _, _, _, _, hc⟩ := h
  have bad := (hc (t / 2) ab.le le_rfl).schur
  norm_num at bad
  linarith only [bad, (radical_range ht ht2).1]

theorem zero_row_tight :
    ∃ k j g f l : ℝ, k = 1 ∧ j = √2 / 2 ∧ g = 1 / 2 ∧ f = 0 ∧ l = 1 / 8 ∧
      (1 - g) * (1 - (1 - l) * f) = 1 / 2 := by
  have ht := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
  have ht2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h := (knot_order ht ht2).2.2.1
  obtain ⟨k, j, g, f, l, hj, hjk, hk, _, hke, htj, hts, hg, hf, hl, _⟩ :=
    endpoint_core (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have ek : k = 1 := hke.resolve_right (by intro a; linarith)
  have ej : j = √2 / 2 := by rcases hts with v | v <;> linarith
  rw [ek] at hg
  have eg : g = 1 / 2 := by linarith
  have ef : f = 0 := (mul_eq_zero.mp (show j * f = 0 by linarith)).resolve_left hj.ne'
  have mid : √2 - 1 ≤ √2 * (1 / 2) ∧ √2 * (1 / 2) ≤ √2 / 2 :=
    ⟨by linarith, by linarith⟩
  rw [if_pos mid] at hl
  exact ⟨k, j, g, f, l, ek, ej, eg, ef, hl, by rw [eg, ef]; norm_num⟩

theorem enhanced_test :
    ∃ k j g f l : ℝ,
      0 < j ∧ j ≤ k ∧ k ≤ 1 ∧ k * g = 1 / 4 ∧ j * f = 1 / 4 ∧
      l = 1 / 8 ∧ 0 < f * l * (1 / 2) ∧ √2 / 4 < 1 / 2 ∧
      0 ≤ (1 - g) * (1 / 2) + (1 - (1 - l) * f) * (1 / 2) -
        f * l * (1 / 2) + √2 * (-(7 / 16)) := by
  have ht := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
  have ht2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h := (knot_order ht ht2).2.2.1
  obtain ⟨k, j, g, f, l, hj, hjk, hk, _, _, _, _, hg, hf, hl, _, _, _, _, hf0,
      _, _, _, _, _, test⟩ :=
    endpoint_core (1 / 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have mid : √2 - 1 ≤ √2 * (1 / 2) ∧ √2 * (1 / 2) ≤ √2 / 2 :=
    ⟨by linarith, by linarith⟩
  rw [if_pos mid] at hl
  have fp : 0 < f := by
    apply lt_of_le_of_ne hf0
    intro e
    rw [← e] at hf
    norm_num at hf
  refine ⟨k, j, g, f, l, hj, hjk, hk, by linarith, by linarith, hl, ?_, by linarith, ?_⟩
  · rw [hl]
    positivity
  · apply test (1 / 2) (1 / 2) (1 / 2) (1 / 2) (-(7 / 16)) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
    intro _ _
    exact ⟨1 / 2, 1 / 16, 1 / 16, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩

end Zeta2

#print axioms Zeta2.middle_control
#print axioms Zeta2.reject_lowered_bound
#print axioms Zeta2.reject_no_adjustment
#print axioms Zeta2.reject_excess_adjustment
#print axioms Zeta2.zero_row_tight
#print axioms Zeta2.enhanced_test

example : Zeta2.rawBytes = [90, 50, 65, 49, 10, 83, 2, 83, 1, 76, 0, 2, 255, 2, 76, 1, 4, 0, 13, 83, 3, 76, 0, 2, 255, 2, 68] := by rfl
example : Zeta2.decode [90, 50, 65, 49, 10, 83, 2, 83, 1, 76, 0, 2, 255, 2, 76, 1, 4, 0, 13, 83, 3, 76, 0, 2, 255, 2, 68] = some Zeta2.plan := by rfl
example : Zeta2.verifyBytes [90, 50, 65, 49, 10, 83, 2, 83, 1, 76, 0, 2, 255, 2, 76, 1, 4, 0, 13, 83, 3, 76, 0, 2, 255, 2, 68] = true := by rfl


/- Module OrbitAtoms -/


/-! Separate corollary of the complete replay. Convert the predicate
description of the separable cone to a finite sum of pure products. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

def PurePair (A : H33) : Prop :=
  ∃ x y : Fin 3 → ℂ, star x ⬝ᵥ x = 1 ∧ star y ⬝ᵥ y = 1 ∧ A = ket x ⊗ₖ ket y

def FiniteMix (M : H33) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (P : Fin n → H33),
    (∀ i, 0 ≤ w i) ∧ (∀ i, PurePair (P i)) ∧ M = ∑ i, w i • P i

theorem pair_data {A : H33} (h : PurePair A) : A.IsHermitian ∧ A.trace = 1 := by
  obtain ⟨x,y,hx,hy,rfl⟩ := h
  refine ⟨((ket_pos x).kronecker (ket_pos y)).isHermitian, ?_⟩
  rw [Matrix.trace_kronecker, low_ket_tr, low_ket_tr, br, br, hx, hy, mul_one]

theorem mixed_weights {A : Sq (Fin 3)} (h : A.PosSemidef) :
    ∃ (u : Fin 3 → ℝ) (x : Fin 3 → Fin 3 → ℂ), (∀ i, 0 ≤ u i) ∧
      (∀ i, star (x i) ⬝ᵥ x i = 1) ∧
      (∀ i j, A i j = ∑ k, (u k : ℂ) * (x k i * star (x k j))) := by
  let H := h.isHermitian
  let U : Sq (Fin 3) := H.eigenvectorUnitary
  let u := H.eigenvalues
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self H.eigenvectorUnitary
  have hd : A = U * Matrix.diagonal (fun i => (u i : ℂ)) * Uᴴ := H.spectral_theorem
  refine ⟨u, fun k a => U a k, h.eigenvalues_nonneg, ?_, ?_⟩
  · intro i
    change (Uᴴ * U) i i = 1
    rw [hu, Matrix.one_apply_eq]
  · intro i j
    change A i j = ∑ k, (u k : ℂ) * (U i k * star (U j k))
    rw [hd, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    ring

theorem mix_product (A B : Sq (Fin 3)) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    FiniteMix (A ⊗ₖ B) := by
  obtain ⟨u,x,hu,hx,ea⟩ := mixed_weights ha
  obtain ⟨v,y,hv,hy,eb⟩ := mixed_weights hb
  let w (i : QIndex) := u i.1 * v i.2
  let P (i : QIndex) := ket (x i.1) ⊗ₖ ket (y i.2)
  let e := (Fintype.equivFin QIndex).symm
  refine ⟨_, w ∘ e, P ∘ e, fun i => mul_nonneg (hu _) (hv _),
    fun i => ⟨_, _, hx (e i).1, hy (e i).2, rfl⟩, ?_⟩
  change A ⊗ₖ B = ∑ i, w (e i) • P (e i)
  rw [e.sum_comp (fun i => w i • P i)]
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.smul_apply, Complex.real_smul,
    Fintype.sum_prod_type, w, P, ket, Matrix.vecMulVec, Matrix.of_apply, Pi.star_apply,
    Complex.ofReal_mul, ea, eb, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem mix_add (A B : H33) (ha : FiniteMix A) (hb : FiniteMix B) :
    FiniteMix (A + B) := by
  obtain ⟨n,w,P,hw,hp,rfl⟩ := ha
  obtain ⟨m,v,Q,hv,hq,rfl⟩ := hb
  let e := (Fintype.equivFin (Fin n ⊕ Fin m)).symm
  let a := Sum.elim w v
  let T := Sum.elim P Q
  have h₁ : ∀ i, 0 ≤ a i := by rintro (i|i); exact hw i; exact hv i
  have h₂ : ∀ i, PurePair (T i) := by rintro (i|i); exact hp i; exact hq i
  refine ⟨_, a ∘ e, T ∘ e, fun i => h₁ (e i), fun i => h₂ (e i), ?_⟩
  simp only [Function.comp_apply]
  rw [e.sum_comp (fun i => a i • T i), Fintype.sum_sum_type]
  rfl

theorem mix_scale (r : ℝ) (A : H33) (hr : 0 ≤ r) (ha : FiniteMix A) :
    FiniteMix (r • A) := by
  obtain ⟨n,w,P,hw,hp,rfl⟩ := ha
  refine ⟨n, fun i => r * w i, P, fun i => mul_nonneg hr (hw i), hp, ?_⟩
  simp only [Finset.smul_sum, smul_smul]

end Zeta2

#print axioms Zeta2.pair_data
#print axioms Zeta2.mixed_weights
#print axioms Zeta2.mix_product
#print axioms Zeta2.mix_add
#print axioms Zeta2.mix_scale


/- Module OrbitRelation -/


/-! Above 81 Hermitian terms, a nontrivial complex dependence exists.
Normalize one entry to one, then take the sum with its adjoint. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

variable {ι : Type} [Fintype ι]

noncomputable def weightedMap (P : ι → H33) : (ι → ℂ) →ₗ[ℂ] H33 where
  toFun z := ∑ i, z i • P i
  map_add' := by intro z v; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by intro a z; simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]; rfl

theorem relation_complex {P : ι → H33} (big : 81 < Fintype.card ι) :
    ∃ (c : ι → ℂ) (j : ι), c j = 1 ∧ ∑ i, c i • P i = 0 := by
  have dim : Module.finrank ℂ H33 < Module.finrank ℂ (ι → ℂ) := by
    simpa [H33, QIndex, Module.finrank_matrix, Fintype.card_prod] using big
  obtain ⟨z,hz,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := weightedMap P) dim)
  have nz : ∃ j, z j ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨j,hj⟩ := nz
  refine ⟨(z j)⁻¹ • z, j, inv_mul_cancel₀ hj, ?_⟩
  exact LinearMap.mem_ker.mp ((LinearMap.ker (weightedMap P)).smul_mem _ hz)

theorem twice_re_smul (c : ℂ) (A : H33) :
    (2 * c.re) • A = c • A + star c • A := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul, ← add_mul]
  have h : ((2 * c.re : ℝ) : ℂ) = c + star c := by
    apply Complex.ext <;> simp
    ring
  rw [h]

theorem relation_real {P : ι → H33} (big : 81 < Fintype.card ι)
    (hp : ∀ i, PurePair (P i)) :
    ∃ c : ι → ℝ, (∃ j, 0 < c j) ∧ ∑ i, c i • P i = 0 := by
  obtain ⟨z,j,hj,hz⟩ := relation_complex (P := P) big
  have hc := congrArg Matrix.conjTranspose hz
  have herm : ∀ i, (P i)ᴴ = P i := fun i => (pair_data (hp i)).1.eq
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, herm,
    Matrix.conjTranspose_zero] at hc
  refine ⟨fun i => 2 * (z i).re, ⟨j, by simp [hj]⟩, ?_⟩
  simp only [twice_re_smul, Finset.sum_add_distrib, hz, hc, add_zero]

theorem mix_drop {P : ι → H33} (big : 81 < Fintype.card ι) (hp : ∀ i, PurePair (P i))
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∃ (v : ι → ℝ) (j : ι), v j = 0 ∧ (∀ i, 0 ≤ v i) ∧
      ∑ i, w i • P i = ∑ i, v i • P i := by
  classical
  obtain ⟨c,⟨k,hk⟩,hc⟩ := relation_real big hp
  let s := Finset.univ.filter (fun i => 0 < c i)
  have hs : s.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s (fun i => w i / c i) hs
  have hj' := (Finset.mem_filter.mp hj).2
  let a := w j / c j
  have ha : 0 ≤ a := div_nonneg (hw j) hj'.le
  refine ⟨fun i => w i - a * c i, j, sub_eq_zero.mpr (div_mul_cancel₀ _ hj'.ne').symm,
    ?_, ?_⟩
  · intro i
    apply sub_nonneg.mpr
    by_cases pos : 0 < c i
    · exact (le_div_iff₀ pos).mp (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, pos⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos ha (not_lt.mp pos)).trans (hw i)
  simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hc, smul_zero,
    sub_zero]

end Zeta2

#print axioms Zeta2.relation_complex
#print axioms Zeta2.twice_re_smul
#print axioms Zeta2.relation_real
#print axioms Zeta2.mix_drop


/- Module OrbitCompression -/


/-! Remove one zero coefficient and iterate. Trace one gives a convex
combination of unit product projectors. -/
namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

def ShortMix (M : H33) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (P : Fin n → H33), n ≤ 81 ∧
    (∀ i, 0 ≤ w i) ∧ (∀ i, PurePair (P i)) ∧ M = ∑ i, w i • P i

theorem compress_support (b : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ b →
    ∀ (w : ι → ℝ) (P : ι → H33), (∀ i, 0 ≤ w i) → (∀ i, PurePair (P i)) →
      ShortMix (∑ i, w i • P i) := by
  classical
  induction b using Nat.strong_induction_on with
  | h b step =>
    intro ι f hc w P hw hp
    by_cases small : Fintype.card ι ≤ 81
    · let e := (Fintype.equivFin ι).symm
      exact ⟨_, w ∘ e, P ∘ e, small, fun i => hw (e i), fun i => hp (e i),
        (e.sum_comp (fun i => w i • P i)).symm⟩
    obtain ⟨v,j,hj,hv,he⟩ := mix_drop (not_le.mp small) hp hw
    let S := {i : ι // i ≠ j}
    have hlt : Fintype.card S < Fintype.card ι := by
      rw [Fintype.card_subtype]
      apply Finset.card_lt_univ_of_notMem (x := j)
      simp
    have hz : ∑ i : {i : ι // ¬ i ≠ j}, v i.val • P i.val = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [not_not.mp i.property, hj, zero_smul]
    have eq : ∑ i, w i • P i = ∑ i : S, v i.val • P i.val := by
      rw [he, ← Fintype.sum_subtype_add_sum_subtype (fun i => i ≠ j) (fun i => v i • P i),
        hz, add_zero]
    rw [eq]
    exact step _ (hlt.trans_le hc) S le_rfl (fun i => v i.val) (fun i => P i.val)
      (fun i => hv i.val) (fun i => hp i.val)

theorem mix_normalized {M : H33} (hm : M.trace = 1) (h : FiniteMix M) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (x y : Fin n → Fin 3 → ℂ), n ≤ 81 ∧
      (∀ i, 0 ≤ w i ∧ star (x i) ⬝ᵥ x i = 1 ∧ star (y i) ⬝ᵥ y i = 1) ∧
      (∑ i, w i) = 1 ∧ M = ∑ i, w i • (ket (x i) ⊗ₖ ket (y i)) := by
  obtain ⟨k,u,Q,hu,hq,he⟩ := h
  have hs : ShortMix M := he.symm ▸ compress_support _ (Fin k) le_rfl u Q hu hq
  obtain ⟨n,w,P,hn,hw,hp,eq⟩ := hs
  have ht : ∀ i, (P i).trace = 1 := fun i => (pair_data (hp i)).2
  have hw' : ∑ i, w i = 1 := by
    apply Complex.ofReal_injective
    rw [eq, Matrix.trace_sum] at hm
    simpa only [Matrix.trace_smul, ht, Complex.real_smul, mul_one, Complex.ofReal_sum,
      Complex.ofReal_one] using hm
  unfold PurePair at hp
  choose x y hx hy hxy using hp
  refine ⟨n,w,x,y,hn, fun i => ⟨hw i,hx i,hy i⟩, hw', ?_⟩
  rw [eq]
  exact Finset.sum_congr rfl (fun i _ => congrArg (w i • ·) (hxy i))

end Zeta2

#print axioms Zeta2.compress_support
#print axioms Zeta2.mix_normalized


/- Module PureOrbit -/


namespace Zeta2
open Matrix
open scoped ComplexOrder Real Kronecker

/-- Every global unitary conjugate of this normalized diagonal matrix
is a convex combination of at most 81 unit product projectors. -/
theorem zeta_two_finite :
    ∃ D : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      D = Matrix.diagonal (fun i : Fin 3 × Fin 3 =>
        if i = (0,0) ∨ i = (0,1) then (((1 + √2) / (9 + 2 * √2) : ℝ) : ℂ)
        else ((1 / (9 + 2 * √2) : ℝ) : ℂ)) ∧
      ∀ U : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ, Uᴴ * U = 1 →
        ∃ (n : ℕ) (w : Fin n → ℝ) (x y : Fin n → Fin 3 → ℂ), n ≤ 81 ∧
          (∀ i, 0 ≤ w i ∧ star (x i) ⬝ᵥ x i = 1 ∧ star (y i) ⬝ᵥ y i = 1) ∧
          (∑ i, w i) = 1 ∧
          U * D * Uᴴ = ∑ i, w i •
            (Matrix.vecMulVec (x i) (star (x i)) ⊗ₖ Matrix.vecMulVec (y i) (star (y i))) := by
  obtain ⟨D, hd, orbit⟩ := zeta_two_absolute
  refine ⟨D, hd, ?_⟩
  intro U hu
  obtain ⟨ht, _, _, hs⟩ := orbit U hu
  exact mix_normalized ht (hs FiniteMix mix_product mix_add mix_scale)

end Zeta2

#print axioms Zeta2.zeta_two_finite
