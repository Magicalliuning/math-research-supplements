import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-! Exact extension on a dyadic interval and the estimates used to recover a Fourier factor. -/

open Finset AdditiveCombinatorics
open scoped Classical

namespace Erdos66Extension

private noncomputable def pairs (S T : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.antidiagonal n).filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ T

private theorem mem_pairs {S T : Set ℕ} {x y n : ℕ} :
    (x,y) ∈ pairs S T n ↔ x+y=n ∧ x∈S ∧ y∈T := by
  simp [pairs, Finset.mem_antidiagonal]

private theorem self (S : Set ℕ) (n : ℕ) : (pairs S S n).card = sumRep S n :=
  (sumRep_def S n).symm

/-- Choose the new point `N+i` according to a single low-indexed set of labels. -/
def extension (B C : Set ℕ) (N : ℕ) : Set ℕ := B ∪ ((fun i : ℕ ↦ N+i) '' C)

/-- The new block enters each representation count linearly. The cutoff `j<N`
excludes new-new pairs even on the diagonal. -/
theorem dyadic_update (B C : Set ℕ) (N j : ℕ) (hB : ∀ x ∈ B, x < N) (hj : j < N) :
    sumRep (extension B C N) (N+j) = sumRep B (N+j) +
      2 * ((Finset.range (j+1)).filter (fun i ↦ i ∈ C ∧ j-i ∈ B)).card := by
  classical
  let T := (Finset.range (j+1)).filter fun i ↦ i ∈ C ∧ j-i ∈ B
  let left (i : ℕ) := (N+i,j-i)
  let right (i : ℕ) := (j-i,N+i)
  let old := pairs B B (N+j)
  have idx {i : ℕ} : i ∈ T ↔ i ≤ j ∧ i ∈ C ∧ j-i ∈ B := by simp [T]
  have he : pairs (extension B C N) (extension B C N) (N+j) =
      (old ∪ T.image left) ∪ T.image right := by
    ext ⟨x,y⟩
    constructor
    · intro hp
      obtain ⟨hs,hx,hy⟩ := mem_pairs.mp hp
      rcases hx with h | ⟨i,hi,rfl⟩ <;> rcases hy with z | ⟨k,hk,rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_pairs.mpr ⟨hs,h,z⟩))
      · change x+(N+k)=N+j at hs
        have hx : j-k=x := by omega
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨k,idx.mpr ⟨by omega,hk,hx ▸ h⟩,by simp [right,hx]⟩)
      · change (N+i)+y=N+j at hs
        have hy : j-i=y := by omega
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨i,idx.mpr ⟨by omega,hi,hy ▸ z⟩,by simp [left,hy]⟩))
      · change (N+i)+(N+k)=N+j at hs
        omega
    · intro hp
      rcases Finset.mem_union.mp hp with hp | hp
      · rcases Finset.mem_union.mp hp with hp | hp
        · obtain ⟨hs,hx,hy⟩ := mem_pairs.mp hp
          exact mem_pairs.mpr ⟨hs,Or.inl hx,Or.inl hy⟩
        · obtain ⟨i,hi,heq⟩ := Finset.mem_image.mp hp
          obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp heq
          obtain ⟨hle,hc,hb⟩ := idx.mp hi
          exact mem_pairs.mpr ⟨by change N+i+(j-i)=N+j; omega,Or.inr ⟨i,hc,rfl⟩,Or.inl hb⟩
      · obtain ⟨i,hi,heq⟩ := Finset.mem_image.mp hp
        obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp heq
        obtain ⟨hle,hc,hb⟩ := idx.mp hi
        exact mem_pairs.mpr ⟨by change j-i+(N+i)=N+j; omega,Or.inl hb,Or.inr ⟨i,hc,rfl⟩⟩
  have hl : Disjoint old (T.image left) := by
    rw [Finset.disjoint_left]
    intro p hp ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    have ho := hB _ (mem_pairs.mp hp).2.1
    change N+i<N at ho
    omega
  have hr : Disjoint (old ∪ T.image left) (T.image right) := by
    rw [Finset.disjoint_left]
    intro p hp ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    rcases Finset.mem_union.mp hp with h | h
    · have ho := hB _ (mem_pairs.mp h).2.2
      change N+i<N at ho
      omega
    · obtain ⟨k,_,heq⟩ := Finset.mem_image.mp h
      have hh := congrArg Prod.fst heq
      change N+k=j-i at hh
      omega
  have il : Function.Injective left := fun i k h ↦ Nat.add_left_cancel (congrArg Prod.fst h)
  have ir : Function.Injective right := fun i k h ↦ Nat.add_left_cancel (congrArg Prod.snd h)
  rw [← self, he,Finset.card_union_of_disjoint hr,Finset.card_union_of_disjoint hl,
    Finset.card_image_of_injective _ il,Finset.card_image_of_injective _ ir]
  change (pairs B B (N+j)).card + T.card + T.card = sumRep B (N+j) + 2*T.card
  rw [self]
  omega

/-- This bound discards the ambiguity of the complex square root at high frequencies
where the reference factor has small fourth-power mass. -/
theorem fourth_bound (u v : ℂ) :
    ‖u-v‖^4 ≤ 16 * ‖u^2-v^2‖^2 + 24 * ‖v‖^4 := by
  have h1 := norm_sub_le u v
  have h2 : ‖u‖^2 ≤ ‖u^2-v^2‖ + ‖v‖^2 := by
    calc
      _ = ‖u^2‖ := (Complex.norm_pow _ _).symm
      _ = ‖(u^2-v^2)+v^2‖ := by rw [sub_add_cancel]
      _ ≤ ‖u^2-v^2‖ + ‖v^2‖ := norm_add_le (u^2-v^2) (v^2)
      _ = _ := congrArg (fun z : ℝ ↦ ‖u^2-v^2‖ + z) (Complex.norm_pow v 2)
  have two (a b : ℝ) : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  have sqle (a b : ℝ) (hp : 0 ≤ a) (hab : a ≤ b) : a^2 ≤ b^2 := by
    simpa only [sq] using mul_self_le_mul_self hp hab
  have h3 := (sqle _ _ (norm_nonneg _) h1).trans (two ‖u‖ ‖v‖)
  have h4 := sqle _ _ (sq_nonneg _) h3
  have h5 := two (‖u‖^2) (‖v‖^2)
  have h6 := (sqle _ _ (sq_nonneg _) h2).trans (two ‖u^2-v^2‖ (‖v‖^2))
  nlinarith only [h4,h5,h6]

/-- The forward energy estimate used when adjoining a rounded block and passing
from Fourier fourth-power error to mean-square error of the representation counts. -/
theorem square_difference_energy {ι : Type*} (S : Finset ι) (u v : ι → ℂ) :
    (∑ i ∈ S, ‖u i ^ 2-v i ^ 2‖^2)^2 ≤
      (∑ i ∈ S, ‖u i-v i‖^4) * ∑ i ∈ S, ‖u i+v i‖^4 := by
  have h (i : ι) : ‖u i ^ 2-v i ^ 2‖^2 = ‖u i-v i‖^2 * ‖u i+v i‖^2 := by
    rw [show u i ^ 2-v i ^ 2=(u i-v i)*(u i+v i) by ring,Complex.norm_mul,mul_pow]
  simp only [h]
  calc
    _ ≤ (∑ i ∈ S, (‖u i-v i‖^2)^2) * ∑ i ∈ S, (‖u i+v i‖^2)^2 :=
      Finset.sum_mul_sq_le_sq_mul_sq S (fun i ↦ ‖u i-v i‖^2) (fun i ↦ ‖u i+v i‖^2)
    _ = _ := congrArg₂ (· * ·)
      (Finset.sum_congr rfl (fun i _ ↦ by ring))
      (Finset.sum_congr rfl (fun i _ ↦ by ring))

/-- The support-function test that every fractional or binary extension must pass.
The row error is paired with arbitrary signed weights; each column contributes
at most the positive part of its weighted load. -/
theorem dual_test {ι κ : Type*} (rows : Finset ι) (cols : Finset κ) (M : ι → κ → ℝ)
    (x : κ → ℝ) (d y : ι → ℝ) (ε : ℝ) (hx : ∀ i ∈ cols, 0 ≤ x i ∧ x i ≤ 1)
    (hfit : ∀ j ∈ rows, |d j - ∑ i ∈ cols, M j i * x i| ≤ ε) :
    ∑ j ∈ rows, y j * d j ≤
      ∑ i ∈ cols, max (∑ j ∈ rows, y j * M j i) 0 + ε * ∑ j ∈ rows, |y j| := by
  let fit (j) := ∑ i ∈ cols, M j i * x i
  have hrow (j : ι) (hj : j ∈ rows) :
      y j * d j ≤ y j * fit j + ε * |y j| := by
    have hc := mul_le_mul_of_nonneg_left (hfit j hj) (abs_nonneg (y j))
    have ha := le_abs_self (y j * (d j-fit j))
    rw [abs_mul] at ha
    dsimp only [fit] at *
    linarith
  have swap : (∑ j ∈ rows, y j * fit j) =
      ∑ i ∈ cols, (∑ j ∈ rows, y j * M j i) * x i := by
    simp only [fit,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    exact Finset.sum_comm
  have hc (i : κ) (hi : i ∈ cols) : (∑ j ∈ rows, y j * M j i) * x i ≤
      max (∑ j ∈ rows, y j * M j i) 0 := by
    let w := ∑ j ∈ rows, y j * M j i
    change w * x i ≤ max w 0
    by_cases hw : 0 ≤ w
    · rw [max_eq_left hw]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx i hi).2 hw
    · rw [max_eq_right (le_of_not_ge hw)]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hw) (hx i hi).1
  have total := Finset.sum_le_sum hrow
  rw [Finset.sum_add_distrib,← Finset.mul_sum,swap] at total
  exact total.trans (add_le_add (Finset.sum_le_sum hc) le_rfl)

/-- When planting on a cleared target, excluding old-new hits preserves exactly
the count supplied by the planted set. No disjointness assumption is needed. -/
theorem cleared_target {B P : Set ℕ} {n : ℕ} (clear : sumRep B n = 0)
    (avoid : ∀ b ∈ B, ∀ p ∈ P, b+p ≠ n) : sumRep (B∪P) n = sumRep P n := by
  classical
  have empty : pairs B B n = ∅ := Finset.card_eq_zero.mp ((self B n).trans clear)
  have he : pairs (B∪P) (B∪P) n = pairs P P n := by
    ext ⟨x,y⟩
    constructor
    · intro hp
      obtain ⟨hs,hx,hy⟩ := mem_pairs.mp hp
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · have h : (x,y) ∈ pairs B B n := mem_pairs.mpr ⟨hs,hx,hy⟩
        rw [empty] at h
        exact (Finset.notMem_empty _ h).elim
      · exact (avoid x hx y hy hs).elim
      · exact (avoid y hy x hx ((Nat.add_comm _ _).trans hs)).elim
      · exact mem_pairs.mpr ⟨hs,hx,hy⟩
    · intro hp
      obtain ⟨hs,hx,hy⟩ := mem_pairs.mp hp
      exact mem_pairs.mpr ⟨hs,Or.inr hx,Or.inr hy⟩
  rw [← self, he, self]

/-- A signed row test with nonnegative column loads gives an absolute-error floor
for every nonnegative extension, even if new coefficients have no upper bound. -/
theorem extension_error_floor {ι κ : Type*} (rows : Finset ι) (cols : Finset κ)
    (M : ι → κ → ℝ) (x : κ → ℝ) (old target weight : ι → ℝ) (cap : ℝ)
    (hx : ∀ i ∈ cols, 0 ≤ x i) (hw : ∀ j ∈ rows, |weight j| ≤ cap)
    (hcol : ∀ i ∈ cols, 0 ≤ ∑ j ∈ rows, weight j * M j i) :
    ∑ j ∈ rows, weight j * (old j - target j) ≤
      cap * ∑ j ∈ rows, |old j + ∑ i ∈ cols, M j i * x i - target j| := by
  let inc (j) := ∑ i ∈ cols, M j i * x i
  have hmass : 0 ≤ ∑ j ∈ rows, weight j * inc j := by
    have eq : (∑ j ∈ rows, weight j * inc j) =
        ∑ i ∈ cols, (∑ j ∈ rows, weight j * M j i) * x i := by
      simp only [inc,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      exact Finset.sum_comm
    rw [eq]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hcol i hi) (hx i hi)
  have hrow (j : ι) (hj : j ∈ rows) :
      weight j * (old j - target j) + weight j * inc j ≤ cap * |old j + inc j - target j| := by
    calc
      _ = weight j * (old j + inc j - target j) := by ring
      _ ≤ |weight j * (old j + inc j - target j)| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw j hj) (abs_nonneg _)
  have hsum := Finset.sum_le_sum hrow
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  exact (le_add_of_nonneg_right hmass).trans hsum

open Polynomial in
/-- Taylor coefficients at `-1` of a shifted binomial packet.  A nonnegative
multiple changes coefficient `k` by either sign while preserving all lower ones. -/
theorem packet_coefficients (a k r : ℕ) :
    let D := 2*a+1
    let z : Polynomial ℝ := X+C (-1)
    let packet := z^r * (1+z^D)^k
    (∀ j < k, packet.coeff j = 0) ∧ packet.coeff k = (-1:ℝ)^r * (D:ℝ)^k := by
  dsimp only
  let z : Polynomial ℝ := X+C (-1)
  let P := 1 + z^(2*a+1)
  have hc (m j : ℕ) : (z^m).coeff j = (-1:ℝ)^(m-j) * (m.choose j : ℝ) :=
    coeff_X_add_C_pow (-1:ℝ) m j
  have h0 : P.coeff 0 = 0 := by
    change (1+z^(2*a+1)).coeff 0=0
    rw [coeff_add,hc]
    simp [pow_add,pow_mul]
  have h1 : P.coeff 1 = (2*a+1 : ℕ) := by
    change (1+z^(2*a+1)).coeff 1=_
    rw [coeff_add,hc,coeff_one]
    simp [pow_mul]
  have factor : P = X*P.divX := by
    simpa only [h0,map_zero,add_zero] using (X_mul_divX_add P).symm
  have eq : z^r * P^k = X^k * (z^r * P.divX^k) := by
    conv_lhs => rw [factor,mul_pow]
    ring
  change (∀ j < k, (z^r * P^k).coeff j = 0) ∧
    (z^r * P^k).coeff k = (-1:ℝ)^r * ((2*a+1:ℕ):ℝ)^k
  rw [eq]
  constructor
  · intro j hj
    rw [coeff_X_pow_mul',if_neg (by omega)]
  · have htop := coeff_X_pow_mul (z^r * P.divX^k) k 0
    rw [Nat.zero_add] at htop
    rw [htop]
    change constantCoeff (z^r * P.divX^k) = _
    rw [map_mul,map_pow,map_pow]
    have hz : constantCoeff z = (-1:ℝ) := by simp [z]
    have hq : constantCoeff P.divX = (2*a+1:ℕ) := by
      change P.divX.coeff 0 = _
      rw [Polynomial.coeff_divX]
      exact h1
    rw [hz,hq]

/-- Combine a quotient digit and a residue digit. -/
def digitProduct (q : ℕ) (B C : Set ℕ) : Set ℕ := {n | n / q ∈ B ∧ n % q ∈ C}

/-- Exact carry formula for ordinary ordered representations. Writing the quotient as
`k + 1` makes both coarse row indices natural without a boundary convention. -/
theorem digit_product_count (B C : Set ℕ) {q k s : ℕ} (hs : s < q)
    (hC : ∀ x ∈ C, x < q) :
    sumRep (digitProduct q B C) (s + q*(k+1)) =
      sumRep B (k+1) * sumRep C s + sumRep B k * sumRep C (s+q) := by
  classical
  have hq : 0 < q := by omega
  let low := (pairs B B (k+1)) ×ˢ (pairs C C s)
  let carry := (pairs B B k) ×ˢ (pairs C C (s+q))
  let decode (v : ℕ × ℕ) := ((v.1/q,v.2/q),(v.1%q,v.2%q))
  have split (x y : ℕ) (h : x+y=s+q*(k+1)) :
      (x/q+y/q=k+1 ∧ x%q+y%q=s) ∨ (x/q+y/q=k ∧ x%q+y%q=s+q) := by
    have e : (x%q+y%q)+q*(x/q+y/q)=s+q*(k+1) := by
      rw [Nat.mul_add]
      have := Nat.mod_add_div x q
      have := Nat.mod_add_div y q
      omega
    by_cases hr : x%q+y%q < q
    · left
      constructor
      · simpa only [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr,
          Nat.div_eq_of_lt hs, Nat.zero_add] using congrArg (· / q) e
      · simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
          Nat.mod_eq_of_lt hs] using congrArg (· % q) e
    · have hx := Nat.mod_lt x hq
      have hy := Nat.mod_lt y hq
      have ht : x%q+y%q-q < q := by omega
      have e' : (x%q+y%q-q)+q*(x/q+y/q+1)=s+q*(k+1) := by
        rw [Nat.mul_succ]
        omega
      have hd := congrArg (· / q) e'
      have hm := congrArg (· % q) e'
      simp only [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt ht, Nat.div_eq_of_lt hs,
        Nat.zero_add] at hd
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hs] at hm
      exact Or.inr ⟨by omega, by omega⟩
  have disj : Disjoint low carry := by
    rw [Finset.disjoint_left]
    rintro ⟨⟨i,j⟩,v⟩ h h'
    have h1 := (mem_pairs.mp (Finset.mem_product.mp h).1).1
    have h2 := (mem_pairs.mp (Finset.mem_product.mp h').1).1
    omega
  have count : (pairs (digitProduct q B C) (digitProduct q B C) (s+q*(k+1))).card =
      (low ∪ carry).card := by
    apply Finset.card_bij (fun v _ ↦ decode v)
    · rintro ⟨x,y⟩ h
      obtain ⟨he,⟨hx,hr⟩,⟨hy,ht⟩⟩ := mem_pairs.mp h
      rcases split x y he with ⟨hd,hm⟩ | ⟨hd,hm⟩
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨mem_pairs.mpr ⟨hd,hx,hy⟩,mem_pairs.mpr ⟨hm,hr,ht⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨mem_pairs.mpr ⟨hd,hx,hy⟩,mem_pairs.mpr ⟨hm,hr,ht⟩⟩)
    · rintro ⟨x,y⟩ _ ⟨v,w⟩ _ he
      have h1 := Prod.ext_iff.mp (Prod.ext_iff.mp he).1
      have h2 := Prod.ext_iff.mp (Prod.ext_iff.mp he).2
      change x/q=v/q ∧ y/q=w/q at h1
      change x%q=v%q ∧ y%q=w%q at h2
      apply Prod.ext
      · exact (Nat.mod_add_div x q).symm.trans
          ((congrArg₂ (· + ·) h2.1 (congrArg (q * ·) h1.1)).trans (Nat.mod_add_div v q))
      · exact (Nat.mod_add_div y q).symm.trans
          ((congrArg₂ (· + ·) h2.2 (congrArg (q * ·) h1.2)).trans (Nat.mod_add_div w q))
    · rintro ⟨⟨i,j⟩,⟨u,v⟩⟩ h
      have build (b t : ℕ) (hb : (i,j) ∈ pairs B B b) (ht : (u,v) ∈ pairs C C t)
          (hsum : t+q*b=s+q*(k+1)) :
          ∃ x, ∃ _ : x ∈ pairs (digitProduct q B C) (digitProduct q B C) (s+q*(k+1)),
            decode x = ((i,j),(u,v)) := by
        obtain ⟨hij,hi,hj⟩ := mem_pairs.mp hb
        obtain ⟨huv,hu,hv⟩ := mem_pairs.mp ht
        have digit (z m : ℕ) (hz : z ∈ C) : (z+q*m)/q=m ∧ (z+q*m)%q=z := by
          simp [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (hC z hz),
            Nat.mod_eq_of_lt (hC z hz)]
        obtain ⟨hdu,hmu⟩ := digit u i hu
        obtain ⟨hdv,hmv⟩ := digit v j hv
        refine ⟨(u+q*i,v+q*j),mem_pairs.mpr ⟨?_,?_,?_⟩,?_⟩
        · rw [← hsum, ← huv, ← hij, Nat.mul_add]
          omega
        · change (u+q*i)/q ∈ B ∧ (u+q*i)%q ∈ C
          rw [hdu,hmu]
          exact ⟨hi,hu⟩
        · change (v+q*j)/q ∈ B ∧ (v+q*j)%q ∈ C
          rw [hdv,hmv]
          exact ⟨hj,hv⟩
        · simp [decode,hdu,hdv,hmu,hmv]
      rcases Finset.mem_union.mp h with hl | hr
      · exact build _ _ (Finset.mem_product.mp hl).1 (Finset.mem_product.mp hl).2 rfl
      · exact build _ _ (Finset.mem_product.mp hr).1 (Finset.mem_product.mp hr).2 (by ring)
  simpa only [Finset.card_union_of_disjoint disj, low, carry, Finset.card_product, self] using count

/-- Uniform errors of two adjacent coarse counts combine with nonnegative carry weights. -/
theorem carry_error (a b u v L e : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : |a-L| ≤ e) (hb : |b-L| ≤ e) :
    |a*u+b*v-L*(u+v)| ≤ e*(u+v) := by
  rw [show a*u+b*v-L*(u+v)=(a-L)*u+(b-L)*v by ring]
  calc
    _ ≤ |(a-L)*u| + |(b-L)*v| := abs_add_le _ _
    _ = |a-L| * u + |b-L| * v := by rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv]
    _ ≤ e*u+e*v := add_le_add (mul_le_mul_of_nonneg_right ha hu) (mul_le_mul_of_nonneg_right hb hv)
    _ = _ := by ring

/-- Positions `p*i + (i^2 mod p)`, expressed using their quotient and remainder. -/
def quadraticGrid (p : ℕ) : Set ℕ := {x | x % p = (x / p)^2 % p}

/-- An arbitrary thinning of the quadratic grid has few ordered pairs at each target,
including targets beyond the first period. -/
theorem quadratic_grid_count {p n : ℕ} [Fact p.Prime] (hp : 2 < p)
    {S : Set ℕ} (hS : S ⊆ quadraticGrid p) :
    sumRep S n ≤ 4 * (n / (p*p) + 1) := by
  classical
  have pos : 0 < p := by omega
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    change ((2 : ℕ) : ZMod p) = 0 at h
    have e := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hp,ZMod.val_zero] at e
    omega
  let roots (v : ℕ) := Finset.univ.filter fun z : ZMod p ↦ z^2 + ((v : ZMod p)-z)^2 = n
  have bound (v : ℕ) : (roots v).card ≤ 2 := by
    by_cases h : (roots v).Nonempty
    · obtain ⟨w,hw⟩ := h
      have sub : roots v ⊆ {w,(v : ZMod p)-w} := by
        intro z hz
        have h1 := (Finset.mem_filter.mp hz).2
        have h2 := (Finset.mem_filter.mp hw).2
        have eq : (2 : ZMod p)*(z-w)*(z+w-v)=0 := by linear_combination h1 - h2
        rcases mul_eq_zero.mp eq with ha | hb
        · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left two)))
        · apply Finset.mem_insert.mpr
          apply Or.inr
          apply Finset.mem_singleton.mpr
          linear_combination hb
      exact (Finset.card_le_card sub).trans (by
        simpa using Finset.card_insert_le w ({(v : ZMod p)-w} : Finset _))
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp
  have loc {x : ℕ} (hx : x ∈ S) : (x : ZMod p) = ((x/p : ℕ) : ZMod p)^2 := by
    have e : x%p=(x/p)^2%p := hS hx
    simpa only [ZMod.natCast_mod, Nat.cast_pow] using congrArg (fun k : ℕ ↦ (k : ZMod p)) e
  let residues := roots (n/p) ∪ roots (n/p-1)
  let target := residues ×ˢ Finset.range (n/(p*p)+1)
  have inj : (pairs S S n).card ≤ target.card := by
    apply Finset.card_le_card_of_injOn (fun t : ℕ × ℕ ↦ (((t.1/p : ℕ) : ZMod p), t.1/p/p))
    · rintro ⟨x,y⟩ h
      obtain ⟨hxy,hx,hy⟩ := mem_pairs.mp h
      have e : n=(x%p+y%p)+p*(x/p+y/p) := by
        rw [Nat.mul_add]
        have := Nat.mod_add_div x p
        have := Nat.mod_add_div y p
        omega
      have hd : n/p=(x%p+y%p)/p+(x/p+y/p) := by
        conv_lhs => rw [e,Nat.add_mul_div_left _ _ pos]
      have hr : (x%p+y%p)/p < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by
        have := Nat.mod_lt x pos
        have := Nat.mod_lt y pos
        omega)
      have hz : ((x/p : ℕ) : ZMod p) ∈ roots (x/p+y/p) := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        rw [Nat.cast_add,add_sub_cancel_left,← hxy,Nat.cast_add,loc hx,loc hy]
      have step : x/p+y/p=n/p ∨ x/p+y/p=n/p-1 := by
        by_cases h0 : (x%p+y%p)/p=0
        · exact Or.inl (by simpa only [h0,Nat.zero_add] using hd.symm)
        · have h1 : (x%p+y%p)/p=1 :=
            Nat.le_antisymm (Nat.le_of_lt_succ hr) (Nat.pos_of_ne_zero h0)
          right
          rw [hd,h1,Nat.one_add,Nat.succ_sub_one]
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr ?_⟩
      · rcases step with he | he
        · rw [he] at hz
          exact Finset.mem_union_left _ hz
        · rw [he] at hz
          exact Finset.mem_union_right _ hz
      · change x/p/p < n/(p*p)+1
        rw [Nat.div_div_eq_div_mul]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    · rintro ⟨x,y⟩ hx ⟨v,w⟩ hv he
      obtain ⟨hxy,hx',_⟩ := mem_pairs.mp hx
      obtain ⟨hvw,hv',_⟩ := mem_pairs.mp hv
      have h1 := congrArg ZMod.val (Prod.ext_iff.mp he).1
      change (((x/p : ℕ) : ZMod p).val) = (((v/p : ℕ) : ZMod p).val) at h1
      simp only [ZMod.val_natCast] at h1
      have h2 : x/p/p=v/p/p := (Prod.ext_iff.mp he).2
      have hi : x/p=v/p := (Nat.mod_add_div (x/p) p).symm.trans
        ((congrArg₂ (· + ·) h1 (congrArg (p * ·) h2)).trans (Nat.mod_add_div (v/p) p))
      have hxmod : x%p=(x/p)^2%p := hS hx'
      have hvmod : v%p=(v/p)^2%p := hS hv'
      have hm : x%p=v%p := hxmod.trans ((congrArg (fun t ↦ t^2%p) hi).trans hvmod.symm)
      have eq : x=v := (Nat.mod_add_div x p).symm.trans
        ((congrArg₂ (· + ·) hm (congrArg (p * ·) hi)).trans (Nat.mod_add_div v p))
      exact Prod.ext eq (by omega)
  have hc : residues.card ≤ 4 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (bound _) (bound _))
  rw [self] at inj
  exact inj.trans (by simpa only [target, Finset.card_product, Finset.card_range] using
    Nat.mul_le_mul_right (n/(p*p)+1) hc)

end Erdos66Extension
