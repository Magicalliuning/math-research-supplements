import Mathlib

/-! Finite convolution estimates for the dense seed construction on a square window. -/

namespace Erdos66SquareWindow

open Finset

/-- Comparing two nonnegative product weights, without requiring a lower bound. -/
theorem product_error {a b u v K e : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v)
    (haK : a ≤ K) (hvK : v ≤ K) (hb : |b-v| ≤ e) (hu : |a-u| ≤ e) :
    |a*b-u*v| ≤ 2*K*e := by
  have he := (abs_nonneg _).trans hb
  calc
    _ = |a*(b-v)+(a-u)*v| := by congr 1; ring
    _ ≤ |a*(b-v)| + |(a-u)*v| := abs_add_le ..
    _ = a*|b-v| + |a-u| * v := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hv]
    _ ≤ K*e+e*K := add_le_add (mul_le_mul haK hb (abs_nonneg _) (ha.trans haK))
      (mul_le_mul hu hvK hv he)
    _ = _ := by ring

/-- A whole-period error and a bounded cost for each cut piece give one simultaneous row bound. -/
theorem tile_error {ι : Type*} (s : Finset ι) (count mass : ι → ℝ) (η E : ℝ)
    (h : ∀ i ∈ s, |count i - mass i| ≤ η * mass i + E) :
    |(∑ i ∈ s, count i)-(∑ i ∈ s, mass i)| ≤ η * ∑ i ∈ s, mass i + s.card * E := by
  rw [← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa [sum_add_distrib, ← mul_sum] using Finset.sum_le_sum h

/-- A length-M+1 discrete row samples the line segment including its two endpoints. -/
theorem row_comparison (n : ℕ) (f g : ℕ → ℝ) (K e : ℝ)
    (hf : ∀ i ≤ n, 0 ≤ f i ∧ f i ≤ K) (hg : ∀ i ≤ n, 0 ≤ g i ∧ g i ≤ K)
    (h : ∀ i ≤ n, |f i-g i| ≤ e) :
    |∑ i ∈ range (n+1), (f i*f (n-i)-g i*g (n-i))| ≤ ((n+1 : ℕ) : ℝ)*(2*K*e) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hs := sum_le_sum (s := range (n+1)) (g := fun _ ↦ 2*K*e) fun i hi ↦
    product_error (hf i (by simpa using hi)).1 (hg (n-i) (Nat.sub_le ..)).1
      (hf i (by simpa using hi)).2 (hg (n-i) (Nat.sub_le ..)).2
      (h (n-i) (Nat.sub_le ..)) (h i (by simpa using hi))
  simpa using hs

/-- With a step across the seed, the mixed pair error is twice its sum of local errors. -/
theorem seed_error {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y e : ℝ)
    (h : ∀ i ∈ s, |f i-y| ≤ e) :
    |2*(∑ i ∈ s, f i) - 2*s.card*y| ≤ 2*s.card*e := by
  have hh := (Finset.abs_sum_le_sum_abs (fun i ↦ f i-y) s).trans (Finset.sum_le_sum h)
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at hh
  rw [show 2*(∑ i ∈ s, f i)-2*s.card*y = 2*((∑ i ∈ s, f i)-s.card*y) by ring,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), mul_assoc]
  linarith

/-- Moving the carry by one costs at most the total variation of the second profile. -/
theorem shift_bound (s : Finset ℤ) (a b : ℤ → ℝ) (m : ℤ)
    (ha : ∀ i ∈ s, |a i| ≤ 1) :
    |(∑ i ∈ s, a i * b (m-i)) - (∑ i ∈ s, a i * b (m-1-i))| ≤
      ∑ i ∈ s, |b (m-i)-b (m-1-i)| := by
  rw [← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_sub, abs_mul]
  simpa using mul_le_mul_of_nonneg_right (ha i hi) (abs_nonneg (b (m-i)-b (m-1-i)))

/-- Two carry coefficients of total mass near g transfer a coarse count to the integer row. -/
theorem carry_error {r t A B g U D e : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) (hU : t ≤ U)
    (hrow : |r+t-g| ≤ e) (hshift : |B-A| ≤ D) :
    |r*A+t*B-g*A| ≤ e*A+U*D := by
  calc
    _ = |(r+t-g)*A+t*(B-A)| := by congr 1; ring
    _ ≤ |(r+t-g)*A| + |t*(B-A)| := abs_add_le ..
    _ = |r+t-g| * A + t * |B-A| := by rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg ht]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hrow hA)
      (mul_le_mul hU hshift (abs_nonneg _) (ht.trans hU))

/-- An ordinary low-digit sum makes exactly one of the two carry cases possible. -/
theorem digit_carry {q m v i j a b : ℕ} (hv : v < q) (ha : a < q) (hb : b < q) :
    (q*i+a)+(q*j+b) = q*m+v ↔
      (i+j=m ∧ a+b=v) ∨ (i+j+1=m ∧ a+b=v+q) := by
  have base (x : ℕ) {s : ℕ} (hs : s < q) :
      (q*x+s)/q=x ∧ (q*x+s)%q=s := by
    have hq : 0 < q := by omega
    simp [Nat.mul_comm q x, Nat.add_comm _ s, Nat.add_mul_div_right, Nat.add_mul_mod_self_right,
      Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hs, hq]
  constructor
  · intro h
    by_cases small : a+b < q
    · left
      have he : q*(i+j)+(a+b)=q*m+v := by linarith only [h, Nat.mul_add q i j]
      have hdiv := congrArg (· / q) he
      have hmod := congrArg (· % q) he
      simpa only [(base (i+j) small).1, (base m hv).1, (base (i+j) small).2, (base m hv).2] using And.intro hdiv hmod
    · right
      have hs : a+b-q < q := by omega
      have he : q*(i+j+1)+(a+b-q)=q*m+v := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      have hdiv := congrArg (· / q) he
      have hmod := congrArg (· % q) he
      rw [(base (i+j+1) hs).1, (base m hv).1] at hdiv
      rw [(base (i+j+1) hs).2, (base m hv).2] at hmod
      exact ⟨hdiv, by omega⟩
  · rintro (⟨rfl,hs⟩ | ⟨rfl,hs⟩) <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega

/-- Grouping arbitrary ordered coarse and digit pair lists gives the exact carry sum. -/
theorem count_by_carry (blocks digits : Finset (ℕ × ℕ)) {q m v : ℕ} (hv : v < q)
    (hd : ∀ u ∈ digits, u.1 < q ∧ u.2 < q) :
    ((blocks ×ˢ digits).filter fun x ↦
      (q*x.1.1+x.2.1)+(q*x.1.2+x.2.2)=q*m+v).card =
    (blocks.filter (fun b ↦ b.1+b.2=m)).card * (digits.filter (fun u ↦ u.1+u.2=v)).card +
    (blocks.filter (fun b ↦ b.1+b.2+1=m)).card * (digits.filter (fun u ↦ u.1+u.2=v+q)).card := by
  classical
  let left := (blocks.filter (fun b ↦ b.1+b.2=m)) ×ˢ (digits.filter (fun u ↦ u.1+u.2=v))
  let right := (blocks.filter (fun b ↦ b.1+b.2+1=m)) ×ˢ (digits.filter (fun u ↦ u.1+u.2=v+q))
  have decomp : ((blocks ×ˢ digits).filter fun x ↦
      (q*x.1.1+x.2.1)+(q*x.1.2+x.2.2)=q*m+v) = left ∪ right := by
    ext ⟨b,u⟩
    simp only [left, right, mem_union, mem_filter, mem_product]
    by_cases hb : b ∈ blocks <;> by_cases hu : u ∈ digits <;> simp [hb, hu]
    exact digit_carry hv (hd u hu).1 (hd u hu).2
  have hdis : Disjoint left right := by
    apply Finset.disjoint_left.mpr
    rintro ⟨b,u⟩ hl hr
    have h₁ := (mem_filter.mp (mem_product.mp hl).1).2
    have h₂ := (mem_filter.mp (mem_product.mp hr).1).2
    omega
  rw [decomp, card_union_of_disjoint hdis]
  simp [left, right]

/-- Exceptional residues are charged once for the whole union of intervals. -/
theorem cover_charge {α ι : Type*} [DecidableEq α] (points exceptional : Finset α)
    (pieces : Finset ι) (part : ι → Finset α) (budget : ι → ℕ)
    (hc : points ⊆ exceptional ∪ pieces.biUnion part)
    (hb : ∀ i ∈ pieces, ((points ∩ part i) \ exceptional).card ≤ budget i) :
    points.card ≤ exceptional.card + ∑ i ∈ pieces, budget i := by
  classical
  let ordinary := fun i ↦ (points ∩ part i) \ exceptional
  have sub : points ⊆ exceptional ∪ pieces.biUnion ordinary := by
    intro x hx
    by_cases he : x ∈ exceptional
    · exact mem_union_left _ he
    · obtain ⟨i, hi, hp⟩ := mem_biUnion.mp ((mem_union.mp (hc hx)).resolve_left he)
      exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx,hp⟩,he⟩⟩)
  calc
    points.card ≤ _ := card_le_card sub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum hb)) _

end Erdos66SquareWindow

#print axioms Erdos66SquareWindow.product_error
#print axioms Erdos66SquareWindow.tile_error
#print axioms Erdos66SquareWindow.row_comparison
#print axioms Erdos66SquareWindow.seed_error

#print axioms Erdos66SquareWindow.shift_bound
#print axioms Erdos66SquareWindow.carry_error

#print axioms Erdos66SquareWindow.digit_carry
#print axioms Erdos66SquareWindow.count_by_carry

#print axioms Erdos66SquareWindow.cover_charge
