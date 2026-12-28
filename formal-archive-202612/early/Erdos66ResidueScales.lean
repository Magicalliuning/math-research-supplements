import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution

/-! Finite energy estimates for testing the same difference distribution at many scales. -/

namespace Erdos66ResidueScales

open Finset

variable {I H : Type*} [Fintype I] [Fintype H]

def gram (v : I → H → ℝ) (i j : I) : ℝ := ∑ h, v i h * v j h

omit [Fintype I] in
private theorem gram_comm (v : I → H → ℝ) (i j : I) :
    gram v i j = gram v j i := by simp [gram, mul_comm]

/-- The synthesis estimate for a family with nonnegative Gram entries. -/
theorem synthesis (v : I → H → ℝ) (a : I → ℝ) (B : ℝ)
    (pos : ∀ i j, 0 ≤ gram v i j) (rows : ∀ i, ∑ j, gram v i j ≤ B) :
    ∑ h, (∑ i, a i * v i h) ^ 2 ≤ B * ∑ i, (a i) ^ 2 := by
  have expansion :
      ∑ h, (∑ i, a i * v i h) ^ 2 =
      ∑ i, ∑ j, a i * a j * gram v i j := by
    simp only [sq, sum_mul, mul_sum, gram]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro h _
    ring
  have first :
      ∑ i, ∑ j, a i ^ 2 * gram v i j ≤ B * ∑ i, a i ^ 2 := by
    rw [mul_comm B, sum_mul]
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (rows i) (sq_nonneg _)
  have second :
      ∑ i, ∑ j, a j ^ 2 * gram v i j ≤ B * ∑ i, a i ^ 2 := by
    rw [sum_comm]
    simpa only [gram_comm v] using first
  have pair :
      ∑ i, ∑ j, 2 * (a i * a j * gram v i j) ≤
      ∑ i, ∑ j, (a i ^ 2 * gram v i j + a j ^ 2 * gram v i j) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    nlinarith [mul_nonneg (sq_nonneg (a i - a j)) (pos i j)]
  simp only [sum_add_distrib] at pair
  simp only [← mul_sum] at pair first second
  rw [expansion]
  linarith

/-- Every scale is charged against one squared norm of the common input. -/
theorem joint_tests (v : I → H → ℝ) (f : H → ℝ) {B : ℝ} (hB : 0 < B)
    (pos : ∀ i j, 0 ≤ gram v i j) (rows : ∀ i, ∑ j, gram v i j ≤ B) :
    ∑ i, (∑ h, f h * v i h) ^ 2 ≤ B * ∑ h, f h ^ 2 := by
  let a (i : I) := ∑ h, f h * v i h
  let s (h : H) := ∑ i, a i * v i h
  have dual : ∑ h, f h * s h = ∑ i, a i ^ 2 := by
    simp only [s, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp only [sq, a, mul_sum]
    apply sum_congr rfl
    intro h _
    ring
  have bound : ∑ h, s h ^ 2 ≤ B * ∑ i, a i ^ 2 := synthesis v a B pos rows
  have nn : 0 ≤ ∑ h, (B * f h - s h) ^ 2 := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have expand (h : H) :
      (B * f h - s h) ^ 2 = B ^ 2 * f h ^ 2 - 2 * B * (f h * s h) + s h ^ 2 := by ring
  simp only [expand, sum_add_distrib, sum_sub_distrib, ← mul_sum, dual] at nn
  change ∑ i, a i ^ 2 ≤ B * ∑ h, f h ^ 2
  apply (mul_le_mul_iff_right₀ hB).mp
  nlinarith

/-- Intersection counts give the entire Gram matrix, so the tests can be
selected after seeing the data. The sets may overlap or be unrelated. -/
theorem set_tests [DecidableEq H] (D : I → Finset H) (w : I → ℝ) (f : H → ℝ)
    {B : ℝ} (hB : 0 < B) (hw : ∀ i, 0 ≤ w i)
    (rows : ∀ i, ∑ j, ((D i ∩ D j).card : ℝ) * (w i * w j) ≤ B) :
    ∑ i, (w i * ∑ h ∈ D i, f h) ^ 2 ≤ B * ∑ h, f h ^ 2 := by
  classical
  let v (i : I) (h : H) : ℝ := if h ∈ D i then w i else 0
  have entry (i j : I) : gram v i j = ((D i ∩ D j).card : ℝ) * (w i * w j) := by
    calc
      gram v i j = ∑ h : H, if h ∈ D i ∩ D j then w i * w j else 0 := by
        apply sum_congr rfl
        intro h _
        by_cases hi : h ∈ D i <;> by_cases hj : h ∈ D j <;> simp [v,hi,hj]
      _ = _ := by
        rw [← sum_filter, show univ.filter (fun h ↦ h ∈ D i ∩ D j) = D i ∩ D j by ext; simp]
        simp
  have act (i : I) : (∑ h, f h * v i h) = w i * ∑ h ∈ D i, f h := by
    calc
      (∑ h, f h * v i h) = ∑ h : H, if h ∈ D i then w i * f h else 0 := by
        apply sum_congr rfl
        intro h _
        by_cases hi : h ∈ D i <;> simp [v, hi, mul_comm]
      _ = _ := by rw [← sum_filter]; simp [mul_sum]
  have bound := joint_tests v f hB
    (fun i j ↦ by rw [entry]; exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hw i) (hw j)))
    (fun i ↦ by simpa only [entry] using rows i)
  simpa only [act] using bound

section Rows

variable {G : Type*} [Fintype G] [AddCommGroup G]

def plusRow (u : G → ℝ) (t : G) := ∑ x, u x * u (t-x)
def diffRow (u : G → ℝ) (h : G) := ∑ x, u x * u (h+x)

/-- Re-indexing the target by `h+x+y` identifies the two energies. -/
theorem difference_energy (u : G → ℝ) :
    ∑ h, diffRow u h ^ 2 = ∑ t, plusRow u t ^ 2 := by
  have expand (K : G → G → ℝ) :
      ∑ n, (∑ x, u x * K n x) ^ 2 =
      ∑ x, ∑ y, u x * u y * ∑ n, K n x * K n y := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro n _
    ring
  unfold diffRow plusRow
  rw [expand (fun h x ↦ u (h+x)), expand (fun t x ↦ u (t-x))]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  congr 1
  have e := Equiv.sum_comp (Equiv.addRight (x+y)) (fun t : G ↦ u (t-x) * u (t-y))
  convert e using 1
  apply sum_congr rfl
  intro h _
  simp only [Equiv.coe_addRight]
  rw [show h + (x+y) - x = h+y by abel, show h + (x+y) - y = h+x by abel, mul_comm]

/-- A whole family of difference-set collision counts forces a large sum row. -/
theorem finite_peak [DecidableEq G] (D : I → Finset G) (w : I → ℝ) (u : G → ℝ)
    {B M : ℝ} (hB : 0 < B) (hw : ∀ i, 0 ≤ w i) (hu : ∀ x, 0 ≤ u x)
    (rows : ∀ i, ∑ j, ((D i ∩ D j).card : ℝ) * (w i * w j) ≤ B)
    (peak : ∀ t, plusRow u t ≤ M) :
    ∑ i, (w i * ∑ h ∈ D i, diffRow u h) ^ 2 ≤ B * (M * (∑ x, u x) ^ 2) := by
  have mass : ∑ t, plusRow u t = (∑ x, u x) ^ 2 := by
    unfold plusRow
    rw [sum_comm, sq, sum_mul]
    apply sum_congr rfl
    intro x _
    rw [← mul_sum]
    congr 1
    simpa only [Equiv.coe_addRight, sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-x)) u
  refine (set_tests D w (diffRow u) hB hw rows).trans ?_
  rw [difference_energy, ← mass]
  apply mul_le_mul_of_nonneg_left _ hB.le
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  rw [sq]
  exact mul_le_mul_of_nonneg_right (peak t) (sum_nonneg (fun x _ ↦ mul_nonneg (hu x) (hu _)))

end Rows

def prefixWord (S : Finset ℕ) (N : ℕ) (x : ZMod (N+N+1)) : ℝ :=
  if x.val ∈ S then 1 else 0

/-- The cyclic sum row on a padded prefix is exactly the upstream natural-number
representation count, including the ordered diagonal. -/
theorem prefix_row (S : Finset ℕ) (N : ℕ) (support : ∀ x ∈ S, x < N)
    (t : ZMod (N+N+1)) :
    plusRow (prefixWord S N) t = (AdditiveCombinatorics.sumRep (S : Set ℕ) t.val : ℝ) := by
  classical
  let E := univ.filter (fun x : ZMod (N+N+1) ↦ x.val ∈ S ∧ (t-x).val ∈ S)
  have card : E.card = AdditiveCombinatorics.sumRep (S : Set ℕ) t.val := by
    rw [AdditiveCombinatorics.sumRep_def]
    apply card_bij (fun (x : ZMod (N+N+1)) _ ↦ (x.val, (t-x).val))
    · intro x hx
      obtain ⟨ha,hb⟩ : x.val ∈ S ∧ (t-x).val ∈ S := by simpa [E] using hx
      have ha' := support _ ha
      have hb' := support _ hb
      have hz : (x.val + (t-x).val) % (N+N+1) = t.val := by
        rw [← ZMod.val_add, add_sub_cancel]
      rw [Nat.mod_eq_of_lt (by omega)] at hz
      simpa only [mem_filter, HasAntidiagonal.mem_antidiagonal, Finset.mem_coe]
        using And.intro hz (And.intro ha hb)
    · intro x _ y _ eq
      exact (ZMod.val_injective (N+N+1)) (congrArg Prod.fst eq)
    · rintro ⟨a,b⟩ hp
      obtain ⟨hab,ha,hb⟩ : a+b=t.val ∧ a∈S ∧ b∈S := by
        simpa only [mem_filter, HasAntidiagonal.mem_antidiagonal, Finset.mem_coe] using hp
      have ha' := support _ ha
      have hb' := support _ hb
      have ea : (a : ZMod (N+N+1)).val = a := ZMod.val_natCast_of_lt (by omega)
      have eb : (b : ZMod (N+N+1)).val = b := ZMod.val_natCast_of_lt (by omega)
      have hsub : t-(a : ZMod (N+N+1)) = (b : ZMod (N+N+1)) := by
        apply sub_eq_iff_eq_add.mpr
        rw [← Nat.cast_add, Nat.add_comm b a, hab, ZMod.natCast_zmod_val]
      exact ⟨a, by simp [E, ea, eb, hsub, ha, hb], by simp [ea,eb,hsub]⟩
  rw [← card, Finset.card_eq_sum_ones]
  unfold plusRow prefixWord E
  push_cast
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases ha : x.val ∈ S <;> by_cases hb : (t-x).val ∈ S <;> simp [ha,hb]

/-- Joint finite tests certify a specific natural-number sum row of the prefix. -/
theorem prefix_peak (S : Finset ℕ) (N : ℕ) (support : ∀ x ∈ S, x < N)
    (D : I → Finset (ZMod (N+N+1))) (w : I → ℝ)
    {B : ℝ} (hB : 0 < B) (hw : ∀ i, 0 ≤ w i)
    (rows : ∀ i, ∑ j, ((D i ∩ D j).card : ℝ) * (w i * w j) ≤ B) :
    ∃ n < N+N+1,
      ∑ i, (w i * ∑ h ∈ D i, diffRow (prefixWord S N) h) ^ 2 ≤
        B * ((AdditiveCombinatorics.sumRep (S : Set ℕ) n : ℝ) * S.card ^ 2) := by
  classical
  let f := prefixWord S N
  obtain ⟨t, _, ht⟩ := exists_max_image univ (plusRow f) univ_nonempty
  refine ⟨t.val, ZMod.val_lt t, ?_⟩
  have hmass : ∑ x, f x = (S.card : ℝ) := by
    let E := univ.filter (fun x : ZMod (N+N+1) ↦ x.val ∈ S)
    have eq : E.card = S.card := by
      apply card_bij (fun (x : ZMod (N+N+1)) _ ↦ x.val)
      · intro x hx
        simpa [E] using hx
      · intro x _ y _ e
        exact ZMod.val_injective _ e
      · intro y hy
        have h := support y hy
        have e : (y : ZMod (N+N+1)).val = y := ZMod.val_natCast_of_lt (by omega)
        exact ⟨y, by simp [E,e,hy], e⟩
    rw [← eq, card_eq_sum_ones]
    unfold f prefixWord E
    push_cast
    rw [sum_filter]
  have hpos (x : ZMod (N+N+1)) : 0 ≤ f x := by
    by_cases hx : x.val ∈ S <;> simp [f, prefixWord, hx]
  have h := finite_peak D w f hB hw hpos rows (fun x ↦ ht x (mem_univ x))
  rw [hmass, prefix_row S N support t] at h
  exact h

/-- Normalized nonnegative scale gains with a deterministic reference term. -/
theorem collision_budget (x err ref : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ err i + ref i) :
    ∑ i, x i ^ 2 ≤ 2 * ((∑ i, err i ^ 2) + ∑ i, ref i ^ 2) := by
  calc
    ∑ i, x i ^ 2 ≤ ∑ i, 2 * (err i ^ 2 + ref i ^ 2) := by
      apply sum_le_sum
      intro i _
      have hs := pow_le_pow_left₀ (hx i) (h i) 2
      nlinarith [sq_nonneg (err i - ref i)]
    _ = _ := by rw [← mul_sum, sum_add_distrib]

/-- One representative per old residue and an old mask of comparable density. -/
theorem transversal_budget {q d old K : ℝ} (hq : 0 ≤ q)
    (hold : 0 ≤ old) (mean : 1 ≤ q * old ^ 2) (comp : old ≤ K * d) :
    1 ≤ (K ^ 2 * d) * (q * d) := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hold comp 2) hq
  nlinarith

/-- Adding the two possible middle-digit carries after splitting the plane roots
according to whether the sum of their low digits carries. -/
theorem row_by_carry (s e F G U V : ℤ) :
    (e+1)*U + e*(F-U) + (s-1-e)*V + (s-e)*(G-V) =
    e*F + (s-e)*G + U - V := by ring

/-- Uniform errors on a row and its predecessor suffice at either endpoint. -/
theorem row_error {s e F G U V k E : ℝ} (he : 0 ≤ e) (hes : e ≤ s)
    (hF : |F-k| ≤ E) (hG : |G-k| ≤ E)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hUk : U ≤ 2*k) (hVk : V ≤ 2*k) :
    |e*F + (s-e)*G + U - V - s*k| ≤ s*E + 2*k := by
  obtain ⟨f₁,f₂⟩ := abs_le.mp hF
  obtain ⟨g₁,g₂⟩ := abs_le.mp hG
  have hs := sub_nonneg.mpr hes
  apply abs_le.mpr
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left f₁ he, mul_le_mul_of_nonneg_left g₁ hs]
  · nlinarith [mul_le_mul_of_nonneg_left f₂ he, mul_le_mul_of_nonneg_left g₂ hs]

/-- The concentration of a positive fraction in a small residue set gives a
lower bound on the collision cost at that scale. -/
theorem mask_charge {m q width mass collision : ℝ}
    (hwidth : 0 < width)
    (hc : mass ^ 2 ≤ m * collision) (hmq : m ^ 2 ≤ q * width) :
    mass ^ 4 / width ≤ q * collision ^ 2 := by
  have hs := pow_le_pow_left₀ (sq_nonneg mass) hc 2
  apply (div_le_iff₀ hwidth).mpr
  nlinarith [mul_le_mul_of_nonneg_right hmq (sq_nonneg collision)]

end Erdos66ResidueScales

#print axioms Erdos66ResidueScales.synthesis
#print axioms Erdos66ResidueScales.joint_tests
#print axioms Erdos66ResidueScales.set_tests
#print axioms Erdos66ResidueScales.difference_energy
#print axioms Erdos66ResidueScales.finite_peak
#print axioms Erdos66ResidueScales.prefix_row
#print axioms Erdos66ResidueScales.prefix_peak
#print axioms Erdos66ResidueScales.collision_budget
#print axioms Erdos66ResidueScales.transversal_budget
#print axioms Erdos66ResidueScales.row_by_carry
#print axioms Erdos66ResidueScales.row_error
#print axioms Erdos66ResidueScales.mask_charge
