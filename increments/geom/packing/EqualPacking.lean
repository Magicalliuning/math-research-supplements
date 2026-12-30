import WordCounts

/-!
# Packing words of a single sum

Only the size of the alphabet enters the multiplicity bound. There
is no price function, prescribed barycentre or tolerance in the test.
-/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
namespace Wang.Grid

variable {d n : ℕ} {A B : Finset (Site d)}

/-- At most m words, each with a bounded integer multiplicity.
Each of the n positions in each copy uses one unit of capacity. -/
def Table (a : ℕ) (B : Finset (Site d)) (n : ℕ) : Prop :=
  let m := B.card+1
  ∃ (s : Site d) (x : Fin m → Fin n → Site d) (c : Fin m → ℕ),
    (∀ j, (∀ i, x j i ∈ B) ∧ ∑ i, x j i = s) ∧
    2*m*a ≤ ∑ j, c j ∧ (∑ j, c j) ≤ (2*a+1)*m ∧
    ∀ b ∈ B, ∑ j, c j * copies (x j) b ≤ 2*m*n

def EqualPacking (d n : ℕ) : Prop :=
  ∀ A : Finset (Site d), A.Nonempty → Rounded A → Table A.card (nearLog A) n

lemma floor_weights {m a : ℕ} (w : Fin m → ℝ) (hw : w ∈ stdSimplex ℝ (Fin m)) :
    let L := ((2*a+1)*m : ℕ)
    let c := fun j => ⌊(L:ℝ)*w j⌋₊
    2*m*a ≤ ∑ j, c j ∧ (∑ j, c j) ≤ L := by
  let L := ((2*a+1)*m : ℕ)
  let c := fun j => ⌊(L:ℝ)*w j⌋₊
  have he : ∑ j, (L:ℝ)*w j = (L:ℝ) := by rw [← Finset.mul_sum,hw.2,mul_one]
  have hu : ∑ j, (c j:ℝ) ≤ (L:ℝ) :=
    (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg L) (hw.1 j))).trans he.le
  have hl : (L:ℝ) ≤ (∑ j, (c j:ℝ)) + m := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      (Nat.lt_floor_add_one ((L:ℝ)*w j)).le
    rw [he, Finset.sum_add_distrib,Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul,mul_one] at h
    exact h
  have hh : (2:ℝ)*m*a ≤ ∑ j, (c j:ℝ) := by
    unfold L at hl
    push_cast at hl
    linarith only [hl]
  exact ⟨by exact_mod_cast hh, by exact_mod_cast hu⟩

theorem table_of_allocation {v : ℝ} {a : ℕ} (hv : (a:ℝ) + 1/2 ≤ v)
    (h : Allocation B n v) : Table a B n := by
  obtain ⟨s,x,w,hw,hx,hb⟩ := compress_allocation h
  let m := B.card+1
  let L := ((2*a+1)*m : ℕ)
  let c := fun j => ⌊(L:ℝ)*w j⌋₊
  obtain ⟨hl,hu⟩ := floor_weights (a := a) w hw
  refine ⟨s,x,c,hx,hl,hu,fun b hB => ?_⟩
  have hp : 0 < v := lt_of_lt_of_le (by positivity) hv
  have ht : (L:ℝ) * v⁻¹ ≤ 2*m := by
    rw [← div_eq_mul_inv,div_le_iff₀ hp]
    unfold L
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) m)]
  have hc : ∑ j, (c j:ℝ) * (copies (x j) b:ℝ) ≤ 2*m*n := by
    calc
      _ ≤ ∑ j, ((L:ℝ)*w j) * (copies (x j) b:ℝ) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          (Nat.floor_le (mul_nonneg (Nat.cast_nonneg L) (hw.1 j))) (Nat.cast_nonneg _)
      _ = (L:ℝ) * ∑ j, w j * (copies (x j) b:ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
      _ ≤ (L:ℝ) * ((n:ℝ)*v⁻¹) := mul_le_mul_of_nonneg_left (hb b hB) (Nat.cast_nonneg L)
      _ = (L:ℝ) * v⁻¹ * n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg n)
  exact_mod_cast hc

theorem packing_of_laws (hd : 0 < d) (hn : 2 ≤ n) (h : Pointwise.AllPointwise d n) :
    EqualPacking d n :=
  fun _ ha hr => table_of_allocation (pad_volume hd ha) (allocate h hn ha hr)

end Wang.Grid
