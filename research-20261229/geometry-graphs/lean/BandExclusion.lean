import IntegerWitness

/-! Exact point dispatches eliminate the *whole* family of position-band
separators at a fixed cost resolution. The only marginal equations needed
are the frequencies of boxes, not the cost for a particular table. -/
noncomputable section
open MeasureTheory Set
open OMA.S_finance_convex_body_complete_mixability
open scoped Classical

namespace BoxDispatch
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Node (d : ℕ) := Fin d → ℤ
variable {d n k : ℕ} {J : Type*} [Fintype J] [Nonempty J]

def unitCost (z : Node d) (t : Node d) : ℤ := if t = z then 1 else 0

structure Plan (J : Type*) [Fintype J] (n k : ℕ) (K : Set (E d)) (ν : Measure (E d)) where
  x : J → Fin n → E d
  w : J → ℝ
  pos : ∀ j, 0 < w j
  total : ∑ j, w j = 1
  good : ∀ j, x j ∈ fixedSum n K (n • ∫ y, y ∂ν)
  counts : ∀ z : Node d, ∑ j, w j * ∑ i, boxValue k (unitCost z) (x j i) =
    (n : ℝ) * ∫ y, boxValue k (unitCost z) y ∂ν

variable {K : Set (E d)} {ν : Measure (E d)}

omit [Nonempty J] in
theorem Plan.cost [IsFiniteMeasure ν] (p : Plan J n k K ν)
    (hc : IsCompact K) (hs : ∀ᵐ y ∂ν, y ∈ K) (a : Node d → ℤ) :
    ∑ j, p.w j * ∑ i, boxValue k a (p.x j i) =
      (n : ℝ) * ∫ y, boxValue k a y ∂ν := by
  let S := (boxIndex_finite k hc).toFinset
  have h (x) (hx : x ∈ K) :
      boxValue k a x = ∑ z ∈ S, (a z : ℝ) * boxValue k (unitCost z) x := by
    have hm : boxIndex k x ∈ S := by
      change boxIndex k x ∈ (↑S : Set (Node d))
      rw [show (↑S : Set (Node d)) = boxIndex k '' K from Set.Finite.coe_toFinset _]
      exact ⟨x,hx,rfl⟩
    simp [boxValue, unitCost, hm]
  have he (j) : p.w j * ∑ i, boxValue k a (p.x j i) =
      ∑ z ∈ S, (a z : ℝ) * (p.w j * ∑ i, boxValue k (unitCost z) (p.x j i)) := by
    simp_rw [fun i => h (p.x j i) ((p.good j).1 i)]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [← Finset.mul_sum]; ring
  have hi : (∫ y, boxValue k a y ∂ν) =
      ∑ z ∈ S, (a z : ℝ) * ∫ y, boxValue k (unitCost z) y ∂ν := by
    have h' : (boxValue k a) =ᵐ[ν] fun x =>
        ∑ z ∈ S, (a z : ℝ) * boxValue k (unitCost z) x := hs.mono h
    rw [integral_congr_ae h', integral_finsetSum _ (fun z _ =>
      (boxValue_integrable k hc ν hs (unitCost z)).const_mul (a z : ℝ))]
    simp_rw [integral_const_mul]
  simp_rw [he]
  rw [Finset.sum_comm, hi, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [← Finset.mul_sum, p.counts]; ring

theorem Plan.cheap [IsFiniteMeasure ν] (p : Plan J n k K ν)
    (hc : IsCompact K) (hs : ∀ᵐ y ∂ν, y ∈ K) (a : Node d → ℤ) :
    ∃ j, (∑ i, boxValue k a (p.x j i)) ≤ (n : ℝ) * ∫ y, boxValue k a y ∂ν := by
  by_contra! h
  have ht := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun j _ => mul_lt_mul_of_pos_left (h j) (p.pos j))
  rw [← Finset.sum_mul, p.total, one_mul, p.cost hc hs a] at ht
  exact (lt_irrefl _) ht

private theorem actual_band (l : ℕ) (a : Node d → ℤ) (x : Fin n → E d) :
    fitsBand l (∑ i, x i) (fun i => cellLabel k l a (x i)) := by
  intro j
  have he : (∑ i, x i).ofLp j = ∑ i, x i j :=
    map_sum (EuclideanSpace.proj j) x Finset.univ
  rw [he, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ => Int.floor_le _
  · have h (i : Fin n) : (l : ℝ)*x i j ≤ ((cellLabel k l a (x i)).2 j : ℝ) + 1 :=
      (Int.lt_floor_add_one _).le
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem no_band [IsFiniteMeasure ν] (p : Plan J n k K ν)
    (hc : IsCompact K) (hs : ∀ᵐ y ∂ν, y ∈ K)
    (a : Node d → ℤ) (l : ℕ) (L : Finset (ℤ × Node d))
    (hl : cellLabel k l a '' K ⊆ (L : Set (ℤ × Node d))) :
    rejectWords n L (lowEnd n l (n • ∫ y, y ∂ν))
      (highEnd l (n • ∫ y, y ∂ν)) ⌊(n : ℝ) * ∫ y, boxValue k a y ∂ν⌋ = false := by
  apply Bool.eq_false_iff.mpr
  intro hr
  apply (rejectWords_iff _ _ _ _).mp hr
  obtain ⟨j,hj⟩ := p.cheap hc hs a
  refine ⟨fun i => cellLabel k l a (p.x j i),
    fun i => hl ⟨_,(p.good j).1 i,rfl⟩,?_,hj⟩
  rw [← (p.good j).2]
  exact actual_band l a _

#print axioms Plan.cost
#print axioms no_band
end BoxDispatch
