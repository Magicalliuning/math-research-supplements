import Mathlib.Tactic

namespace Erdos564CopyPacking

/-- Each old copy occupies a disjoint set of fibres. A constant second
coordinate gives one full transversal copy per fibre coordinate. -/
theorem transversal_injective {I V A B : Type*} (f : I × V → A)
    (hf : Function.Injective f) : Function.Injective
    (fun z : (I × B) × V => (f (z.1.1,z.2),z.1.2)) := by
  intro x y h
  have h1 := hf (congrArg Prod.fst h)
  have h2 := congrArg Prod.snd h
  have hi : x.1.1 = y.1.1 := congrArg (fun z : I × V => z.1) h1
  have hv : x.2 = y.2 := congrArg (fun z : I × V => z.2) h1
  exact Prod.ext (Prod.ext hi h2) hv

/-- A nonnegative penalty sequence with linear cumulative cost on the
last half cannot pay more than a constant per step on most of that half. -/
theorem expensive_steps {n K D : Nat} (S B : Finset Nat) (p : Nat → Nat)
    (hsub : B ⊆ S) (hB : ∀ j ∈ B, D ≤ p j)
    (hs : ∑ j ∈ S, p j ≤ K*n) : B.card * D ≤ K*n := by
  calc B.card * D = ∑ _j ∈ B, D := by simp
       _ ≤ ∑ j ∈ B, p j := Finset.sum_le_sum hB
       _ ≤ ∑ j ∈ S, p j := Finset.sum_le_sum_of_subset_of_nonneg hsub (by simp)
       _ ≤ K*n := hs

/-- If the discrepancy is at most lambda times the geometric mean of the
rectangle side sizes, both directed edge counts exceed a quarter of its area. -/
theorem rectangle_quarter (sigma x y e : ℝ) (hsigma : 0 ≤ sigma) (hx : 2*sigma ≤ x)
    (hy : 2*sigma ≤ y) (hdisc : |2*e-x*y| ≤ sigma*Real.sqrt (x*y)) :
    x*y/4 ≤ e ∧ x*y/4 ≤ x*y-e := by
  have hxy : (2*sigma)*(2*sigma) ≤ x*y := mul_le_mul hx hy (by linarith) (by linarith)
  have hroot := Real.sqrt_le_sqrt hxy
  rw [Real.sqrt_mul_self (by linarith : 0 ≤ 2*sigma)] at hroot
  have hpos : 0 ≤ x*y := mul_nonneg (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg (x*y))
  have hs := Real.sq_sqrt hpos
  obtain ⟨hlo,hhi⟩ := abs_le.mp hdisc
  constructor <;> nlinarith

/-- A family of time windows with overlap at most L counts at most L times
all the single-step gains. Only nonnegative natural gains are used here. -/
theorem overlap_cost {ι α : Type*} [DecidableEq α] (I : Finset ι) (W : ι → Finset α)
    (allSteps : Finset α) (cost : α → Nat) (L : Nat)
    (hin : ∀ i ∈ I, W i ⊆ allSteps)
    (hcount : ∀ a ∈ allSteps, (I.filter (fun i => a ∈ W i)).card ≤ L) :
    ∑ i ∈ I, ∑ a ∈ W i, cost a ≤ L * ∑ a ∈ allSteps, cost a := by
  classical
  have each (i : ι) (hi : i ∈ I) :
      ∑ a ∈ W i, cost a = ∑ a ∈ allSteps, if a ∈ W i then cost a else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hin i hi h,h⟩, And.right⟩
  calc ∑ i ∈ I, ∑ a ∈ W i, cost a =
          ∑ i ∈ I, ∑ a ∈ allSteps, if a ∈ W i then cost a else 0 :=
         Finset.sum_congr rfl each
       _ = ∑ a ∈ allSteps, ∑ i ∈ I, if a ∈ W i then cost a else 0 := Finset.sum_comm
       _ ≤ ∑ a ∈ allSteps, L * cost a := by
         apply Finset.sum_le_sum
         intro a ha
         rw [← Finset.sum_filter]
         simpa using Nat.mul_le_mul_right (cost a) (hcount a ha)
       _ = L * ∑ a ∈ allSteps, cost a := (Finset.mul_sum ..).symm

/-- Iterating the loss of at least a 1/r fraction of the nonempty colour
classes along a path. A nonempty final leaf forces the stated palette bound. -/
theorem palette_loss (r p : Nat) (f : Nat → Nat) (hzero : f 0 ≤ p)
    (hstep : ∀ k, r * f (k+1) ≤ (r-1)*f k) (d : Nat) (hlive : 1 ≤ f d) :
    r^d ≤ (r-1)^d * p := by
  have bound (k : Nat) : r^k * f k ≤ (r-1)^k * p := by
    induction k with
    | zero => simpa using hzero
    | succ k ih =>
      calc r^(k+1) * f (k+1) = r^k * (r * f (k+1)) := by rw [pow_succ, Nat.mul_assoc]
           _ ≤ r^k * ((r-1)*f k) := Nat.mul_le_mul_left _ (hstep k)
           _ = (r-1) * (r^k * f k) := by ring
           _ ≤ (r-1) * ((r-1)^k * p) := Nat.mul_le_mul_left _ ih
           _ = (r-1)^(k+1) * p := by ring
  calc r^d = r^d * 1 := (Nat.mul_one _).symm
       _ ≤ r^d * f d := Nat.mul_le_mul_left _ hlive
       _ ≤ (r-1)^d * p := bound d

end Erdos564CopyPacking
#print axioms Erdos564CopyPacking.transversal_injective
#print axioms Erdos564CopyPacking.expensive_steps
#print axioms Erdos564CopyPacking.rectangle_quarter
#print axioms Erdos564CopyPacking.overlap_cost
#print axioms Erdos564CopyPacking.palette_loss
