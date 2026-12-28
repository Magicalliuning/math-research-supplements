import Mathlib
namespace YangMillsBoxHolonomy
noncomputable section
variable {G : Type*} [Group G]

/-- Cost of a tree loop filled by plaquettes, regardless of their
noncommuting order or of the conjugating parallel transports. -/
theorem filling (d : G → ℝ) (unit : d 1=0)
    (triangle : ∀ x y, d (x*y) ≤ d x+d y)
    (invariant : ∀ g x, d (g*x*g⁻¹)=d x)
    (ps : List (G × G)) {δ : ℝ} (bound : ∀ i ∈ ps, d i.2 ≤ δ) :
    d ((ps.map (fun p => p.1*p.2*p.1⁻¹)).prod) ≤ (ps.length:ℝ)*δ := by
  induction ps with
  | nil => simp [unit]
  | cons p ps ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have tail := ih (fun i hi => bound i (List.mem_cons_of_mem _ hi))
    have first := bound p (List.mem_cons_self)
    have tri := triangle (p.1*p.2*p.1⁻¹) ((ps.map (fun p => p.1*p.2*p.1⁻¹)).prod)
    rw [invariant] at tri
    linarith

/-- Replacing the pinned boundary links by identity loses at most
the sum of squared changes of the affected face holonomies. -/
theorem boundary_cost {ι : Type*} [Fintype ι] (x y δ : ι → ℝ)
    (nn : ∀ i, 0 ≤ x i) (nd : ∀ i, 0 ≤ δ i) (ny : ∀ i, 0 ≤ y i)
    (perturb : ∀ i, y i ≤ x i + δ i) :
    (∑ i, (y i)^2)/2 - (∑ i, (δ i)^2) ≤ ∑ i, (x i)^2 := by
  have one (i : ι) : (y i)^2 ≤ 2*((x i)^2+(δ i)^2) := by
    nlinarith [sq_nonneg (x i-δ i),mul_nonneg (sub_nonneg.mpr (perturb i))
      (show 0 ≤ x i+δ i+y i by linarith [nn i,nd i,ny i])]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one i)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at h
  linarith

/-- With the explicit tile, local box and time exponents the far-zone
suppression dominates the log-volume and all Taylor penalties. -/
theorem exponent_margins : (1/5:ℚ)-16/1000 > 4/1000 ∧
    (1/5:ℚ)-16/100000 > 4/100000 + 1/50 ∧
    (1/5:ℚ)-8/100000-1/50 > 1/10 ∧
    (1/50:ℚ)-20/100000 > 1/100000 ∧ (8:ℚ)/10000000 < 1/100000 := by norm_num

end
end YangMillsBoxHolonomy
