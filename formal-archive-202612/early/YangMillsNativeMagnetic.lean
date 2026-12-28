import YM.Cells.Chess
import YM.Slice.Reflection
import Mathlib.Tactic

/-! The mixed chessboard step uses the actual native Wilson law and its
proved reflection positivity. Counts and open-chain estimates enter separately. -/
namespace YM.MagneticScreen
open YM.Lattice YM.Wilson YM.Cells MeasureTheory
open scoped BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {G : Gauge} {n : Side}

def priceSum (S : Finset (Face (Per n))) (U : Config G n) : ℝ :=
  ∑ p ∈ S, G.price (faceValue U p)

def probe (β : ℝ) (S : Finset (Face (Per n))) (U : Config G n) : ℂ :=
  (Real.exp (β*priceSum S U) : ℝ)

theorem probe_interior (K : Set (Site n)) (β : ℝ) (S : Finset (Face (Per n)))
    (inside : ∀ p ∈ S, ∀ x ∈ visits p.1 (square p.2.val.1 p.2.val.2), x ∈ K) :
    Interior (G:=G) K (probe β S) := by
  have hc : Continuous (probe (G:=G) β S) := by
    unfold probe priceSum faceValue
    fun_prop
  refine ⟨?_,hc.measurable,?_,?_⟩
  · intro t U
    simp [probe,priceSum,face_gauge,G.price_conj]
  · intro U V h
    apply congrArg (fun a : ℝ => (Real.exp (β*a) : ℂ))
    apply Finset.sum_congr rfl
    intro p hp
    apply congrArg G.price
    apply travel_local
    intro e a b
    exact h e (inside p hp _ a) (inside p hp _ b)
  · exact hc.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace _)

theorem copy_probe (T : Tiling n) (β : ℝ) (a : T.Cell)
    (S : Finset (Face (Per n))) (U : Config G n) :
    T.copy a (probe β S) U =
      ((Real.exp (β * ∑ p ∈ S, G.price
        (faceValue U (Face.send (T.omega a) (T.translateBy a) p)))) : ℝ) := by
  classical
  have hf (p : Face (Per n)) := Face.send_price U p (T.omega a) (T.translateBy a)
    G.price G.price_inv (fun k g => G.price_conj g k)
  unfold Tiling.copy probe priceSum
  split_ifs <;> simp only [hf,Complex.star_def,Complex.conj_ofReal]

def broadcastCost (T : Tiling n) (S : Finset (Face (Per n))) (U : Config G n) : ℝ :=
  ∑ a : T.Cell, ∑ p ∈ S, G.price (faceValue U (Face.send (T.omega a) (T.translateBy a) p))

/-- The powered root is exactly the ratio with the broadcast plaquette costs
deleted. No partition or reflection hypothesis is used for this identity. -/
theorem powered_root (T : Tiling n) (β : ℝ) (S : Finset (Face (Per n)))
    (inside : ∀ p ∈ S, ∀ x ∈ visits p.1 (square p.2.val.1 p.2.val.2), x ∈ T.chamber 0) :
    (T.rootTest (G:=G) β (probe β S))^(Fintype.card T.Cell) =
      (∫ U : Config G n, Real.exp (-β * (energy U - broadcastCost T S U)) ∂prior G n) /
        partition G n β := by
  classical
  have hF := T.manyIntegral β (fun _ => probe (G:=G) β S) (fun _ => probe_interior _ _ _ inside)
  have hf (U : Config G n) :
      T.fullAt (fun _ => probe β S) U = (Real.exp (β*broadcastCost T S U) : ℝ) := by
    unfold Tiling.fullAt broadcastCost
    simp only [copy_probe,← Complex.ofReal_prod,← Real.exp_sum,Finset.mul_sum]
  have hprod (U : Config G n) : (bare β U : ℂ)*T.fullAt (fun _ => probe β S) U =
      (Real.exp (-β*(energy U-broadcastCost T S U)) : ℝ) := by
    rw [hf, bare,← Complex.ofReal_mul,← Real.exp_add]
    congr 2
    ring
  rw [T.powering,Tiling.rootPower,moment_formula β _ hF]
  simp_rw [hprod]
  rw [integral_complex_ofReal,norm_mul,norm_inv,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (partition_pos β).le,Real.norm_of_nonneg (integral_nonneg fun U => (Real.exp_pos _).le)]
  ring


/-- Unmarked cells cost one, so the mixed estimate pays only for occupied cells.
The hypothesis is the fully broadcast moment for that one cell's mask. -/
theorem mixed_masks (T : Tiling n) {β c : ℝ} (hβ : 0 ≤ β)
    (S : T.Cell → Finset (Face (Per n))) (occupied : Finset T.Cell)
    (inside : ∀ i p, p ∈ S i → ∀ x ∈ visits p.1 (square p.2.val.1 p.2.val.2), x ∈ T.chamber 0)
    (hempty : ∀ i, i ∉ occupied → S i = ∅)
    (spread : ∀ i ∈ occupied, T.rootTest (G:=G) β (probe β (S i)) ≤ Real.exp c) :
    T.rootPower (G:=G) β (fun i => probe β (S i)) ≤ Real.exp (c*occupied.card) := by
  classical
  have cb := T.tiles β (G:=G) (fun p a => YM.Slice.reflected_positive (T.bandCut p a) β hβ)
    (fun i => probe β (S i)) (fun i => probe_interior _ _ _ (inside i))
  have empty : T.rootTest (G:=G) β (probe β ∅) = 1 := by
    simp [Tiling.rootTest,Tiling.copy,probe,priceSum,moment]
  refine cb.trans ?_
  calc
    _ ≤ ∏ i : T.Cell, (if i ∈ occupied then Real.exp c else 1) := by
      apply Finset.prod_le_prod (fun i _ => T.root_nonneg _ _) (fun i _ => ?_)
      by_cases hi : i ∈ occupied
      · simpa [hi] using spread i hi
      · simp [hi,hempty i hi,empty]
    _ = _ := by
      rw [Finset.prod_ite_mem]
      simp [Real.exp_nat_mul, mul_comm c]

end
end YM.MagneticScreen
