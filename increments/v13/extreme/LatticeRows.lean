import IntegerQuadratic
import IntegerCenter
import LatticeScale
import GridReduction

/-! Build the six signed integer entries of the guarded lattice test. -/
open V13.Tet V13.Partition V13.Orbit.Extreme
namespace V13.Orbit.Motion
variable {N : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι]
    {a : Lattice ι N} {r : ι}

structure Moments where
  den : ℤ
  num : P

def dataI (a : Lattice ι N) (r : ι) : Moments :=
  ⟨4 * weightI (actual a) r,firstI (actual a) r⟩

def childI (w : ι → P) (m : Moments) (i : ι) :=
  ((w i).times m.den).minus m.num

def edgeI (w : ι → P) (p : ι → ι) (i : ι) := (w i).minus (w (p i))

def factorI (m : Moments) (N : ℕ) : ℤ := m.den*(N:ℤ)^2

def barrier (k : ℕ) : ℤ := 1350*((k:ℤ)+1)+1

def scoreI (w : ι → P) (m : Moments) (p : ι → ι) (k : ℕ) (i : ι) :=
  conditionedI k (childI w m i) (edgeI w p i)

def residualI (a : Lattice ι N) (r : ι) (p : ι → ι) (k : ℕ)
    (s : Finset ι) (q : ι → Fin (N+1)) : Coeff :=
  let w := actual a
  let m := dataI a r
  fun j => (∑ i ∈ s, ((q i).val:ℤ)*scoreI w m p k i j)
    - factorI m N * barrier k * identityI j

theorem dataISound (np : 0 < N) (bx : box (decode a) r) :
    0 < (dataI a r).den ∧ (dataI a r).num.vec =
      ((dataI a r).den:ℝ) • ((N:ℝ) • centroid (hull (decode a))) := by
  obtain ⟨full,o,center⟩ := scaleBody np bx
  obtain ⟨pos,eq⟩ := integerCenter full o
  rw [center] at eq
  exact ⟨mul_pos (by decide : (0:ℤ) < 4) pos,eq⟩

theorem childISound (np : 0 < N) (bx : box (decode a) r) (i : ι) :
    (childI (actual a) (dataI a r) i).vec =
      ((dataI a r).den:ℝ) • ((N:ℝ) • spoke (decode a) i) := by
  have scale : (actual a i).vec = (N:ℝ) • decode a i := scaleLabels np a i
  rw [childI,P.minus_vec,P.times_vec,scale,(dataISound np bx).2,spoke,smul_sub,smul_sub]

omit [LinearOrder ι] [Fintype ι] in
theorem edgeISound (np : 0 < N) (a : Lattice ι N) (p : ι → ι) (i : ι) :
    (edgeI (actual a) p i).vec = (N:ℝ) • (decode a i-decode a (p i)) := by
  rw [edgeI,P.minus_vec,smul_sub]
  exact congrArg₂ (· - ·) (scaleLabels np a i) (scaleLabels np a (p i))

theorem scoreISound (np : 0 < N) (bx : box (decode a) r)
    (p : ι → ι) (k : ℕ) (i : ι) (z : Six) :
    linearI (scoreI (actual a) (dataI a r) p k i) z =
      (factorI (dataI a r) N:ℝ) * rowK (decode a) p k i z := by
  rw [scoreI,conditionedI_eval,childISound np bx,edgeISound np]
  let x := spoke (decode a) i
  let y := decode a i-decode a (p i)
  let L := action (full (augment k z))
  change inner ℝ (((dataI a r).den:ℝ) • ((N:ℝ) • x)) (L ((N:ℝ) • y)) =
    (factorI (dataI a r) N:ℝ) * inner ℝ x (L y)
  rw [map_smul,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,factorI]
  push_cast
  ring

theorem barrierCast (k : ℕ) : (barrier k:ℝ) = target k := by
  unfold barrier target cost
  push_cast
  ring

theorem residualISound (np : 0 < N) (bx : box (decode a) r)
    (p : ι → ι) (k : ℕ) (s : Finset ι) (q : ι → Fin (N+1)) (z : Six) :
    linearI (residualI a r p k s q) z =
      (factorI (dataI a r) N:ℝ) * residual (decode a) p k s q z := by
  have decomp : linearI (residualI a r p k s q) z =
      (∑ i ∈ s, ((q i).val:ℝ) * linearI (scoreI (actual a) (dataI a r) p k i) z)
      - (factorI (dataI a r) N:ℝ) * (barrier k:ℝ) * linearI identityI z := by
    simp only [evalI,residualI,Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
      sub_mul,Finset.sum_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm (s:=Finset.univ)]
  rw [decomp,identityI_eval,barrierCast]
  simp only [scoreISound np bx,residual,LinearMap.sub_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,mul_sub,Finset.mul_sum]
  rw [mul_assoc]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem integerEquivalent (np : 0 < N) (bx : box (decode a) r)
    (p : ι → ι) (k : ℕ) (s : Finset ι) (q : ι → Fin (N+1)) :
    testI (residualI a r p k s q) = true ↔ finitePSD (residual (decode a) p k s q) := by
  rw [testI_iff,finitePSD_iff]
  have fp : (0:ℝ) < factorI (dataI a r) N := by
    have dp := (dataISound np bx).1
    unfold factorI
    positivity
  refine forall_congr' fun u => ?_
  rw [residualISound np bx]
  exact ⟨fun h => nonneg_of_mul_nonneg_right h fp,fun h => mul_nonneg fp.le h⟩

end V13.Orbit.Motion

#print axioms V13.Orbit.Motion.dataISound
#print axioms V13.Orbit.Motion.scoreISound
#print axioms V13.Orbit.Motion.residualISound
#print axioms V13.Orbit.Motion.integerEquivalent
