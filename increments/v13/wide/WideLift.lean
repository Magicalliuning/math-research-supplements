import WideCheck
import HeightLine

/-! Apply the affine-price test to all positions in moving boxes and
to all heights simultaneously, allowing arbitrary oblique directions. -/
open V13.Barrier V13.Screen V13.Screen.Profile
namespace V13.Wide

variable {ι : Type}

def limits (u : IP) (d : ℤ) : IP := ((|u.1|+|u.2|)*d,d)

def widths [DecidableEq ι] (r : ι) (u : IP) (d : ℤ) := fun i => if i=r then (0,0) else limits u d

noncomputable section

structure Near (P : ι → IP) (r : ι) (d : ℤ) (v : ι → E) (a b : E) : Prop where
  body : Body (hull v)
  baseX : inner ℝ a (v r)=(P r).1
  baseY : inner ℝ b (v r)=(P r).2
  close : ∀ i, fits (image (readout a) (readout b) (v i)-embed (P i)) (d,d)

variable {P : ι → IP} {r : ι} {d : ℤ} {v : ι → E} {a b : E}

def oblique (a b : E) (u : IP) := (u.1:ℝ) • a+(u.2:ℝ) • b
def other (a b : E) (u : IP) := if u.1=0 then a else b
def measured (a b : E) (u : IP) := image (readout (oblique a b u)) (readout (other a b u))

theorem Near.origin (near : Near P r d v a b) (u : IP) :
    measured a b u (v r) = embed (turnP P u r) := by
  simp only [measured,Screen.image,readout,LinearMap.coe_mk,AddHom.coe_mk,oblique,other,
    inner_add_left,real_inner_smul_left,near.baseX,near.baseY,embed,turnP,evalI]
  split <;> simp [near.baseX,near.baseY]

theorem Near.tube [DecidableEq ι] (near : Near P r d v a b) (u : IP) (i : ι) :
    fits (measured a b u (v i)-embed (turnP P u i)) (widths r u d i) := by
  by_cases e : i=r
  · subst i;simp [fits,widths,near.origin]
  have l := near.close i
  change |inner ℝ a (v i)-(P i).1| ≤ (d:ℝ) ∧
    |inner ℝ b (v i)-(P i).2| ≤ (d:ℝ) at l
  rw [widths,if_neg e,limits]
  constructor
  · change |inner ℝ (oblique a b u) (v i)-evalI u (P i)| ≤ (((|u.1|+|u.2|)*d:ℤ):ℝ)
    rw [oblique,inner_add_left,real_inner_smul_left,real_inner_smul_left,evalI]
    push_cast
    rw [add_sub_add_comm,← mul_sub,← mul_sub,add_mul]
    exact addCost (mulCost le_rfl l.1) (mulCost le_rfl l.2)
  change |inner ℝ (other a b u) (v i)-((if u.1=0 then (P i).1 else (P i).2 : ℤ):ℝ)| ≤ (d:ℝ)
  unfold other
  split <;> first | exact l.1 | exact l.2

theorem Near.lower [LinearOrder ι] [Fintype ι] (near : Near P r d v a b)
    (u : IP) (q : ℤ) {W : ι → Price}
    (check : test (shiftI (turnP P u) r) (widths r u d) W (q-evalI u (P r)) = true) :
    (q:ℝ) ≤ level u (inner ℝ a (centroid (hull v))) (inner ℝ b (centroid (hull v))) := by
  let Δ := fun i => measured a b u (v i)-embed (turnP P u i)
  let x := readout (oblique a b u)
  let y := readout (other a b u)
  have same : movedList (shiftI (turnP P u) r) Δ = footprint x y v r := by
    funext i
    change embed (turnP P u i - turnP P u r) + (measured a b u (v i)-embed (turnP P u i)) =
      image x y (v i-v r)
    rw [show embed (turnP P u i-turnP P u r) = embed (turnP P u i)-embed (turnP P u r) by
      simp [embed],← near.origin]
    have h : image x y (v i-v r) = measured a b u (v i)-measured a b u (v r) := by
      change image x y _ = image x y (v i)-image x y (v r)
      simp [image]
    rw [h];abel
  obtain ⟨reg,prices⟩ := stress check (x:=Δ) (near.tube u)
  rw [same] at reg prices
  have h := allHeights near.body r reg prices
  change inner ℝ (oblique a b u) (v r) + ↑(q-evalI u (P r)) ≤
    inner ℝ (oblique a b u) (centroid (hull v)) at h
  simp only [oblique,inner_add_left,real_inner_smul_left,near.baseX,near.baseY,
    evalI,Int.cast_add,Int.cast_sub,Int.cast_mul] at h
  unfold level
  linarith only [h]

end
end V13.Wide
#print axioms V13.Wide.Near.tube
#print axioms V13.Wide.Near.lower
