import BoxScale

/-!
Moving each uncentered coordinate by at most δ changes each coordinate
of the volume centroid by at most 35δ on normalized lists.
-/
open Set
noncomputable section
namespace V13.Orbit.Motion

variable {ι : Type} [Fintype ι] {v w : ι → E} {r : ι} {δ : ℝ}

theorem readAxis (x : E) (k : Fin 3) : inner ℝ (axis k) x = x k := by
  change inner ℝ (EuclideanSpace.single k 1) x = _
  rw [EuclideanSpace.inner_single_left];simp

theorem axisMean (bv : box v r) (k : Fin 3) :
    -1/2 ≤ centroid (hull v) k ∧ centroid (hull v) k ≤ 3/4 := by
  have lo := onePoint (fullBox bv) (b:=1) (u:=axis k) (fun x hx => by
    rw [aff,readAxis]
    linarith only [(abs_le.mp (inCube bv hx k)).1]) (subset_convexHull ℝ _ (bv.2.1 k))
  have hi := onePoint (fullBox bv) (b:=1) (u:=-axis k) (fun x hx => by
    rw [aff,inner_neg_left,readAxis]
    linarith only [(abs_le.mp (inCube bv hx k)).2]) (subset_convexHull ℝ _ (mem_range_self r))
  rw [aff,aff,readAxis,readAxis,show axis k k=1 by simp [axis]] at lo
  rw [bv.1,aff,aff,inner_zero_right,inner_neg_left,readAxis] at hi
  constructor <;> linarith only [lo,hi]

theorem scaleLoss {x y A B : ℝ} (pos : 0 < δ) (le : x ≤ A)
    (nn : 0 ≤ A) (ba : B ≤ A) (cost : 4*A-B ≤ 35/6)
    (hm : (scale δ)^3 * ((1-scale δ)*B+scale δ*x) ≤ y) :
    x-y ≤ 35*δ := by
  let t := scale δ
  have pt : 0 < t := scalePos pos.le
  have st : t ≤ 1 := scaleOne pos.le
  have p : 0 ≤ 1-t := sub_nonneg.mpr st
  have st2 : t^2 ≤ 1 := pow_le_one₀ pt.le st
  have st3 : t^3 ≤ 1 := pow_le_one₀ pt.le st
  have st4 : t^4 ≤ 1 := pow_le_one₀ pt.le st
  have bd : (1+t+t^2)*A+t^3*(A-B) ≤ 35/6 := by
    have h := mul_le_mul_of_nonneg_right (show 1+t+t^2 ≤ 3 by linarith only [st,st2]) nn
    have g := mul_le_mul_of_nonneg_right st3 (sub_nonneg.mpr ba)
    linarith only [cost,h,g]
  calc
    x-y ≤ x-t^3*((1-t)*B+t*x) := sub_le_sub_left hm x
    _ = (1-t)*((1+t+t^2)*A+t^3*(A-B)) + (1-t^4)*(x-A) := by ring
    _ ≤ (1-t)*(35/6) := by
      exact (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr st4) (sub_nonpos.mpr le))).trans
        (mul_le_mul_of_nonneg_left bd p)
    _ ≤ 35*δ := by
      unfold t
      rw [shiftScale pos.le]
      linarith only [mul_le_mul_of_nonneg_left st pos.le]

theorem smaller (bv : box v r) (bw : box w r) (pos : 0 < δ) (q : close v w δ)
    (cmp : mass (hull v) ≤ mass (hull w)) (k : Fin 3) :
    |centroid (hull v) k - centroid (hull w) k| ≤ 35*δ := by
  have bound (u : E) (non : ∀ x ∈ hull v, 0 ≤ aff 1 u x) :
      (scale δ)^3 * ((1-scale δ)*aff 1 u base+scale δ*aff 1 u (centroid (hull w)))
        ≤ aff 1 u (centroid (hull v)) :=
    (mul_le_mul_iff_right₀ (fullBox bw).pos).mp ((movedMean bv bw pos q non).trans
      (mul_le_mul_of_nonneg_right cmp (non _ (interior_subset (fullBox bv).inside))))
  have plus := bound (axis k) fun x hx => by
    rw [aff,readAxis]
    linarith only [(abs_le.mp (inCube bv hx k)).1]
  have minus := bound (-axis k) fun x hx => by
    rw [aff,inner_neg_left,readAxis]
    linarith only [(abs_le.mp (inCube bv hx k)).2]
  simp only [aff,inner_neg_left,readAxis,show base k=1/6 by rfl] at plus minus
  have b := axisMean bw k
  have h1 := scaleLoss (A:=7/4) pos (by linarith only [b.2]) (by norm_num) (by norm_num)
    (by norm_num) plus
  have h2 := scaleLoss (A:=3/2) pos (by linarith only [b.1]) (by norm_num) (by norm_num)
    (by norm_num) minus
  exact abs_le.mpr ⟨by linarith only [h1],by linarith only [h2]⟩

theorem centerBound (bv : box v r) (bw : box w r) (q : close v w δ) (k : Fin 3) :
    |centroid (hull v) k - centroid (hull w) k| ≤ 35*δ := by
  have nn : 0 ≤ δ := (abs_nonneg _).trans (q r 0)
  rcases nn.eq_or_lt with e|pos
  · have h : v=w := by
      funext i
      ext j
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (by rw [e]; exact q i j))
    rw [h,sub_self,abs_zero,← e,mul_zero]
  rcases le_total (mass (hull v)) (mass (hull w)) with le|le
  · exact smaller bv bw pos q le k
  rw [abs_sub_comm]
  exact smaller bw bv pos q.symm le k

theorem centered (bv : box v r) (bw : box w r) (q : close v w δ) (i : ι) (k : Fin 3) :
    |spoke v i k - spoke w i k| ≤ 36*δ := by
  change |(v i k-centroid (hull v) k)-(w i k-centroid (hull w) k)| ≤ _
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  linarith only [q i k,centerBound bv bw q k]

end V13.Orbit.Motion

#print axioms V13.Orbit.Motion.axisMean
#print axioms V13.Orbit.Motion.centerBound
#print axioms V13.Orbit.Motion.centered
