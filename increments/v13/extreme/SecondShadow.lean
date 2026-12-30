import PlanarLift

/-!
Only two more rows are needed on the tight tests of a feasible projection.
One can require one of the rows to lie in the original plane.
-/
noncomputable section
namespace V13.Orbit

theorem splitTraceless (u v : ℝ) :
    ∃ x y : ℝ, x^2-y^2=u ∧ x*y=v := by
  let r := Real.sqrt (u^2 + 4*v^2)
  have sqr : r^2 = u^2 + 4*v^2 := Real.sq_sqrt (by positivity)
  have lo : |u| ≤ r := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs,sqr]
    linarith only [sq_nonneg v]
  obtain ⟨nl,nr⟩ := abs_le.mp lo
  let x := Real.sqrt ((r+u)/2)
  let y := Real.sqrt ((r-u)/2)
  have xx : x^2=(r+u)/2 := Real.sq_sqrt (by linarith only [nl])
  have yy : y^2=(r-u)/2 := Real.sq_sqrt (by linarith only [nr])
  have e : (x*y)^2=v^2 := by
    rw [mul_pow,xx,yy]
    linarith only [sqr]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · exact ⟨x,y,by linarith only [xx,yy],h⟩
  exact ⟨x,-y,by rw [neg_sq];linarith only [xx,yy],by rw [mul_neg,h,neg_neg]⟩

variable {ι : Type} {v : ι → E} {p : ι → ι} {r : ι} {a b c : E}

theorem shearBasis (span : generates a b c) (C D : ℝ) :
    generates a b (C • a + D • b + c) := by
  intro u
  obtain ⟨x,y,z,h⟩ := span u
  refine ⟨x-z*C,y-z*D,z,?_⟩
  rw [h,smul_add,smul_add,smul_smul,smul_smul,sub_smul,sub_smul]
  abel

theorem shadowCorrection (i : ι) (zero : loss v p a i + loss v p b i = 0)
    (c : E) (C D x y : ℝ) :
    loss v p (C • a + D • b + c) i + loss v p (x • a + y • b) i =
      (C^2-D^2+(x^2-y^2)) * loss v p a i + (C*D+x*y) * mix v p a b i +
        C * mix v p a c i + D * mix v p b c i + loss v p c i := by
  unfold loss mix at *
  simp only [inner_add_left,real_inner_smul_left]
  linear_combination (D^2+y^2) * zero

/-- The first row completes the plane. The second row can vanish.
Only the tight tests of the original plane are retained. -/
def secondShadow (v : ι → E) (r : ι) (p : ι → ι) (a b : E) :=
  ∃ (d : E) (x y : ℝ), generates a b d ∧ ∀ i, activeOnly v r p a b i →
    loss v p d i + loss v p (x • a + y • b) i ≤ 0

theorem heightToShadow (span : generates a b c) (test : heightLP v r p a b c) :
    secondShadow v r p a b := by
  obtain ⟨A,B,C,D,ok⟩ := test
  obtain ⟨x,y,h,k⟩ := splitTraceless (A-(C^2-D^2)) (B-C*D)
  refine ⟨_,x,y,shearBasis span C D,fun i hi => ?_⟩
  have e := hi.2
  rw [testRow,shadowEval] at e
  have eq : loss v p a i + loss v p b i = 0 := e
  rw [shadowCorrection i eq c,h,k,show C^2-D^2+(A-(C^2-D^2)) = A by ring,
    show C*D+(B-C*D) = B by ring]
  exact ok i hi

theorem twoRowsAllow {d e : E} (na : a ≠ 0) (ok : flatSteps v r p a b)
    (span : generates a b d)
    (test : ∀ i, activeOnly v r p a b i → loss v p d i + loss v p e i ≤ 0) :
    ¬excludes v r p := by
  intro bad
  obtain ⟨s,q,_,act,qa,ab,ad,bd,pos⟩ := (vertical_iff span na ok).mp bad
  have qb : Q v p s q b = 0 := by
    have t := projectedSum (v:=v) (p:=p) (a:=a) (b:=b) (s:=s)
      (fun i h => (act i h).2.1) q
    linarith only [qa,t]
  have nn : 0 ≤ Q v p s q e := by
    obtain ⟨x,y,z,h⟩ := span e
    rw [h,pure _ _ _ _ qa qb ab ad bd]
    exact mul_nonneg (sq_nonneg _) pos.le
  have le : Q v p s q d + Q v p s q e ≤ 0 := by
    unfold Q
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_nonpos
    intro i h
    rw [← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos (act i h).2.2
      (test i ⟨(act i h).1,(act i h).2.1⟩)
  exact (add_pos_of_pos_of_nonneg pos nn).not_ge le

variable [Fintype ι]

theorem secondShadow_iff (span : generates a b c) (na : a ≠ 0)
    (ok : flatSteps v r p a b) :
    ¬excludes v r p ↔ secondShadow v r p a b := by
  refine ⟨fun good => heightToShadow span ((linearLift span na ok).mp good),?_⟩
  rintro ⟨d,x,y,sd,h⟩
  exact twoRowsAllow na ok sd h

theorem twoPlanesSolid (bx : box v r) (tree : rooted r p) (na : a ≠ 0)
    (ok : flatSteps v r p a b) {d e : E} (span : generates a b d)
    (test : ∀ i, activeOnly v r p a b i → loss v p d i + loss v p e i ≤ 0) :
    ∃ m ≤ Fintype.card ι, attainable m :=
  recover bx tree (twoRowsAllow na ok span test)

end V13.Orbit

#print axioms V13.Orbit.splitTraceless
#print axioms V13.Orbit.heightToShadow
#print axioms V13.Orbit.twoRowsAllow
#print axioms V13.Orbit.secondShadow_iff
#print axioms V13.Orbit.twoPlanesSolid
