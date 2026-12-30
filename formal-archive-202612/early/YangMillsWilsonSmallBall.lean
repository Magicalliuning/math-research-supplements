import YangMillsWilsonPivot
import YangMillsMatrixBalls

namespace YangMillsWilsonSmallBall
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsPlaquette YangMillsWilsonLink YangMillsCycle YangMillsWilsonPivot YangMillsMatrixBalls
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius BigOperators
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def ball (a : g.image) (r : ℝ) : Set g.image := {u | chord u a ≤ r}

private theorem symm (u v : g.image) : chord u v = chord v u := norm_sub_rev ..
private theorem ball_meas (a : g.image) (r : ℝ) : MeasurableSet (ball a r) := by
  have cf : Continuous (fun u : g.image => chord u a) :=
    ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const).norm
  exact (isClosed_le cf continuous_const).measurableSet

private theorem disjoint_balls {r : ℝ} (hr : 0 < r) (a : g.image) (h : Fin 32 → g.image)
    (rad : ∀ i, chord (h i) 1 = 3*(i.val:ℝ)*r) :
    Pairwise fun i j => Disjoint ((fun z => h i*z) '' ball a r) ((fun z => h j*z) '' ball a r) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro y ⟨v,hv,rfl⟩ ⟨w,hw,he⟩
  change h j*w = h i*v at he
  have dv : chord (h i*v) (h i*a) ≤ r := (chord_left ..).le.trans hv
  have dw : chord (h i*v) (h j*a) ≤ r := by rw [← he,chord_left]; exact hw
  have close := chord_triangle (h i*a) (h i*v) (h j*a)
  rw [chord_right,symm (h i*a) (h i*v)] at close
  have ij := chord_triangle (h i) (h j) 1
  have ji := chord_triangle (h j) (h i) 1
  rw [symm (h j) (h i)] at ji
  rw [rad,rad] at ij ji
  rcases lt_or_gt_of_ne hij with lt | gt
  · have gap : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from lt)
    nlinarith [mul_le_mul_of_nonneg_right gap hr.le]
  · have gap : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from gt)
    nlinarith [mul_le_mul_of_nonneg_right gap hr.le]

/-- An exterior-uniform anti-concentration scale for every group admitted
by the problem's nonabelian Lie simplicity, including disconnected images. -/
theorem uniform_link_ball (hg : g.IsSimple) :
    ∃ η : ℝ, 0 < η ∧ ∀ (C : WilsonFamily g) (l : ℕ+) (_ : 1 < l.val)
      (U : Configuration g l) (e : Edge l) (β : ℝ) (_ : 1 ≤ β) (a : g.image),
      (∫ z in ball a (η/Real.sqrt β), conditional C U e β z ∂C.haar) ≤ 1/8 := by
  obtain ⟨D,hD,radial⟩ := radial_interval hg
  let t := min D (1/4:ℝ)
  have tp : 0 < t := lt_min hD (by norm_num)
  refine ⟨t/96,by positivity,?_⟩
  intro C l hl U e β hb a
  have bp : 0 < β := by linarith
  have sp : 0 < Real.sqrt β := Real.sqrt_pos.mpr bp
  have s1 : 1 ≤ Real.sqrt β := by simpa using Real.sqrt_le_sqrt hb
  let r := t/96/Real.sqrt β
  have rp : 0 < r := by dsimp only [r]; positivity
  have r_id : 96*r*Real.sqrt β = t := by dsimp only [r]; field_simp
  have r_le : 96*r ≤ t := by nlinarith [mul_le_mul_of_nonneg_left s1 (show 0 ≤ 96*r by positivity)]
  have td : t ≤ D := min_le_left .. 
  have ts : t ≤ 1/4 := min_le_right ..
  have reaches (i : Fin 32) : ∃ z : g.image, chord z 1 = 3*(i.val:ℝ)*r := by
    apply radial _ ⟨by positivity,?_⟩
    have ii : (i.val:ℝ) ≤ 32 := by exact_mod_cast i.isLt.le
    nlinarith [mul_le_mul_of_nonneg_right ii rp.le]
  choose h rad using reaches
  have small (i : Fin 32) : penalty (h i) ≤ 1/(32*β) := by
    have ci := chord_penalty (h i)
    rw [rad] at ci
    have ni : 0 ≤ penalty (h i) := (unitary_trace_cost_bounds _).1
    have ii : (i.val:ℝ) ≤ 32 := by exact_mod_cast i.isLt.le
    have lt1 : 3*(i.val:ℝ)*r ≤ 96*r := by nlinarith [mul_le_mul_of_nonneg_right ii rp.le]
    have sqle := mul_self_le_mul_self (by positivity : 0 ≤ 3*(i.val:ℝ)*r) lt1
    have squared : (96*r)^2*β = t^2 := by rw [← Real.sq_sqrt bp.le,← mul_pow,r_id]
    have dime : (1:ℝ) ≤ ((g.n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le g.n)
    have pl : 2*penalty (h i) ≤ (96*r)^2 := by nlinarith [mul_le_mul_of_nonneg_right dime ni]
    have t2 := mul_self_le_mul_self tp.le ts
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right pl bp.le]
  have invrad (i : Fin 32) : chord (h i)⁻¹ 1 = 3*(i.val:ℝ)*r := by
    simpa only [inv_one] using (chord_inv (h i) 1).trans (rad i)
  have hp := conditional_packing hl C U e bp.le h small (ball_meas a r)
    (disjoint_balls rp a h rad) (disjoint_balls rp a (fun i => (h i)⁻¹) invrad)
  have ex : (1/4:ℝ) ≤ Real.exp (-6*β*(1/(32*β))) := by
    rw [show -6*β*(1/(32*β)) = -(3/16:ℝ) by field_simp; ring]
    linarith [Real.add_one_le_exp (-(3/16:ℝ))]
  have nn : 0 ≤ (∫ z in ball a r, conditional C U e β z ∂C.haar) := integral_nonneg fun z => (conditional_pos C U e β z).le
  norm_num only [Nat.cast_ofNat] at hp
  change (∫ z in ball a r, conditional C U e β z ∂C.haar) ≤ 1/8
  nlinarith [mul_le_mul_of_nonneg_right ex nn]

/-- For the base pivot of a given plaquette the other three links determine
a fixed right multiplier, also when the periodic length is two. -/
theorem plaquette_ball (hg : g.IsSimple) :
    ∃ η : ℝ, 0 < η ∧ ∀ (C : WilsonFamily g) (l : ℕ+) (_ : 1 < l.val)
      (U : Configuration g l) (p : Face l) (β : ℝ) (_ : 1 ≤ β) (a : g.image),
      let e : Edge l := (p.1,p.2.val.1)
      (∫ z in {z | chord (plaquette (Function.update U e z) p.1 p.2.val.1 p.2.val.2) a ≤ η/Real.sqrt β},
        conditional C U e β z ∂C.haar) ≤ 1/8 := by
  obtain ⟨η,hη,main⟩ := uniform_link_ball hg
  refine ⟨η,hη,?_⟩
  rintro C l hl U ⟨x,⟨⟨i,j⟩,lt⟩⟩ β hβ a
  let e : Edge l := (x,i)
  let b := U (x+Pi.single i 1,j)*((U (x+Pi.single j 1,i))⁻¹*(U (x,j))⁻¹)
  have ne₂ : (x+Pi.single i 1,j) ≠ e := fun h => lt.ne (congrArg Prod.snd h).symm
  have ne₄ : (x,j) ≠ e := fun h => lt.ne (congrArg Prod.snd h).symm
  have ne₃ : (x+Pi.single j 1,i) ≠ e := by
    let : Fact (1 < l.val) := ⟨hl⟩
    intro h
    have hs : x+Pi.single j 1 = x := congrArg Prod.fst h
    have ha := congrFun hs j
    simp at ha
  have form (z) : plaquette (Function.update U e z) x i j = z*b := by
    change Function.update U e z e * (Function.update U e z (x+Pi.single i 1,j) *
      ((Function.update U e z (x+Pi.single j 1,i))⁻¹ * (Function.update U e z (x,j))⁻¹)) = z*b
    simp [b,ne₂,ne₃,ne₄]
  have eqn (z) : chord (plaquette (Function.update U e z) x i j) a = chord z (a*b⁻¹) := by
    rw [form,← chord_right (z*b) a b⁻¹,mul_inv_cancel_right]
  change (∫ z in {z | chord (plaquette (Function.update U e z) x i j) a ≤ _}, _ ∂_) ≤ _
  simpa only [eqn,ball] using main C l hl U e β hβ (a*b⁻¹)

end
end YangMillsWilsonSmallBall
