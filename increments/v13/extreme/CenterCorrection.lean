import VolumeGoal

/-!
The exact vector equation has an equivalent search with weak scalar
inequalities. The tests compensate for the common volume-centroid error.
This gives a direct way to certify candidates whose nominal center is
different from the actual one.
-/
noncomputable section
namespace V13.Orbit.Motion

variable {n : ℕ} {c : Controls n}

def chosen (c : Controls n) (i : Labels n) :=
  blend (output c) i (((n+1:ℕ):ℝ)*(controlsAt c i).1)

def direction (c : Controls n) (i : Labels n) := ballMap (controlsAt c i).2

def slackBudget (c : Controls n) (i : Labels n) :=
  (inner ℝ (direction c i) (chosen c i))^2 * (1-‖direction c i‖^2)

theorem sent (c : Controls n) (i : Labels n) (ni : i ≠ 0) :
    output c i = send (direction c i) (chosen c i) := by
  rw [← outputFixed c i,update,if_neg ni]
  rfl

theorem slackExact (c : Controls n) (i : Labels n) (ni : i ≠ 0) :
    inner ℝ (output c i) (chosen c i-output c i) = slackBudget c i := by
  rw [inner_sub_right,real_inner_self_eq_norm_sq,sent c i ni,send,real_inner_smul_left,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,slackBudget]
  ring

theorem budgetNN (c : Controls n) (i : Labels n) : 0 ≤ slackBudget c i := by
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
    (pow_le_one₀ (norm_nonneg _) (mapsBall (controlsAt c i).2)))

def corrected (c : Controls n) :=
  ∀ i, i ≠ 0 → inner ℝ (defect c) (chosen c i-output c i) ≤ volumeValue c * slackBudget c i

theorem correctOne (vol : 0 < volumeValue c) (good : corrected c)
    (i : Labels n) (ni : i ≠ 0) :
    ∃ j, j < i ∧ 0 ≤ slack (anchorAt (output c) north) (fun _ => j) i := by
  let v := anchorAt (output c) north
  let x := spoke v i
  have center : defect c = volumeValue c • (centroid (hull v)+north) :=
    defect_eq c ((positiveVolume c).mp vol)
  have pay := good i ni
  rw [center,real_inner_smul_left,← slackExact c i ni] at pay
  have comp := (mul_le_mul_iff_right₀ vol).mp pay
  have pass : 0 ≤ inner ℝ x (chosen c i-output c i) := by
    have eq : x = output c i-(centroid (hull v)+north) := by
      change output c i-north-centroid (hull v)=_
      abel
    rw [eq,inner_sub_left,sub_nonneg]
    exact comp
  obtain ⟨j,lt,q⟩ := blendDominated (output c) ni
    (((n+1:ℕ):ℝ)*(controlsAt c i).1) x
  change inner ℝ (chosen c i) x ≤ _ at q
  rw [real_inner_comm x,real_inner_comm x] at q
  rw [inner_sub_right,sub_nonneg] at pass
  refine ⟨j,lt,?_⟩
  change 0 ≤ inner ℝ x ((output c j-north)-(output c i-north))
  rw [sub_sub_sub_cancel_right,inner_sub_right,sub_nonneg]
  exact pass.trans q

theorem correctedCount (vol : 0 < volumeValue c) (good : corrected c) :
    minimum ≤ n+1 := by
  let v := anchorAt (output c) north
  have e (i : Labels n) : ∃ j, (i=0 → j=0) ∧
      (i ≠ 0 → j < i ∧ 0 ≤ inner ℝ (spoke v i) (v j-v i)) := by
    by_cases z : i=0
    · exact ⟨0,fun _ => rfl,fun h => (h z).elim⟩
    obtain ⟨j,lt,go⟩ := correctOne vol good i z
    exact ⟨j,fun bad => (z bad).elim,fun _ => ⟨lt,go⟩⟩
  choose q root path using e
  refine (rawCount _).mpr ⟨q,v,⟨root _ rfl,fun i ni => (path _ ni).1⟩,
    raw_iff.mpr ⟨?_,(positiveVolume c).mp vol,fun i ni => (path _ ni).2⟩⟩
  change stage c n 0-north=0
  rw [atRoot,sub_self]

theorem corrected_iff (n : ℕ) :
    minimum ≤ n+1 ↔ ∃ c : Controls n, bounded c ∧ 0 < volumeValue c ∧ corrected c := by
  constructor
  · intro h
    obtain ⟨c,b,ok⟩ := (continuousTest n).mp h
    obtain ⟨p,e⟩ := (positiveBalanced c).mp ok
    exact ⟨c,b,p,fun i _ => by rw [e,inner_zero_left];exact mul_nonneg p.le (budgetNN c i)⟩
  rintro ⟨_,_,p,q⟩
  exact correctedCount p q

end V13.Orbit.Motion
#print axioms V13.Orbit.Motion.slackExact
#print axioms V13.Orbit.Motion.correctOne
#print axioms V13.Orbit.Motion.correctedCount
#print axioms V13.Orbit.Motion.corrected_iff
