import RankOrder

/-! A closed unit ball parametrizes a single weak step exactly, including
a tangent step and the zero vector. Iteration uses the earlier-parent
ordering of the labels. -/
open Set
noncomputable section
namespace V13.Orbit.Motion

def send (u x : E) := inner ℝ u x • u

theorem sends (u x : E) (h : ‖u‖ ≤ 1) : canStep x (send u x) := by
  rw [canStep,send,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,
    real_inner_comm u x]
  have le : ‖u‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
  exact (mul_le_mul_of_nonneg_left le (sq_nonneg _)).trans_eq (by rw [mul_one,sq])

theorem stepBall {x y : E} : canStep x y ↔ ∃ u : E, ‖u‖ ≤ 1 ∧ send u x = y := by
  constructor
  · intro h
    by_cases z : y=0
    · exact ⟨0,by simp,by simp [send,z]⟩
    have pos := (sq_pos_of_pos (norm_pos_iff.mpr z)).trans_le h
    let t := Real.sqrt (inner ℝ x y)
    have tp : 0 < t := Real.sqrt_pos.mpr pos
    have ts : t^2=inner ℝ x y := Real.sq_sqrt pos.le
    have yn : ‖y‖ ≤ t := le_of_sq_le_sq (h.trans_eq ts.symm) tp.le
    refine ⟨t⁻¹ • y,?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr tp),inv_mul_le_iff₀ tp,mul_one]
      exact yn
    rw [send,real_inner_smul_left,real_inner_comm x y,← ts,sq,inv_mul_cancel_left₀ tp.ne',
      smul_inv_smul₀ tp.ne']
  rintro ⟨u,hu,rfl⟩
  exact sends _ _ hu

variable {n : ℕ} {p : Tree n} {X u : Labels n → E} {R : E}

/-- After n rounds the value at every label has stabilized. -/
def roundAt (p : Tree n) (R : E) (u : Labels n → E) : ℕ → Labels n → E
  | 0,_ => R
  | s+1,i => if i=0 then R else send (u i) (roundAt p R u s (p i))

def generated (p : Tree n) (R : E) (u : Labels n → E) := roundAt p R u n

theorem rootRound (p : Tree n) (R : E) (u : Labels n → E) (s : ℕ) :
    roundAt p R u s 0 = R := by
  cases s <;> simp [roundAt]

theorem stabilizes (order : forward p) (R : E) (u : Labels n → E) (i : Labels n)
    {s : ℕ} (le : i.val ≤ s) :
    roundAt p R u (s+1) i = roundAt p R u s i := by
  induction s generalizing i with
  | zero =>
    have e : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero le)
    rw [e,rootRound,rootRound]
  | succ s ih =>
    by_cases e : i=0
    · rw [e,rootRound,rootRound]
    have h : (p i).val < i.val := order.2 i e
    rw [roundAt,if_neg e,ih (p i) (by omega)]
    conv_rhs => rw [roundAt,if_neg e]

theorem generatedStep (order : forward p) (R : E) (u : Labels n → E)
    (i : Labels n) (ne : i ≠ 0) :
    generated p R u i = send (u i) (generated p R u (p i)) := by
  unfold generated
  rw [← stabilizes order R u i (Nat.le_of_lt_succ i.isLt),roundAt,if_neg ne]

theorem generatesAll (order : forward p) :
    (X 0 = R ∧ ∀ i, i ≠ 0 → canStep (X (p i)) (X i)) ↔
    ∃ u : Labels n → E, (∀ i, ‖u i‖ ≤ 1) ∧ generated p R u = X := by
  constructor
  · rintro ⟨root,ok⟩
    have each (i) : ∃ y, ‖y‖ ≤ 1 ∧ send y (X (p i)) = X i := by
      apply stepBall.mp
      by_cases e : i=0
      · rw [e,order.1,canStep,real_inner_self_eq_norm_sq]
      exact ok _ e
    choose u norm hw using each
    refine ⟨u,norm,funext fun i => ?_⟩
    induction i using (measure (fun j : Labels n => j.val)).wf.induction with
    | h i ih =>
      by_cases z : i=0
      · rw [z,generated,rootRound,root]
      rw [generatedStep order _ _ _ z,ih _ (order.2 i z),hw]
  rintro ⟨u,norm,rfl⟩
  refine ⟨rootRound _ _ _ _,fun i ne => ?_⟩
  rw [generatedStep order _ _ _ ne]
  exact sends _ _ (norm i)

theorem generatedNorm (R : E) (un : ∀ i, ‖u i‖ ≤ 1) (p : Tree n) (i) :
    ‖generated p R u i‖ ≤ ‖R‖ := by
  have all (s) (j) : ‖roundAt p R u s j‖ ≤ ‖R‖ := by
    induction s generalizing j with
    | zero => exact le_rfl
    | succ s ih =>
      rw [roundAt]
      split
      · exact le_rfl
      have w := sends (u j) (roundAt p R u s (p j)) (un j)
      have z := sq_nonneg ‖roundAt p R u s (p j) - send (u j) (roundAt p R u s (p j))‖
      rw [norm_sub_sq_real] at z
      unfold canStep at w
      apply le_trans _ (ih (p j))
      apply le_of_sq_le_sq _ (norm_nonneg _)
      linarith only [z,w]
  exact all n i

end V13.Orbit.Motion
#print axioms V13.Orbit.Motion.stepBall
#print axioms V13.Orbit.Motion.generatesAll
#print axioms V13.Orbit.Motion.generatedNorm
