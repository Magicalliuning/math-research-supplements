import Section

noncomputable section
namespace V13

theorem direct3 : Bound 3 (21/40) (3/4) (21/40) := by
  have h1 : Bound 1 (5/12) (1/2) (3/20) :=
    transfer (5/3) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (3/7) (3/7) (9/35) :=
    transfer 1 (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have result : Bound 3 (21/40) (3/4) (21/40) := transfer (a' := 21/40) (b' := 3/4) (c' := 21/40) (3/5) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact @result

theorem tilted3 : Bound 3 (45/64) (3/8) (1/5) := by
  have h1 : Bound 1 (5/8) (1/2) (1/10) :=
    transfer (5/2) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (45/64) (3/8) (3/20) :=
    transfer (15/8) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have result : Bound 3 (45/64) (3/8) (1/5) := transfer (a' := 45/64) (b' := 3/8) (c' := 1/5) (45/32) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact @result

def cap3 (B T : E) := ∀ u : E,
    -inner ℝ u T ≤ 21/40*‖B‖^2 - 3/4*inner ℝ u B + 21/40*‖u‖^2 ∧
    -inner ℝ u T ≤ 45/64*‖B‖^2 - 3/8*inner ℝ u B + 1/5*‖u‖^2

theorem cap_of_walk {K : Set E} {g B T : E} (w : Walk K g 3 B T) :
    cap3 (B-g) (T-g) := fun u => ⟨direct3 w u,tilted3 w u⟩

def groups (R A B T : E) := T = R ∨ canStep A T ∨ cap3 B T

variable {R A B S : E}

theorem sibling (e : canStep A B) (s : canStep A S)
    (neg : ‖B‖^2 ≤ -3 * inner ℝ B S) : 25*‖B‖^2 ≤ 9*‖A‖^2 := by
  have d := quad S (A-(5/3:ℝ) • B) 1
  rw [inner_sub_left,real_inner_smul_left,norm_sub_sq_real,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<5/3)] at d
  unfold canStep at *
  linarith only [d,e,s,neg]

theorem reachTwo (p : canStep R A) (e : canStep A B) :
    35*‖B‖^2 - 9*‖R‖^2 ≤ 42*inner ℝ R B := by
  have d := quad A (R+(7/3:ℝ) • B) 1
  rw [inner_add_left,real_inner_smul_left,real_inner_comm A B,norm_add_sq_real,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<7/3)] at d
  unfold canStep at *
  linarith only [d,e,p]

theorem shortCone (p : canStep R A) (e : canStep A B)
    (pos : 0 < ‖A‖^2) (small : 25*‖B‖^2 ≤ 9*‖A‖^2)
    (group : groups R A B S) : -3*inner ℝ A S < ‖A‖^2 := by
  unfold canStep at p e
  rcases group with rfl|s|s
  · rw [real_inner_comm]; linarith only [p,pos]
  · unfold canStep at s; linarith only [s,sq_nonneg ‖S‖,pos]
  · linarith only [small,pos,e,(s A).2]

theorem tiltedCone (p : canStep R A) (e : canStep A B)
    (pos : 0 < ‖R‖^2) (neg : ‖B‖^2 ≤ -3*inner ℝ R B)
    (group : groups R A B S) :
    -3*inner ℝ (R+B) S < inner ℝ (R+B) R := by
  have d := reachTwo p e
  have nn := sq_nonneg ‖B‖
  have u : inner ℝ (R+B) R = ‖R‖^2 + inner ℝ R B := by
    rw [inner_add_left,real_inner_self_eq_norm_sq,real_inner_comm R B]
  rw [u]
  unfold canStep at p e
  rcases group with ns|s|s
  · rw [ns,u]; linarith only [pos,d,nn]
  · have Q := quad S (A - (R+B)) 1
    rw [inner_sub_left,norm_sub_sq_real,inner_add_right,real_inner_comm R A,
      norm_add_sq_real] at Q
    unfold canStep at s
    linarith only [p,e,Q,s,neg,pos,nn,sq_nonneg ‖A‖]
  · have Q := (s (R+B)).2
    rw [inner_add_left R B B,real_inner_self_eq_norm_sq,norm_add_sq_real] at Q
    linarith only [Q,neg,d,pos,nn]

/-- The whole vertex set cannot be covered by one point R, one-step
descendants of A and three-step descendants of B, where R → A → B.
The first arrow is allowed to stand still. -/
theorem noShortCover {ι : Type} [Fintype ι] {v : ι → E} (h : Body (hull v))
    (r a b : ι) (nr : v r ≠ centroid (hull v)) (nb : v b ≠ centroid (hull v))
    (p : canStep (v r-centroid (hull v)) (v a-centroid (hull v)))
    (e : canStep (v a-centroid (hull v)) (v b-centroid (hull v)))
    (all : ∀ i, groups (v r-centroid (hull v)) (v a-centroid (hull v))
      (v b-centroid (hull v)) (v i-centroid (hull v))) : False := by
  let g := centroid (hull v)
  let R := v r-g
  let A := v a-g
  let B := v b-g
  have pos : 0 < ‖R‖^2 := sq_pos_of_pos (norm_sub_pos_iff.mpr nr)
  have pb : 0 < ‖B‖^2 := sq_pos_of_pos (norm_sub_pos_iff.mpr nb)
  have pa : 0 < ‖A‖^2 := by
    have f : ‖B‖^2 ≤ inner ℝ A B := e
    by_contra! na
    have zero : A = 0 := norm_eq_zero.mp (by nlinarith only [na])
    rw [zero,inner_zero_left] at f
    exact pb.not_ge f
  obtain ⟨j,bad⟩ := opposite h B b
  change inner ℝ B B ≤ -3 * inner ℝ B (v j-g) at bad
  rw [real_inner_self_eq_norm_sq] at bad
  have gj : groups R A B (v j-g) := all j
  rcases gj with eq|s|s
  · rw [eq,real_inner_comm R B] at bad
    obtain ⟨i,low⟩ := opposite h (R+B) r
    exact (tiltedCone p e pos bad (all i)).not_ge low
  · have small := sibling e s bad
    obtain ⟨i,low⟩ := opposite h A a
    change inner ℝ A A ≤ _ at low
    rw [real_inner_self_eq_norm_sq] at low
    exact (shortCone p e pa small (all i)).not_ge low
  · have Q := (s B).1
    rw [real_inner_self_eq_norm_sq] at Q
    linarith only [bad,Q,pb]

end V13
