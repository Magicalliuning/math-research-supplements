import Deep

noncomputable section
namespace V13

theorem capFour : Bound 4 (18750/9947) (25/29) (6/29) := by
  have h1 : Bound 1 (5/4) (1/2) (1/20) :=
    transfer 5 (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (125/91) (5/13) (1/13) :=
    transfer (25/7) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (1625/1176) (5/12) (13/120) :=
    transfer (125/49) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (18750/9947) (25/29) (6/29) :=
    transfer (625/343) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact @h4

variable {R A B S : E}

theorem smallTilt (e : canStep R A) (pos : 0 < ‖R‖^2) (sm : 25*‖A‖^2 ≤ 11*‖R‖^2) :
    18750/9947 * ‖A‖^2 - 25/29 * inner ℝ (R+(2:ℝ) • A) A + 6/29*‖R+(2:ℝ) • A‖^2 <
      inner ℝ (R+(2:ℝ) • A) R / 3 := by
  unfold canStep at e
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<2),real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_comm R A]
  linarith only [e,pos,sm]

theorem directTilt (e : canStep R A) (pos : 0 < ‖R‖^2) (s : canStep R S) :
    -3 * inner ℝ (R+(2:ℝ) • A) S < inner ℝ (R+(2:ℝ) • A) R := by
  have q := quad S (R-(2:ℝ) • A) 2
  rw [inner_sub_left,real_inner_smul_left,norm_sub_sq_real,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at q
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,real_inner_comm R A]
  unfold canStep at e s
  linarith only [e,pos,s,q,sq_nonneg ‖A‖]

theorem bigTilt (e : canStep R A) (f : canStep A B) (pos : 0 < ‖R‖^2)
    (big : 11*‖R‖^2 ≤ 25*‖A‖^2) (s : canStep R S) :
    -3 * inner ℝ (tilt A B) S < inner ℝ (tilt A B) A := by
  have q := quad S ((2/3:ℝ) • R - tilt A B) (2/3)
  rw [inner_sub_left,real_inner_smul_left,norm_sub_sq_real,
    real_inner_smul_left,tiltSq,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<2/3)] at q
  have eq : inner ℝ R (tilt A B) = inner ℝ R A + (1/4)*inner ℝ R B := by
    rw [tilt,inner_add_right,real_inner_smul_right]
  rw [eq] at q
  have x := sq_nonneg ‖R + (-375/136:ℝ) • A + (1875/544:ℝ) • B‖
  have y := sq_nonneg ‖A + (41/76:ℝ) • B‖
  simp only [norm_add_sq_real,inner_add_left,real_inner_smul_right,real_inner_smul_left,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at x y
  have pb : 0 < ‖B‖^2 ∨ B = 0 := by
    rcases eq_or_ne B 0 with h|h
    · exact .inr h
    · exact .inl (sq_pos_of_pos (norm_pos_iff.mpr h))
  rw [tiltL]
  unfold canStep at e f s
  rcases pb with bb|bb
  · linarith only [x,y,bb,big,q,e,f,s]
  · subst B
    simp at q x y ⊢
    linarith only [q,x,y,big,e,s,pos]


/-- In a centered solid, a two-edge chain R → A → B cannot cover all
vertices by walks of lengths 1, 3, 3 respectively from its three marks. -/
theorem escape133 {ι : Type} [Fintype ι] {v : ι → E} (h : Body (hull v))
    {r a b : ι} (nr : v r ≠ centroid (hull v)) (ra : edge v r a) (ab : edge v a b) :
    ∃ i, ¬edge v r i ∧ ¬within v a i 3 ∧ ¬within v b i 3 := by
  have pos : 0 < ‖V v r‖^2 := sq_pos_of_pos (norm_sub_pos_iff.mpr nr)
  rcases le_total (25 * ‖V v a‖^2) (11 * ‖V v r‖^2) with small|big
  · let u := V v r + (2:ℝ) • V v a
    obtain ⟨i,low⟩ := opposite h u r
    change inner ℝ u (V v r) ≤ -3 * inner ℝ u (V v i) at low
    have fail (p : within v a i 4) : False := by
      have cut := smallTilt ra pos small
      have endpt := capFour p.walk u
      change -inner ℝ u (V v i) ≤ 18750/9947 * ‖V v a‖^2 -
        25/29 * inner ℝ u (V v a) + 6/29 * ‖u‖^2 at endpt
      unfold u at endpt low
      linarith only [endpt,low,cut]
    exact ⟨i,fun s => (directTilt ra pos s).not_ge low,
      fun p => fail (p.pad (by decide)),fun p => fail ⟨b,ab,p⟩⟩
  · let u := tilt (V v a) (V v b)
    obtain ⟨i,low⟩ := opposite h u a
    change inner ℝ u (V v a) ≤ -3 * inner ℝ u (V v i) at low
    obtain ⟨p,q⟩ := tiltGap ab (by linarith only [big,pos])
    refine ⟨i,fun s => (bigTilt ra ab pos big s).not_ge low,?_,?_⟩
    · intro path
      have key := lt_of_le_of_lt (direct3 path.walk u) p
      change -inner ℝ u (V v i) < inner ℝ u (V v a) / 3 at key
      linarith only [low,key]
    · intro path
      have key := lt_of_le_of_lt (shift3 path.walk u) q
      change -inner ℝ u (V v i) < inner ℝ u (V v a) / 3 at key
      linarith only [low,key]

end V13
