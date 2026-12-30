import Six

open Set
noncomputable section
namespace V13

theorem shift3 : Bound 3 (21/25) (3/4) (21/64) := by
  have h1 : Bound 1 (2/3) (1/2) (3/32) :=
    transfer (8/3) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (24/35) (3/7) (9/56) :=
    transfer (8/5) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (21/25) (3/4) (21/64) :=
    transfer (24/25) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact @h3

def tilt (A B : E) := A + (1/4:ℝ) • B

theorem tiltL (A B : E) :
    inner ℝ (tilt A B) A = ‖A‖^2 + inner ℝ A B / 4 := by
  rw [tilt,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_comm A B]
  ring
theorem tiltR (A B : E) :
    inner ℝ (tilt A B) B = inner ℝ A B + ‖B‖^2 / 4 := by
  rw [tilt,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  ring
theorem tiltSq (A B : E) :
    ‖tilt A B‖^2 = ‖A‖^2 + inner ℝ A B / 2 + ‖B‖^2/16 := by
  rw [tilt,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<1/4)]
  ring

theorem tiltGap {A B : E} (edge : canStep A B) (pos : 0 < ‖A‖^2) :
    21/40*‖A‖^2 - 3/4*inner ℝ (tilt A B) A + 21/40*‖tilt A B‖^2 <
        inner ℝ (tilt A B) A/3 ∧
    21/25*‖B‖^2 - 3/4*inner ℝ (tilt A B) B + 21/64*‖tilt A B‖^2 <
        inner ℝ (tilt A B) A/3 := by
  have bnd : ‖B‖^2 ≤ ‖A‖^2 := by
    have z := sq_nonneg ‖A-B‖
    rw [norm_sub_sq_real] at z
    unfold canStep at edge
    linarith
  unfold canStep at edge
  rw [tiltL,tiltR,tiltSq]
  constructor <;> linarith only [edge,bnd,pos,sq_nonneg ‖B‖]

theorem escape {ι : Type} [Fintype ι] {v : ι → E} (h : Body (hull v)) {a b : ι}
    (ne : v a ≠ centroid (hull v)) (edge : edge v a b) :
    ∃ i, ¬Walk (hull v) (centroid (hull v)) 3 (v a) (v i) ∧
         ¬Walk (hull v) (centroid (hull v)) 3 (v b) (v i) := by
  let u := tilt (V v a) (V v b)
  have pos : 0 < ‖V v a‖^2 := sq_pos_of_pos (norm_sub_pos_iff.mpr ne)
  obtain ⟨j,low⟩ := opposite h u a
  obtain ⟨gap1,gap2⟩ := tiltGap edge pos
  change inner ℝ u (V v a) ≤ -3*inner ℝ u (V v j) at low
  unfold u at low; unfold V at gap1 gap2 low
  refine ⟨j,fun p => ?_,fun p => ?_⟩
  · have key := lt_of_le_of_lt (direct3 p _) gap1
    linarith only [low,key]
  · have key := lt_of_le_of_lt (shift3 p _) gap2
    linarith only [low,key]

end V13
