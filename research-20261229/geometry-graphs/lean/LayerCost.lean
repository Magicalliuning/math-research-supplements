import LayerEdits
import LayerBessel

/-! A scale-free bound on the total influence of a component threshold.
It costs only the mass of the very next layer. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n : ℕ} {R W : Edges n}

def fee (t : ℝ) := (2:ℝ)^19*(t+32)
lemma fee_pos {t : ℝ} (ht : 0 ≤ t) : 0 < fee t := by unfold fee; positivity

lemma fee_small {L k a b z t : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hl : 0 ≤ L) (hu : L ≤ 8*k)
    (hk : k^2*a ≤ (2^16*(t+32))^2)
    (hz : 0 ≤ -z) (hi : -z ≤ L*b) (hv : z^2 ≤ L*a) :
    z^2 ≤ fee t * sqrt L * b := by
  have hh : L^2*a ≤ (fee t)^2 := by
    unfold fee
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 2) ha,hk]
  have hp : L*(-z) ≤ fee t * sqrt L := by
    apply (pow_le_pow_iff_left₀ (mul_nonneg hl hz)
      (mul_nonneg (fee_pos ht).le (sqrt_nonneg _)) (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow (fee t),sq_sqrt hl]
    linarith only [mul_le_mul_of_nonneg_left hh hl,
      mul_le_mul_of_nonneg_left hv (sq_nonneg L)]
  linarith only [mul_le_mul_of_nonneg_right hp hb,mul_le_mul_of_nonneg_right hi hz]

lemma thin_fee (s : Fin n) (W R : Edges n) {t : ℝ} (ht : 0 ≤ t)
    (hl : (∑ e ∈ R, drop components W e) ≤ 8*components W) :
    total R W (level components t) ^ 2 ≤
      fee t * sqrt (∑ e ∈ R, drop components W e) * avg R W (strip components t) := by
  obtain ⟨hz,hi,hv⟩ := (region_law s).layer_bound drop_values t R W
  exact fee_small ht (mark_bounds R W _).1 (mark_bounds R W _).1
    (sum_nonneg fun _ _ => ((region_law s).range _ _).1) hl (rare_level W R ht hl) hz hi hv

lemma sq_tan {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : z^2 ≤ a*b)
    (u : ℝ) : 2*u*z ≤ a + u^2*b := by
  rcases hb.eq_or_lt with hb|hb
  · rw [← hb] at hz ⊢
    rw [show z = 0 by nlinarith only [hz,sq_nonneg z]]
    simpa using ha
  apply le_of_mul_le_mul_right _ hb
  linarith only [sq_nonneg (z-u*b),hz]

lemma fee_combine {u D k l x y v w b : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hd : 0 ≤ D) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hx : x^2 ≤ D * sqrt (8*k) * v)
    (hy : y^2 ≤ D * sqrt (8*l) * w)
    (he : v+w=2*b) :
    2*sqrt (8*k)*(2*u*(x+y)) ≤
      D*(32*k-8*(k-l)) + 2*sqrt (8*k)*(u^2*(2*b)) := by
  have ha := sq_tan (mul_nonneg hd (sqrt_nonneg _)) hv hx u
  have hb := sq_tan (mul_nonneg hd (sqrt_nonneg _)) hw hy u
  have hi : 2*sqrt (8*k)*sqrt (8*l) ≤ 8*k+8*l := by
    linarith only [sq_nonneg (sqrt (8*k)-sqrt (8*l)),
      sq_sqrt (by positivity : 0 ≤ 8*k),sq_sqrt (by positivity : 0 ≤ 8*l)]
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add ha hb) (sqrt_nonneg (8*k)),
    mul_le_mul_of_nonneg_left hi hd,congrArg (D * ·) (sq_sqrt (by positivity : 0 ≤ 8*k))]

lemma fee_finish {z m k D b : ℝ} (hm : 1 < m) (hk : 0 < k)
    (hd : 0 ≤ D) (hb : 0 < b)
    (hh : ∀ u : ℝ, 2*sqrt (8*k)*(2*u*(2*(m-1)*z)) ≤
      D*(32*m*k-64*k) + m*(2*sqrt (8*k)*(u^2*(2*b)))) :
    z^2 ≤ D * sqrt (8*k) * b := by
  have hs := sqrt_pos.2 (by positivity : 0 < 8*k)
  have h (u : ℝ) : 2*u*((m-1)*z) ≤ D*(m-2)*sqrt (8*k) + u^2*(m*b) := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [hh u, congrArg (fun x => D*(m-2)*x) (sq_sqrt (by positivity : 0 ≤ 8*k))]
  have he := h (((m-1)*z)/(m*b))
  have hmp : 0 < m := by linarith
  field_simp at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (sub_pos.mpr hm))
  linarith only [he,show 0 ≤ D*sqrt (8*k)*b by positivity]

#print axioms thin_fee
#print axioms fee_finish
end OMA.S_half_connected_spanning_subgraphs.CutFlower
