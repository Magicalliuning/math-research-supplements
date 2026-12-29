import Phase
import Encode
import Exterior
import Sharp
open Matrix Zeta2
open scoped ComplexOrder Kronecker
namespace Wave.Cube
noncomputable section

theorem cube_combined {X Y : Coord} (hx : ValidX X) (hy : ValidX Y)
    (h : reversed (xx X) (xx Y)) :
    make X goalK + turn (make Y goalK) =
      (4*(red (tensorD X)+turn (red (tensorD Y))).trace) • (1:Op) -
      (8:ℂ) • (red (tensorD X)+turn (red (tensorD Y))) := by
  rw [ev_target hx,ev_target hy,turn_add,turn_sub,turn_scale,turn_scale,turn_one,
    trace_add,turn_trace,mul_add,add_smul,smul_add]
  have e := cancellation h
  rw [← neg_eq_of_add_eq_zero_right e]
  abel

theorem ext_recover {Q : Op} {v : I3 → Vec} (hv : Frame Q v)
    (ht : Q.trace = 3) :
    let T := wedge v
    make (encodeT T) goalK + turn (make (encodeT (swapT T)) goalK) =
    (16:ℝ) • ((3:ℝ) • (1:Op) - (2:ℝ) • Q) := by
  dsimp only
  have h := wedge_skew v
  have hxy : reversed (xx (encodeT (wedge v))) (xx (encodeT (swapT (wedge v)))) := by
    rw [encode_x h, encode_x h.swap]
    exact column_swap h
  rw [cube_combined (enc_valid h) (enc_valid h.swap) hxy,
    encode_slice h,encode_slice h.swap,wedge_red hv,trace_smul,ht]
  ext i j
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,Complex.real_smul]
  push_cast
  ring

theorem complement_sep (hs : Unif goalK) {Q : Op}
    (hh : Q.IsHermitian) (hp : Q*Q=Q) (hr : Q.rank=3) :
    Sep ((3:ℝ) • (1:Op) - (2:ℝ) • Q) := by
  obtain ⟨v,hv⟩ := frame hh hp hr
  have ht : Q.trace = 3 := by rw [trace_rank hh hp,hr]; norm_num
  have hm := wedge_skew v
  apply inverse_scale (by norm_num : (0:ℝ)<16)
  rw [← ext_recover hv ht]
  exact Sep.add (hs _ (enc_valid hm)) (flip_sep (hs _ (enc_valid hm.swap)))

theorem end_six (hs : Unif goalK) : AllSep 6 2 := by
  intro P hh hp hr
  have h := complement_sep hs (isHermitian_one.sub hh) (compl_idem hp) (compl_rank_six hh hp hr)
  convert h using 1
  module
end
end Wave.Cube
namespace Wave
noncomputable section
theorem sep_reduce {m : ℕ} {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (hu : 0 < u)
    (h : AllSep m u) : AllSep m t := by
  intro P hh hp hr
  have ha : 0 ≤ t/u := div_nonneg ht hu.le
  have hb : 0 ≤ 1-t/u := sub_nonneg.mpr ((div_le_one hu).mpr htu)
  have e : 1 + t • P = (1-t/u) • (1:Op) + (t/u) • (1+u • P) := by
    rw [sub_smul,one_smul,smul_add,smul_smul,div_mul_cancel₀ _ hu.ne']
    abel
  rw [e]
  exact Sep.add (Sep.scale hb sep_one) (Sep.scale ha (h _ hh hp hr))
end
end Wave
#print axioms Wave.Cube.ext_recover
#print axioms Wave.Cube.end_six

