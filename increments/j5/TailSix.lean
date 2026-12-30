import EffectSpectra
import FullArc
/-! A direct application of both closed spectral arcs. For the face with
six equal smallest entries, any missed contact requires three elevated top
entries and at least three negative witness eigenvalues. -/
noncomputable section
open Matrix
open scoped Real
namespace Qutrit.TailSix
open U117 U126

def triple (a b d : ℝ) : Spec :=
  fun i => if i.val = 0 then 1+a else if i.val = 1 then 1+b else if i.val = 2 then 1+d else 1

theorem gram (a b d : ℝ) (z : V) :
    z ⬝ᵥ (H (triple a b d) 5 6 *ᵥ z) =
      2*(z 0^2 + z 1^2 + z 2^2 - a*z 0*z 1 - b*z 0*z 2 - d*z 1*z 2) := by
  norm_num [H,triple,mulVec,dotProduct,Fin.sum_univ_succ]
  ring!

theorem triple_test {a b d : ℝ} (ha : b ≤ a) (hb : d ≤ b) (hd : 0 ≤ d) :
    Feasible (triple a b d) ↔ a^2+b^2+d^2+a*b*d ≤ 4 := by
  have h1 := hd.trans hb
  have h0 := h1.trans ha
  have heq : H (triple a b d) 6 5 = H (triple a b d) 5 6 := by norm_num [H,triple]
  constructor
  · intro h
    have hu := (psd_iff h.2.2.1.1).mp h.2.2.1
    have hq (s t r : ℝ) : 0 ≤ 2*(s^2+t^2+r^2-a*s*t-b*s*r-d*t*r) := by
      have q := hu ![s,t,r]
      rw [gram] at q
      exact q
    have haa : a ≤ 2 := by linarith [hq 1 1 0]
    have hf : 0 ≤ 4-a^2 := by nlinarith
    rcases hf.eq_or_lt with hfa|hfa
    · have ha2 : a = 2 := by nlinarith
      have hu' := hq 1 1 ((b+d)/2)
      rw [ha2] at hu'
      nlinarith
    · have hh := hq (2*b+a*d) (2*d+a*b) (4-a^2)
      apply le_of_mul_le_mul_left _ hfa
      linarith only [hh]
  · intro hc
    have hprod := mul_nonneg (mul_nonneg h0 h1) hd
    have h2 : 0 ≤ 4-a^2 := by nlinarith [sq_nonneg b,sq_nonneg d]
    have hp : (H (triple a b d) 5 6).PosSemidef := by
      apply (psd_iff (H_symm ..)).mpr
      intro z
      rw [gram]
      rcases h2.eq_or_lt with h|h
      · have he : a = 2 := by nlinarith
        have hb0 : b = 0 := by nlinarith [sq_nonneg d]
        have hd0 : d = 0 := by linarith
        rw [he,hb0,hd0]
        nlinarith [sq_nonneg (z 0-z 1),sq_nonneg (z 2)]
      · apply nonneg_of_mul_nonneg_right _ h
        linarith only [mul_nonneg h.le (sq_nonneg (2*z 0-a*z 1-b*z 2)),
          sq_nonneg ((4-a^2)*z 1-(2*d+a*b)*z 2),
          mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg (z 2))]
    refine ⟨?_,?_,hp,heq.symm ▸ hp⟩
    · apply sorted <;> norm_num [triple] <;> linarith
    · intro i; fin_cases i <;> norm_num [triple] <;> linarith

theorem triple_price (a b d : ℝ) (w : Spec) :
    price (triple a b d) w = total w + a*w 0 + b*w 1 + d*w 2 := by
  norm_num [price,total,triple,Fin.sum_univ_succ]
  ring!

theorem third_negative {a b d : ℝ} (ha : b ≤ a) (hb : d ≤ b) (hd : 0 ≤ d)
    (hx : Feasible (triple a b d)) {w : Spec} {V : Frame} (hv : Unitary V)
    (ho : Monotone w) (hw : total w = 1) (hp : Block V w)
    (hn : price (triple a b d) w < 0) : w 2 < 0 := by
  have h1 := hd.trans hb
  have ht := (triple_test ha hb hd).mp hx
  have hq : a^2+b^2 ≤ 4 := by
    linarith [sq_nonneg d,mul_nonneg (mul_nonneg (h1.trans ha) h1) hd]
  have he := full_arc a b ha h1 hq
  have hh : 0 ≤ price (arc a b) w :=
    (spectral_iff ((arc_feasible a b ha h1).mpr hq)).mp he V w hv ho hw hp
  rw [arc_price] at hh
  rw [triple_price] at hn
  by_contra! h
  linarith [mul_nonneg hd h]

#print axioms triple_test
#print axioms third_negative
end Qutrit.TailSix

namespace Qutrit.TailSix
open U117 U126

theorem flat23 {a b d : ℝ} (hx : Feasible (triple a b d)) (he : d = b) :
    ASep (triple a b d) := by
  apply curve126 hx
  · norm_num [triple,he]
  · norm_num [triple]

theorem third_nonzero {a b d : ℝ} (hx : Feasible (triple a b d))
    (hd : 0 ≤ d) (hn : ¬ ASep (triple a b d)) : 0 < d := by
  refine hd.lt_of_ne fun he => hn (last_seven hx ?_)
  norm_num [triple,← he]

theorem flat_range {a b : ℝ} (ha : b ≤ a) (hb : 0 ≤ b) :
    Feasible (triple a b b) ↔ a + b^2 ≤ 2 := by
  rw [triple_test ha le_rfl hb]
  have hp : 0 < a+2 := by linarith
  constructor
  · intro h
    apply le_of_mul_le_mul_left _ hp
    linarith
  · intro h
    linarith [mul_le_mul_of_nonneg_left h hp.le]

def Completion (a b : ℝ) : Prop :=
  ∀ x : Spec, Antitone x → x 0 = 1+a → x 1 = 1+b → x 8 = 1 → Feasible x ∧ ASep x

theorem common_psd {a b : ℝ} (ha : b ≤ a) (hb : 0 ≤ b) (hc : a+b^2 ≤ 2)
    {x : Spec} (ho : Antitone x) (hx : x 0 = 1+a) (hy : x 1 = 1+b) (hz : x 8 = 1)
    {i j : Fin 9} (hi : 1 ≤ i) :
    (H x i j).PosSemidef := by
  have hf := (flat_range ha hb).mpr hc
  apply (psd_iff (H_symm ..)).mpr
  intro z
  let u : V := fun k => |z k|
  have h := (psd_iff hf.2.2.1.1).mp hf.2.2.1 u
  rw [gram] at h
  unfold u at h
  rw [sq_abs,sq_abs,sq_abs] at h
  have hg (k : Fin 9) : 1 ≤ x k := by rw [← hz]; exact ho (Fin.le_last k)
  have h3 := ho (show (1 : Fin 9) ≤ 2 by decide)
  have h4 := ho (show (2 : Fin 9) ≤ 4 by decide)
  have h7 := ho (show (0 : Fin 9) ≤ 7 by decide)
  have hi' := ho hi
  have hp (p q r s : ℝ) (hp : 0 ≤ p) (hq : p ≤ q) :
      p*r*s ≤ q * |r| * |s| := by
    rw [mul_assoc,mul_assoc,← abs_mul]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hp).trans
      (mul_le_mul_of_nonneg_right hq (abs_nonneg _))
  have hp1 := hp (x 0 - x 7) a (z 0) (z 1) (sub_nonneg.mpr h7) (by linarith [hg 7])
  have hp2 := hp (x 1 - x i) b (z 0) (z 2) (sub_nonneg.mpr hi') (by linarith [hg i])
  have hp3 := hp (x 2 - x 4) b (z 1) (z 2) (sub_nonneg.mpr h4) (by linarith [hg 4])
  have he : z ⬝ᵥ (H x i j *ᵥ z) = 2*(x 8*z 0^2 + x j*z 1^2 + x 3*z 2^2 -
      (x 0-x 7)*z 0*z 1 - (x 1-x i)*z 0*z 2 - (x 2-x 4)*z 1*z 2) := by
    simp [H,mulVec,dotProduct,Fin.sum_univ_succ]; ring!
  rw [he,hz]
  linarith only [h,hp1,hp2,hp3,mul_le_mul_of_nonneg_right (hg j) (sq_nonneg (z 1)),
    mul_le_mul_of_nonneg_right (hg 3) (sq_nonneg (z 2))]

theorem completion_iff {a b : ℝ} (ha : b ≤ a) (hb : 0 ≤ b) :
    Completion a b ↔ a+b^2 ≤ 2 := by
  constructor
  · intro h
    have ho : Antitone (triple a b b) := by
      apply sorted <;> norm_num [triple] <;> linarith
    exact (flat_range ha hb).mp (h (triple a b b) ho rfl rfl rfl).1
  · intro h x ho hx hy hz
    have hf : Feasible x :=
      ⟨ho, fun i => (show 0 ≤ x 8 by linarith).trans (ho (Fin.le_last i)),
        common_psd ha hb h ho hx hy hz (by decide),
        common_psd ha hb h ho hx hy hz (by decide)⟩
    have hb1 : b ≤ 1 := by nlinarith
    exact ⟨hf,three_values hf (by linarith) (by linarith)
      (by rw [hx,hy,hz]; linarith)⟩

#print axioms completion_iff
end Qutrit.TailSix

namespace Qutrit.TailSix
open U117 U126

theorem range_failure {a b d : ℝ} (ha : b ≤ a) (hb : d ≤ b) (hd : 0 ≤ d)
    (hx : Feasible (triple a b d)) (hn : ¬ ASep (triple a b d)) :
    0 < d ∧ d < b ∧ 2 < a+b^2 ∧ a^2+b^2 < 4 ∧
    ∃ (V : Frame) (w : Spec), Unitary V ∧ Monotone w ∧ total w = 1 ∧ Block V w ∧
      w 2 < 0 ∧ price (triple a b d) w < 0 := by
  have h0 := third_nonzero hx hd hn
  have h1 := hb.lt_of_ne (fun e => hn (flat23 hx e))
  have h2 : 2 < a+b^2 := by
    by_contra! hc
    have hu : b ≤ 1 := by nlinarith
    exact hn (three_values hx (by norm_num [triple])
      (by norm_num [triple]; linarith) (by norm_num [triple]; linarith))
  have h3 := (triple_test ha hb hd).mp hx
  have h4 : a^2+b^2 < 4 := by
    linarith [sq_pos_of_pos h0,mul_nonneg (mul_nonneg ((hd.trans hb).trans ha) (hd.trans hb)) hd]
  obtain ⟨V,w,hv,ho,hw,hbl,hneg⟩ := spectral_bad hx hn
  exact ⟨h0,h1,h2,h4,V,w,hv,ho,hw,hbl,third_negative ha hb hd hx hv ho hw hbl hneg,hneg⟩

#print axioms range_failure
end Qutrit.TailSix
