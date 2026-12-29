import ScalarSlope
import Mathlib.Analysis.Convex.Slope

/- A comparison principle with a continuous part and a monotone part.
The latter need not be continuous. A left comparison at a single point
may use a different differentiable function at each point. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
namespace Wang.Strip
variable {a b m : ℝ} {f g : ℝ → ℝ}

lemma positive_step {t v : ℝ} (ha : a < t) (hv : 0 < v)
    (hf : HasDerivAt f v t) :
    ∃ y ∈ Ico a t, f y < f t := by
  have hs : ∀ᶠ y in 𝓝[<] t, 0 < slope f t y :=
    (hf.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)).eventually (eventually_gt_nhds hv)
  obtain ⟨y,hy,hl⟩ := ((show ∀ᶠ y in 𝓝[<] t, y ∈ Ico a t from Ico_mem_nhdsLT ha).and hs).exists
  rw [slope_def_field,div_pos_iff] at hl
  rcases hl with h|h
  · exact False.elim ((sub_neg.mpr hy.2).not_ge h.2.le)
  exact ⟨y,hy,sub_neg.mp h.1⟩

lemma compare (hab : a ≤ b) (hf : Continuous f) (hg : MonotoneOn g (Icc a b))
    (h : ∀ z ∈ Ioc a b, ∃ D : ℝ → ℝ, ∃ v : ℝ, 0 ≤ v ∧ HasDerivAt D v z ∧
      ∀ y ∈ Ico a z, D z - D y ≤ f z + g z - (f y + g y)) :
    f a + g a ≤ f b + g b := by
  rcases hab.eq_or_lt with h0|hp
  · rw [h0]
  by_contra! hbad
  let ε := (f a + g a - (f b + g b)) / (2*(b-a))
  have he : 0 < ε := div_pos (sub_pos.mpr hbad) (by linarith)
  let H := fun x => f x + g x + ε*x
  have hH : H b < H a := by
    have hm : ε * (2*(b-a)) = f a + g a - (f b + g b) :=
      div_mul_cancel₀ _ (by linarith)
    unfold H; linarith
  let T := {x | x ∈ Icc a b ∧ H x ≤ H b}
  have ht : b ∈ T := ⟨right_mem_Icc.mpr hab,le_rfl⟩
  have hn : T.Nonempty := ⟨b,ht⟩
  have hl : BddBelow T := ⟨a,fun _ hx => hx.1.1⟩
  let z := sInf T
  have hz : z ∈ Icc a b :=
    ⟨le_csInf hn (fun _ hx => hx.1.1),csInf_le hl ht⟩
  have hz' : H z ≤ H b := by
    have hc : Continuous (fun x => f x + g z + ε*x) := by fun_prop
    apply ContinuousWithinAt.closure_le (csInf_mem_closure hn hl)
      hc.continuousWithinAt continuousWithinAt_const
    intro y hy
    have hzy : z ≤ y := csInf_le hl hy
    refine le_trans ?_ hy.2
    unfold H
    exact add_le_add (add_le_add le_rfl (hg hz hy.1 hzy)) le_rfl
  have haz : a < z := hz.1.lt_of_ne (fun e => hH.not_ge (e.symm ▸ hz' : H a ≤ H b))
  obtain ⟨D,v,hv,hd,hdiff⟩ := h z ⟨haz,hz.2⟩
  have hD : HasDerivAt (fun x => D x + ε*x) (v+ε) z := by
    exact (hd.add ((hasDerivAt_id' z).const_mul ε)).congr_deriv (by simp)
  obtain ⟨y,hy,hy'⟩ := positive_step haz (by linarith : 0 < v+ε) hD
  have hyt : y ∈ T := by
    refine ⟨⟨hy.1,hy.2.le.trans hz.2⟩,le_trans ?_ hz'⟩
    unfold H
    linarith [hdiff y hy]
  exact hy.2.not_ge (csInf_le hl hyt)

lemma compare_continuous (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ z ∈ Ioc a b, ∃ D : ℝ → ℝ, HasDerivAt D 0 z ∧
      ∀ y ∈ Ico a z, D z - D y ≤ f z - f y) :
    f a ≤ f b := by
  suffices f a + 0 ≤ f b + 0 by simpa
  apply compare (g := fun _ => 0) hab hf (fun _ _ _ _ _ => le_rfl)
  intro z hz
  obtain ⟨D,hd,hh⟩ := h z hz
  exact ⟨D,0,le_rfl,hd,fun y hy => by simpa using hh y hy⟩

def frozen (g f : ℝ → ℝ) (z x : ℝ) := primitive (fun y => g y * f y) x - g z * primitive f x
def balance (g f : ℝ → ℝ) (x : ℝ) := frozen g f x x

lemma balance_cont (hg : Continuous g) (hf : Continuous f) : Continuous (balance g f) :=
  (primitive_cont (hg.mul hf)).sub (hg.mul (primitive_cont hf))

lemma frozen_zero (hg : Continuous g) (hf : Continuous f) (z : ℝ) :
    HasDerivAt (frozen g f z) 0 z := by
  have hh := (primitive_deriv (hg.mul hf) z).sub ((primitive_deriv hf z).const_mul (g z))
  exact hh.congr_deriv (by simp)

lemma balance_step (g f : ℝ → ℝ) (y z : ℝ) :
    balance g f z - balance g f y =
      frozen g f z z - frozen g f z y + (g y - g z)*primitive f y := by
  unfold balance frozen
  ring

lemma balance_mono (hg : Continuous g) (hf : Continuous f) (hd : AntitoneOn g (Icc a b))
    (hp : ∀ x ∈ Icc a b, 0 ≤ primitive f x) :
    MonotoneOn (balance g f) (Icc a b) := by
  intro x hx y hy hxy
  apply compare_continuous hxy (balance_cont hg hf)
  intro z hz
  refine ⟨frozen g f z,frozen_zero hg hf z,?_⟩
  intro t ht
  have ht' : t ∈ Icc a b := ⟨hx.1.trans ht.1,ht.2.le.trans (hz.2.trans hy.2)⟩
  have hz' : z ∈ Icc a b := ⟨ht'.1.trans ht.2.le,hz.2.trans hy.2⟩
  rw [balance_step]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hd ht' hz' ht.2.le)) (hp t ht'))

end Wang.Strip
