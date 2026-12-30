import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Complex
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Real stability of multiaffine polynomials via subset tables

Self-contained multiaffine polynomial calculus for finite variable sets `V`.
Representing a multiaffine polynomial as `Finset V → ℝ` makes partial
derivatives, shifts `1 + ∂_i`, and bond operators `1 - w ∂_i ∂_j` one-line
definitions, giving a short elementary proof of stability preservation and
the bivariate Rayleigh inequality.

Prepared by Liuning Peng (@Magicalliuning) with Antigravity.
Method follows the standard Borcea-Brändén / optional-mark stability argument
as used in D. Titov (physics-commons #1068) and S. Schubr (Zenodo 25646400).
-/

namespace ForestStability

abbrev MPoly (V : Type*) := Finset V → ℝ

variable {V : Type*} [Fintype V] [DecidableEq V]

def eval (P : MPoly V) (z : V → ℂ) : ℂ :=
  ∑ S : Finset V, (P S : ℂ) * ∏ v ∈ S, z v

def evalR (P : MPoly V) (r : V → ℝ) : ℝ :=
  ∑ S : Finset V, P S * ∏ v ∈ S, r v

def IsStable (P : MPoly V) : Prop :=
  ∀ z : V → ℂ, (∀ v, 0 < (z v).im) → eval P z ≠ 0

def coef0 (i : V) (P : MPoly V) : MPoly V :=
  fun S => if i ∈ S then 0 else P S

def pderiv (i : V) (P : MPoly V) : MPoly V :=
  fun S => if i ∈ S then 0 else P (insert i S)

def shift1 (i : V) (P : MPoly V) : MPoly V :=
  fun S => P S + pderiv i P S

def bond (w : ℝ) (i j : V) (P : MPoly V) : MPoly V :=
  fun S => P S - w * pderiv i (pderiv j P) S

omit [DecidableEq V] in
lemma eval_ofReal (P : MPoly V) (r : V → ℝ) :
    eval P (fun v => (r v : ℂ)) = (evalR P r : ℂ) := by
  simp [eval, evalR]

lemma eval_zero_coord_update (P : MPoly V) (i : V)
    (h : ∀ S, i ∈ S → P S = 0) (z : V → ℂ) (x : ℂ) :
    eval P (Function.update z i x) = eval P z := by
  unfold eval
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S
  · simp [h S hi]
  · congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    have hvi : v ≠ i := fun eq => hi (eq ▸ hv)
    simp [Function.update, hvi]

lemma eval_coef0_update (P : MPoly V) (i : V) (z : V → ℂ) (x : ℂ) :
    eval (coef0 i P) (Function.update z i x) = eval (coef0 i P) z :=
  eval_zero_coord_update _ i (fun S hS => by simp [coef0, hS]) z x

lemma eval_pderiv_update (P : MPoly V) (i : V) (z : V → ℂ) (x : ℂ) :
    eval (pderiv i P) (Function.update z i x) = eval (pderiv i P) z :=
  eval_zero_coord_update _ i (fun S hS => by simp [pderiv, hS]) z x

lemma eval_split (P : MPoly V) (i : V) (z : V → ℂ) :
    eval P z = eval (coef0 i P) z + z i * eval (pderiv i P) z := by
  classical
  have hsum :
      eval P z =
        ∑ S ∈ Finset.univ.filter (fun S : Finset V => i ∉ S), (P S : ℂ) * ∏ v ∈ S, z v +
        ∑ S ∈ Finset.univ.filter (fun S : Finset V => i ∈ S), (P S : ℂ) * ∏ v ∈ S, z v := by
    unfold eval
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset V => i ∈ S) _).symm.trans
      (add_comm _ _)
  rw [hsum]
  congr 1
  · unfold eval coef0
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => by by_cases hi : i ∈ S <;> simp [hi]
  · rw [eval, Finset.mul_sum]
    have h1 :
        ∑ S ∈ Finset.univ.filter (fun S : Finset V => i ∈ S), (P S : ℂ) * ∏ v ∈ S, z v =
        ∑ S ∈ Finset.univ.filter (fun S : Finset V => i ∉ S),
          (P (insert i S) : ℂ) * ∏ v ∈ insert i S, z v := by
      refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
      · intro S _
        simp
      · intro S₁ hS₁ S₂ hS₂ heq
        have hi1 : i ∈ S₁ := (Finset.mem_filter.mp hS₁).2
        have hi2 : i ∈ S₂ := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, heq]
      · intro T hT
        have hi : i ∉ T := (Finset.mem_filter.mp hT).2
        exact ⟨insert i T, by simp, Finset.erase_insert hi⟩
      · intro S hS
        have hi : i ∈ S := (Finset.mem_filter.mp hS).2
        rw [Finset.insert_erase hi]
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hi : i ∈ S
    · simp [pderiv, hi]
    · simp only [pderiv, hi, ↓reduceIte, not_false_eq_true]
      rw [Finset.prod_insert hi]
      ring

lemma eval_update (P : MPoly V) (i : V) (z : V → ℂ) (x : ℂ) :
    eval P (Function.update z i x) = eval (coef0 i P) z + x * eval (pderiv i P) z := by
  rw [eval_split P i (Function.update z i x), eval_coef0_update, eval_pderiv_update,
    Function.update_self]

lemma eval_update₂ (P : MPoly V) {i j : V} (_hij : i ≠ j) (z : V → ℂ) (x y : ℂ) :
    eval P (Function.update (Function.update z i x) j y) =
      eval (coef0 i (coef0 j P)) z +
      x * eval (pderiv i (coef0 j P)) z +
      y * eval (coef0 i (pderiv j P)) z +
      x * y * eval (pderiv i (pderiv j P)) z := by
  rw [eval_update P j (Function.update z i x) y,
    eval_update (coef0 j P) i z x,
    eval_update (pderiv j P) i z x]
  ring

lemma eval_shift1 (P : MPoly V) (i : V) (z : V → ℂ) :
    eval (shift1 i P) z = eval P (Function.update z i (z i + 1)) := by
  have hlin : eval (shift1 i P) z = eval P z + eval (pderiv i P) z := by
    simp [shift1, eval, add_mul, Finset.sum_add_distrib]
  rw [hlin, eval_split P i z, eval_update P i z (z i + 1)]
  ring

lemma IsStable.shift1 {P : MPoly V} (hP : IsStable P) (i : V) : IsStable (shift1 i P) := by
  intro z hz
  rw [eval_shift1]
  refine hP _ fun v => ?_
  by_cases hv : v = i
  · subst hv; simp [hz v]
  · simp [Function.update, hv, hz v]

lemma eval_bond (P : MPoly V) (w : ℝ) (i j : V) (z : V → ℂ) :
    eval (bond w i j P) z = eval P z - (w : ℂ) * eval (pderiv i (pderiv j P)) z := by
  simp [bond, eval, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

omit [Fintype V] in
lemma pderiv_pderiv_zero_coord (P : MPoly V) {i j : V} :
    (∀ S, i ∈ S → pderiv i (pderiv j P) S = 0) ∧
    (∀ S, j ∈ S → pderiv i (pderiv j P) S = 0) := by
  constructor
  · intro S hS; simp [pderiv, hS]
  · intro S hS
    simp only [pderiv]
    split_ifs with hi hji
    · rfl
    · rfl
    · exact (hji (Finset.mem_insert_of_mem hS)).elim

omit [Fintype V] in
lemma coef0_pderiv_zero_coord {i j : V} (Q : MPoly V)
    (hQ : ∀ S, j ∈ S → Q S = 0) :
    (∀ S, i ∈ S → coef0 i Q S = 0) ∧ (∀ S, j ∈ S → coef0 i Q S = 0) ∧
    (∀ S, i ∈ S → pderiv i Q S = 0) ∧ (∀ S, j ∈ S → pderiv i Q S = 0) := by
  refine ⟨fun S hS => by simp [coef0, hS], fun S hS => by simp [coef0, hQ S hS],
    fun S hS => by simp [pderiv, hS], fun S hS => ?_⟩
  simp only [pderiv]
  split_ifs with hi
  · rfl
  · exact hQ _ (Finset.mem_insert_of_mem hS)

private lemma im_neg_div_nonneg {w : ℝ} (hw : 0 ≤ w) {u : ℂ} (hu : 0 < u.im) :
    0 ≤ (-(w : ℂ) / u).im := by
  have hsq : 0 < Complex.normSq u := Complex.normSq_pos.mpr (fun h => by simp [h] at hu)
  have heq : (-(w : ℂ) / u).im = w * u.im / Complex.normSq u := by
    rw [div_eq_mul_inv, Complex.inv_def]
    simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [heq]
  positivity

private lemma bivar_root_im_nonneg
    {a b c d : ℂ} (hd : d ≠ 0)
    (hno : ∀ x y : ℂ, 0 < x.im → 0 < y.im → a + b * x + c * y + d * x * y ≠ 0) :
    0 ≤ (c / d).im := by
  by_contra hlt
  push Not at hlt
  set t : ℝ := -(c / d).im with ht_def
  have ht : 0 < t := by linarith
  set K : ℂ := (b * c - a * d) / (d * d) with hK_def
  set M : ℝ := ‖b / d‖ with hM_def
  set T : ℝ := M + ‖K‖ / t + 1 with hT_def
  have hTM : 1 ≤ T - M := by
    have : 0 ≤ ‖K‖ / t := by positivity
    linarith
  have hTpos : 0 < T := by
    have : 0 ≤ M := norm_nonneg _
    linarith
  let y : ℂ := Complex.I * T
  have hyim : 0 < y.im := by simp [y, hTpos]
  have hyb_norm : T - M ≤ ‖y + b / d‖ := by
    have hnorm_y : ‖y‖ = T := by
      simp [y, abs_of_pos hTpos]
    have htri := norm_sub_norm_le y (-(b / d))
    simpa [sub_neg_eq_add, hnorm_y, hM_def] using htri
  have hyb_pos : 0 < ‖y + b / d‖ := by linarith
  have hyb_ne : y + b / d ≠ 0 := norm_pos_iff.mp hyb_pos
  have hdenom_eq : b + d * y = d * (y + b / d) := by field_simp [hd]; ring
  have hdenom_ne : b + d * y ≠ 0 := by rw [hdenom_eq]; exact mul_ne_zero hd hyb_ne
  let x : ℂ := -(a + c * y) / (b + d * y)
  have hzero : a + b * x + c * y + d * x * y = 0 := by
    have h1 : x * (b + d * y) = -(a + c * y) := div_mul_cancel₀ _ hdenom_ne
    linear_combination h1
  have hdiff : x + c / d = K / (y + b / d) := by
    rw [hK_def]
    dsimp only [x]
    have hlhs : -(a + c * y) / (b + d * y) + c / d = (b * c - a * d) / (d * (b + d * y)) := by
      rw [div_add_div _ _ hdenom_ne hd]
      rw [mul_comm (b + d * y) d]
      congr 1; ring
    rw [hlhs, hdenom_eq]
    field_simp [hd, hyb_ne]
  have hdiff_norm : ‖x + c / d‖ < t := by
    rw [hdiff, norm_div]
    have h1 : ‖K‖ < t * (T - M) := by
      have : ‖K‖ / t < T - M := by linarith
      calc ‖K‖ = t * (‖K‖ / t) := by field_simp [ht.ne']
        _ < t * (T - M) := mul_lt_mul_of_pos_left this ht
    have h2 : ‖K‖ < t * ‖y + b / d‖ := h1.trans_le (mul_le_mul_of_nonneg_left hyb_norm ht.le)
    exact (div_lt_iff₀ hyb_pos).mpr h2
  have him_abs : |(x + c / d).im| ≤ ‖x + c / d‖ := Complex.abs_im_le_norm _
  have him_gt : -t < (x + c / d).im := by linarith [neg_abs_le (x + c / d).im]
  have hxim : 0 < x.im := by
    simp only [Complex.add_im] at him_gt
    linarith [ht_def]
  exact hno x y hxim hyim hzero

theorem IsStable.bond {P : MPoly V} (hP : IsStable P) {w : ℝ} (hw : 0 ≤ w)
    {i j : V} (hij : i ≠ j) : IsStable (bond w i j P) := by
  intro z hz hzero
  rw [eval_bond] at hzero
  set a := eval (coef0 i (coef0 j P)) z
  set b := eval (pderiv i (coef0 j P)) z
  set c := eval (coef0 i (pderiv j P)) z
  set d := eval (pderiv i (pderiv j P)) z
  have hPz : eval P z = a + b * z i + c * z j + d * z i * z j := by
    have := eval_update₂ P hij z (z i) (z j)
    simp only [Function.update_eq_self] at this
    rw [this]; dsimp only [a, b, c, d]; ring
  have heq : a + b * z i + c * z j + d * z i * z j = (w : ℂ) * d := by
    rw [← hPz]; exact sub_eq_zero.mp hzero
  by_cases hd : d = 0
  · rw [hd, mul_zero, sub_zero] at hzero
    exact hP z hz hzero
  · have hno : ∀ x y : ℂ, 0 < x.im → 0 < y.im → a + b * x + c * y + d * x * y ≠ 0 := by
      intro x y hx hy hxy
      have hupd := eval_update₂ P hij z x y
      have : eval P (Function.update (Function.update z i x) j y) = 0 := by
        rw [hupd]; dsimp only [a, b, c, d] at hxy; linear_combination hxy
      refine hP (Function.update (Function.update z i x) j y) (fun v => ?_) this
      by_cases hvj : v = j
      · subst hvj; simpa using hy
      · by_cases hvi : v = i
        · subst hvi; simp [Function.update, hvj, hx]
        · simp [Function.update, hvj, hvi, hz v]
    have hcd : 0 ≤ (c / d).im := bivar_root_im_nonneg hd hno
    let u : ℂ := z i + c / d
    have huim : 0 < u.im := by simp [u]; linarith [hz i]
    have hu : u ≠ 0 := fun h => by simp [h] at huim
    let y' : ℂ := z j - (w : ℂ) / u
    have hy'im : 0 < y'.im := by
      have h := im_neg_div_nonneg hw huim
      have : y' = z j + (-(w : ℂ) / u) := by ring
      rw [this, Complex.add_im]
      linarith [hz j]
    have hval : eval P (Function.update z j y') = 0 := by
      have h1 := eval_update₂ P hij z (z i) y'
      have hupd_eq : Function.update (Function.update z i (z i)) j y' = Function.update z j y' := by
        simp [Function.update_eq_self]
      rw [hupd_eq] at h1
      rw [h1]
      have hcu : c + d * z i = d * u := by
        dsimp only [u]; field_simp [hd]; ring
      calc eval (coef0 i (coef0 j P)) z + z i * eval (pderiv i (coef0 j P)) z +
            y' * eval (coef0 i (pderiv j P)) z + z i * y' * eval (pderiv i (pderiv j P)) z
          = a + b * z i + (c + d * z i) * (z j - (w : ℂ) / u) := by
              dsimp only [a, b, c, d, y']; ring
        _ = (a + b * z i + c * z j + d * z i * z j) - (d * u) * ((w : ℂ) / u) := by
              rw [← hcu]; ring
        _ = (w : ℂ) * d - (w : ℂ) * d := by
              rw [heq]; congr 1; field_simp [hu]
        _ = 0 := sub_self _
    refine hP (Function.update z j y') (fun v => ?_) hval
    by_cases hv : v = j
    · subst hv; simpa using hy'im
    · simp [Function.update, hv, hz v]

theorem IsStable.bivar_rayleigh {P : MPoly V} (hP : IsStable P)
    {i j : V} (hij : i ≠ j) (r : V → ℝ) :
    let a := evalR (coef0 i (coef0 j P)) r
    let b := evalR (pderiv i (coef0 j P)) r
    let c := evalR (coef0 i (pderiv j P)) r
    let d := evalR (pderiv i (pderiv j P)) r
    d ≠ 0 → a * d ≤ b * c := by
  intro a b c d hd
  by_contra hlt
  push Not at hlt
  have hdiff : 0 < (a * d - b * c) / (d * d) := by
    have : 0 < a * d - b * c := by linarith
    have : 0 < d * d := mul_self_pos.mpr hd
    positivity
  let x : ℂ := (-(c / d) : ℝ) + Complex.I
  have hxim : 0 < x.im := by simp [x]
  let zε : ℝ → V → ℂ := fun ε v => (r v : ℂ) + (ε : ℂ) * Complex.I
  have hcont (Q : MPoly V) :
      Filter.Tendsto (fun ε : ℝ => eval Q (zε ε)) (nhds 0) (nhds (evalR Q r : ℂ)) := by
    rw [← eval_ofReal]
    unfold eval
    refine tendsto_finsetSum _ fun S _ => ?_
    refine Filter.Tendsto.const_mul _ ?_
    refine tendsto_finsetProd _ fun v _ => ?_
    have : Filter.Tendsto (fun ε : ℝ => (ε : ℂ)) (nhds 0) (nhds 0) :=
      Complex.continuous_ofReal.tendsto 0
    simpa [zε] using this.mul_const Complex.I |>.const_add (r v : ℂ)
  let aε : ℝ → ℂ := fun ε => eval (coef0 i (coef0 j P)) (zε ε)
  let bε : ℝ → ℂ := fun ε => eval (pderiv i (coef0 j P)) (zε ε)
  let cε : ℝ → ℂ := fun ε => eval (coef0 i (pderiv j P)) (zε ε)
  let dε : ℝ → ℂ := fun ε => eval (pderiv i (pderiv j P)) (zε ε)
  have hden_lim : Filter.Tendsto (fun ε : ℝ => cε ε + dε ε * x) (nhds 0)
      (nhds ((c : ℂ) + (d : ℂ) * x)) :=
    (hcont _).add ((hcont _).mul_const x)
  have hden_val : (c : ℂ) + (d : ℂ) * x = (d : ℂ) * Complex.I := by
    dsimp only [x]
    have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
    push_cast
    field_simp [hdc]
    ring
  have hden_ne : (c : ℂ) + (d : ℂ) * x ≠ 0 := by
    rw [hden_val]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hd) Complex.I_ne_zero
  have hy_lim : Filter.Tendsto (fun ε : ℝ => -(aε ε + bε ε * x) / (cε ε + dε ε * x)) (nhds 0)
      (nhds (-((a : ℂ) + (b : ℂ) * x) / ((c : ℂ) + (d : ℂ) * x))) :=
    (((hcont _).add ((hcont _).mul_const x)).neg).div hden_lim hden_ne
  have hy_im_val : (-((a : ℂ) + (b : ℂ) * x) / ((c : ℂ) + (d : ℂ) * x)).im =
      (a * d - b * c) / (d * d) := by
    rw [hden_val]
    have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
    have hsimp : -((a : ℂ) + (b : ℂ) * x) / ((d : ℂ) * Complex.I) =
        ((-(b / d) : ℝ) : ℂ) + (((a * d - b * c) / (d * d) : ℝ) : ℂ) * Complex.I := by
      dsimp only [x]
      push_cast
      field_simp [hdc, Complex.I_ne_zero]
      ring_nf
      simp [Complex.I_sq]
    rw [hsimp, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    norm_cast; ring
  have hy_im_lim :
      Filter.Tendsto (fun ε : ℝ => (-(aε ε + bε ε * x) / (cε ε + dε ε * x)).im)
        (nhds 0) (nhds ((a * d - b * c) / (d * d))) := by
    rw [← hy_im_val]
    exact (Complex.continuous_im.tendsto _).comp hy_lim
  have ev_den : ∀ᶠ ε : ℝ in nhds 0, cε ε + dε ε * x ≠ 0 :=
    hden_lim.eventually (isOpen_ne.mem_nhds hden_ne)
  have ev_im : ∀ᶠ ε : ℝ in nhds 0, 0 < (-(aε ε + bε ε * x) / (cε ε + dε ε * x)).im :=
    hy_im_lim.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds hdiff)
  have ev_both := ev_den.and ev_im
  rw [Metric.eventually_nhds_iff] at ev_both
  obtain ⟨δ, hδ, hprop⟩ := ev_both
  let ε : ℝ := δ / 2
  have hεpos : 0 < ε := by dsimp [ε]; linarith
  have hεdist : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hεpos]
    dsimp [ε]; linarith
  obtain ⟨hdenε, himε⟩ := hprop hεdist
  let y : ℂ := -(aε ε + bε ε * x) / (cε ε + dε ε * x)
  have hzero : eval P (Function.update (Function.update (zε ε) i x) j y) = 0 := by
    rw [eval_update₂ P hij (zε ε) x y]
    have h1 : y * (cε ε + dε ε * x) = -(aε ε + bε ε * x) := div_mul_cancel₀ _ hdenε
    dsimp only [aε, bε, cε, dε] at h1 ⊢
    linear_combination h1
  refine hP (Function.update (Function.update (zε ε) i x) j y) (fun v => ?_) hzero
  by_cases hvj : v = j
  · subst hvj; simpa [y] using himε
  · by_cases hvi : v = i
    · subst hvi; simp [Function.update, hvj, hxim]
    · simp [Function.update, hvj, hvi, zε, hεpos]

end ForestStability
