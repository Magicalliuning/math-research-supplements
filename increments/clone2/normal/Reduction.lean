import normal.Cycle
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Fin

/-! Exact parameter reduction, degree monotonicity, low-degree specializations,
    and compactness for arbitrary-degree cycle majorants. -/
noncomputable section
namespace Clone2.Normal
open Polynomial Set
variable {l r s : ℝ} {n : ℕ} {p : ℝ[X]} {f : ℝ → ℝ}

theorem full_at_left (hs : 2 < s) (z : ℝ) : full s (s - 2) z = 1 / (s - 2) := by
  have h : s - 2 ≠ 0 := (sub_pos.mpr hs).ne'
  unfold full
  rw [div_self h]
  ring

theorem full_at_contact (hs : 2 < s) (z : ℝ) : full s (s + 1) z = 1 / (s + 1) := by
  have h : s + 1 ≠ 0 := by linarith
  unfold full
  rw [div_self h]
  ring

theorem cycle_identity (hs : 2 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0) :
    1 + (32 / 3) * (1 / (s - 2)) + (16 / 3) * (1 / (s + 1)) = s := by
  have h₁ : 0 < s - 2 := by linarith
  have h₂ : 0 < s + 1 := by linarith
  field_simp
  linarith only [hc]

theorem converse_pass (hs : 2 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0)
    (hf : Shape (s - 2) (s + 2) n f) :
    ∃ q : ℝ[X], q.natDegree ≤ n + 2 ∧ dominates s q ∧ pass s q ∧
      1 + (32 / 3) * q.eval (s - 2) + (16 / 3) * q.eval (s + 1) = s ∧
      ∀ t ∈ Icc (s - 2) (s + 2), q.eval t = full s t (f t) := by
  obtain ⟨q, hd, hdom, he⟩ := converse hs hf
  have hl : q.eval (s - 2) = 1 / (s - 2) := by
    rw [he (s - 2) ⟨le_rfl, by linarith⟩, full_at_left hs]
  have hy : q.eval (s + 1) = 1 / (s + 1) := by
    rw [he (s + 1) ⟨by linarith, by linarith⟩, full_at_contact hs]
  have heq : 1 + (32 / 3) * q.eval (s - 2) + (16 / 3) * q.eval (s + 1) = s := by
    rw [hl, hy]; exact cycle_identity hs hc
  exact ⟨q, hd, hdom, heq.le, heq, he⟩

theorem full_mono (hs : 2 < s) {t z₁ z₂ : ℝ} (ht : t ∈ Icc (s - 2) (s + 2))
    (hz : z₁ ≤ z₂) : full s t z₁ ≤ full s t z₂ := by
  have h₀ : 0 < s - 2 := sub_pos.mpr hs
  have ht' : 0 < t := h₀.trans_le ht.1
  unfold full
  apply div_le_div_of_nonneg_right _ ht'.le
  have h1 : 0 ≤ t / (s - 2) - 1 := sub_nonneg.mpr ((one_le_div h₀).mpr ht.1)
  exact add_le_add_right (mul_le_mul_of_nonneg_left hz (mul_nonneg h1 (sq_nonneg _))) 1

theorem Shape.step_le (hl : 0 < l) (h : Shape l r n f)
    {t : ℝ} (ht : t ∈ Icc l r) : (1 - t / r) * f t ≤ f t := by
  have ht' : 0 < t := hl.trans_le ht.1
  have hr : 0 < r := ht'.trans_le ht.2
  have h1 : 1 - t / r ≤ 1 := by linarith [div_nonneg ht'.le hr.le]
  calc (1 - t / r) * f t ≤ 1 * f t := mul_le_mul_of_nonneg_right h1 (h.nonneg hl t ht)
    _ = f t := one_mul _

theorem Shape.step_lt (hl : 0 < l) (_h : Shape l r n f)
    {t : ℝ} (ht : t ∈ Ioo l r) (hp : 0 < f t) : (1 - t / r) * f t < f t := by
  have ht' : 0 < t := hl.trans ht.1
  have hr : 0 < r := ht'.trans ht.2
  have h1 : 1 - t / r < 1 := by linarith [div_pos ht' hr]
  calc (1 - t / r) * f t < 1 * f t := mul_lt_mul_of_pos_right h1 hp
    _ = f t := one_mul _

theorem degree_step (hs : 2 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0)
    (ha : pass s p) (hp : dominates s p) (hd : p.natDegree ≤ n + 2) :
    ∃ q : ℝ[X], q.natDegree ≤ n + 3 ∧ dominates s q ∧ pass s q ∧
      (∀ t ∈ Icc (s - 2) (s + 2), 1 / t ≤ q.eval t ∧ q.eval t ≤ p.eval t) ∧
      ∃ f, Shape (s - 2) (s + 2) n f ∧
        ∀ t ∈ Icc (s - 2) (s + 2), q.eval t = full s t ((1 - t / (s + 2)) * f t) := by
  obtain ⟨f, hf, hle⟩ := cycle hs hc ha hp hd
  have hstep : Shape (s - 2) (s + 2) (n + 1) (fun t => (1 - t / (s + 2)) * f t) :=
    hf.step (by linarith)
  obtain ⟨q, hqd, hdom, hpass, _, hqeq⟩ := converse_pass hs hc hstep
  refine ⟨q, by omega, hdom, hpass, ?_, f, hf, hqeq⟩
  intro t ht
  refine ⟨hdom t ht, ?_⟩
  rw [hqeq t ht]
  exact (full_mono hs ht (hf.step_le (sub_pos.mpr hs) ht)).trans (hle t ht).2

theorem three (hs : 2 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0)
    (ha : pass s p) (hp : dominates s p) (hd : p.natDegree ≤ 3) :
    ∀ t ∈ Icc (s - 2) (s + 2), full s t (1 - t / (s + 2)) ≤ p.eval t := by
  obtain ⟨f, hf, he⟩ := cycle (n := 1) hs hc ha hp hd
  cases hf with
  | right => exact fun t ht => (he t ht).2

theorem four_param (hs : 2 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0)
    (ha : pass s p) (hp : dominates s p) (hd : p.natDegree ≤ 4) :
    ∃ ρ ∈ Icc (1 / (s + 2)) (1 / (s - 2)),
      ∀ t ∈ Icc (s - 2) (s + 2), full s t ((1 - t * ρ) ^ 2) ≤ p.eval t := by
  obtain ⟨f, hf, he⟩ := cycle (n := 2) hs hc ha hp hd
  cases hf with
  | pair u hu h =>
    cases h
    have h₀ : 0 < s - 2 := by linarith
    have hu₀ : 0 < u := h₀.trans_le hu.1
    refine ⟨1 / u, ⟨one_div_le_one_div_of_le hu₀ hu.2, one_div_le_one_div_of_le h₀ hu.1⟩, ?_⟩
    intro t ht
    have h1 : (1 - t * (1 / u)) ^ 2 = (1 - t / u) ^ 2 * 1 := by ring
    rw [h1]
    exact (he t ht).2

theorem six_box (hs : 5 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0)
    (ha : pass s p) (hp : dominates s p) (hd : p.natDegree ≤ 6) :
    ∃ a b : ℝ,
      a ∈ Icc (2 / (s + 2)) (2 / (s - 2)) ∧
      b ∈ Icc (-(1 / (s - 2) ^ 2)) (-(1 / (s + 2) ^ 2)) ∧
      0 ≤ a ^ 2 + 4 * b ∧
      a ∈ Icc (0 : ℝ) (2 / 3) ∧
      b ∈ Icc (-(1 / 9 : ℝ)) 0 ∧
      ∀ t ∈ Icc (s - 2) (s + 2), full s t ((1 - t * (a + b * t)) ^ 2) ≤ p.eval t := by
  have hs2 : 2 < s := by linarith
  obtain ⟨u, hu, v, hv, hle⟩ := six hs2 hc ha hp hd
  have h₀ : 0 < s - 2 := by linarith
  have hu₀ : 0 < u := h₀.trans_le hu.1
  have hv₀ : 0 < v := h₀.trans_le hv.1
  let a := 1 / u + 1 / v
  let b := -(1 / (u * v))
  have ha_lo : 2 / (s + 2) ≤ a := by
    have h1 := one_div_le_one_div_of_le hu₀ hu.2
    have h2 := one_div_le_one_div_of_le hv₀ hv.2
    dsimp [a]; rw [show (2 : ℝ) / (s + 2) = 1 / (s + 2) + 1 / (s + 2) by ring]; linarith
  have ha_hi : a ≤ 2 / (s - 2) := by
    have h1 := one_div_le_one_div_of_le h₀ hu.1
    have h2 := one_div_le_one_div_of_le h₀ hv.1
    dsimp [a]; rw [show (2 : ℝ) / (s - 2) = 1 / (s - 2) + 1 / (s - 2) by ring]; linarith
  have hb_lo : -(1 / (s - 2) ^ 2) ≤ b := by
    dsimp [b]
    have hmul : (s - 2) ^ 2 ≤ u * v := by nlinarith [hu.1, hv.1]
    linarith [one_div_le_one_div_of_le (sq_pos_of_pos h₀) hmul]
  have hb_hi : b ≤ -(1 / (s + 2) ^ 2) := by
    dsimp [b]
    have hmul : u * v ≤ (s + 2) ^ 2 := by nlinarith [hu.2, hv.2]
    linarith [one_div_le_one_div_of_le (mul_pos hu₀ hv₀) hmul]
  have hdisc : 0 ≤ a ^ 2 + 4 * b := by
    have heq : a ^ 2 + 4 * b = (1 / u - 1 / v) ^ 2 := by
      dsimp [a, b]; field_simp; ring
    rw [heq]; exact sq_nonneg _
  have h3 : 3 < s - 2 := by linarith
  have ha_box : a ∈ Icc (0 : ℝ) (2 / 3) :=
    ⟨(show (0 : ℝ) ≤ 2 / (s + 2) by positivity).trans ha_lo,
     ha_hi.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3.le)⟩
  have hb_box : b ∈ Icc (-(1 / 9 : ℝ)) 0 :=
    ⟨by have h9 : (9 : ℝ) ≤ (s - 2) ^ 2 := by nlinarith
        linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 9) h9],
     hb_hi.trans (by linarith [show 0 ≤ 1 / (s + 2) ^ 2 by positivity])⟩
  refine ⟨a, b, ⟨ha_lo, ha_hi⟩, ⟨hb_lo, hb_hi⟩, hdisc, ha_box, hb_box, ?_⟩
  intro t ht
  have heq : 1 - t * (a + b * t) = 1 - t * (1 / u + 1 / v - t / (u * v)) := by
    dsimp [a, b]; ring
  rw [heq]; exact hle t ht

/-! Explicit compact-cube parameterization of `Shape l r n`. -/

def shapeVal (_l r : ℝ) (n : ℕ) (c : Fin (n / 2) → ℝ) (t : ℝ) : ℝ :=
  (∏ i : Fin (n / 2), (1 - t / c i) ^ 2) * (if n % 2 = 1 then 1 - t / r else 1)

theorem shape_of_pairs (m : ℕ) (b : Bool) (c : Fin m → ℝ) (hc : ∀ i, c i ∈ Icc l r) :
    Shape l r (2 * m + b.toNat)
      (fun t => (∏ i : Fin m, (1 - t / c i) ^ 2) * (if b then 1 - t / r else 1)) := by
  induction m with
  | zero =>
    cases b
    · simpa using (Shape.unit (l := l) (r := r))
    · simpa using (Shape.right (l := l) (r := r))
  | succ m ih =>
    have hs := Shape.pair (c 0) (hc 0) (ih (fun i => c i.succ) (fun i => hc i.succ))
    have hn : 2 * (m + 1) + b.toNat = (2 * m + b.toNat) + 2 := by omega
    have hf : (fun t => (∏ i : Fin (m + 1), (1 - t / c i) ^ 2) * (if b then 1 - t / r else 1)) =
        (fun t => (1 - t / c 0) ^ 2 *
          ((∏ i : Fin m, (1 - t / c i.succ) ^ 2) * (if b then 1 - t / r else 1))) := by
      ext t; rw [Fin.prod_univ_succ]; ring
    rw [hn, hf]
    exact hs

theorem shape_of_params (c : Fin (n / 2) → ℝ) (hc : ∀ i, c i ∈ Icc l r) :
    Shape l r n (shapeVal l r n c) := by
  have hs := shape_of_pairs (l := l) (r := r) (n / 2) (decide (n % 2 = 1)) c hc
  have hn : 2 * (n / 2) + (decide (n % 2 = 1)).toNat = n := by
    by_cases h : n % 2 = 1 <;> simp [h] <;> omega
  have hf : (fun t => (∏ i : Fin (n / 2), (1 - t / c i) ^ 2) *
      (if decide (n % 2 = 1) then 1 - t / r else 1)) = shapeVal l r n c := by
    ext t; unfold shapeVal; simp
  rw [hn, hf] at hs
  exact hs

theorem params_of_shape (h : Shape l r n f) :
    ∃ c : Fin (n / 2) → ℝ, (∀ i, c i ∈ Icc l r) ∧ ∀ t, f t = shapeVal l r n c t := by
  induction h with
  | unit =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun t => by simp [shapeVal]⟩
  | right =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun t => by simp [shapeVal]⟩
  | @pair m g a ha _ ih =>
    obtain ⟨c, hc, he⟩ := ih
    let e : Fin ((m + 2) / 2) ≃ Fin (m / 2 + 1) := finCongr (by omega)
    let c' : Fin ((m + 2) / 2) → ℝ := fun i => Fin.cons (α := fun _ => ℝ) a c (e i)
    refine ⟨c', fun i => ?_, fun t => ?_⟩
    · dsimp [c']
      refine Fin.cases ?_ ?_ (e i)
      · simpa using ha
      · intro j; simpa using hc j
    · unfold shapeVal
      have hprod : (∏ i : Fin ((m + 2) / 2), (1 - t / c' i) ^ 2) =
          (1 - t / a) ^ 2 * ∏ j : Fin (m / 2), (1 - t / c j) ^ 2 := by
        dsimp [c']
        rw [Equiv.prod_comp e (fun k => (1 - t / Fin.cons (α := fun _ => ℝ) a c k) ^ 2)]
        rw [Fin.prod_univ_succ]
        simp
      have hmod : (m + 2) % 2 = m % 2 := by omega
      dsimp only
      rw [hprod, hmod, he t]
      unfold shapeVal
      ring

theorem shape_iff_params :
    Shape l r n f ↔
      ∃ c : Fin (n / 2) → ℝ, (∀ i, c i ∈ Icc l r) ∧ ∀ t, f t = shapeVal l r n c t := by
  constructor
  · exact params_of_shape
  · rintro ⟨c, hc, he⟩
    have hf : f = shapeVal l r n c := funext he
    rw [hf]
    exact shape_of_params c hc

/-! Unified reduction for arbitrary families of finite spectral laws on `[-2, 2]`. -/

abbrev Law := ℝ →₀ ℝ

def evalLaw (μ : Law) (g : ℝ → ℝ) : ℝ := ∑ x ∈ μ.support, μ x * g x

def validLaw (μ : Law) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ ∀ x ∈ μ.support, x ∈ Icc (-2 : ℝ) 2

def canonEval (s : ℝ) (n : ℕ) (c : Fin (n / 2) → ℝ) (x : ℝ) : ℝ :=
  full s (s - x) (shapeVal (s - 2) (s + 2) n c (s - x))

theorem shift_poly (s : ℝ) (p : ℝ[X]) :
    let q : ℝ[X] := p.comp (C s - X)
    q.natDegree ≤ p.natDegree ∧ (∀ t, q.eval t = p.eval (s - t)) := by
  dsimp
  constructor
  · calc (p.comp (C s - X)).natDegree
        ≤ p.natDegree * (C s - X).natDegree := natDegree_comp_le
      _ ≤ p.natDegree * 1 := by
          apply Nat.mul_le_mul_left
          exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      _ = p.natDegree := mul_one _
  · intro t; simp [eval_comp]

theorem evalLaw_mono {μ : Law} (hμ : validLaw μ) {g₁ g₂ : ℝ → ℝ}
    (hle : ∀ x ∈ Icc (-2 : ℝ) 2, g₁ x ≤ g₂ x) :
    evalLaw μ g₁ ≤ evalLaw μ g₂ :=
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hle x (hμ.2 x hx)) (hμ.1 x)

theorem exists_common_iff_params (hs : 2 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0)
    (S : Set (Law × ℝ)) (hS : ∀ z ∈ S, validLaw z.1)
    (hcyc : ∀ p : ℝ[X], (∀ z ∈ S, evalLaw z.1 (fun x => p.eval x) ≤ z.2) →
      1 + (32 / 3) * p.eval 2 + (16 / 3) * p.eval (-1) ≤ s) :
    (∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧ (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      ∀ z ∈ S, evalLaw z.1 (fun x => p.eval x) ≤ z.2) ↔
    (∃ c : Fin (n / 2) → ℝ, (∀ i, c i ∈ Icc (s - 2) (s + 2)) ∧
      ∀ z ∈ S, evalLaw z.1 (canonEval s n c) ≤ z.2) := by
  constructor
  · rintro ⟨p, hd, hdom, hbound⟩
    let q : ℝ[X] := p.comp (C s - X)
    have ⟨hqd, hqe⟩ := shift_poly s p
    have hqdom : dominates s q := by
      intro t ht
      rw [hqe t]
      have hx : s - t ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simpa using hdom (s - t) hx
    have hqpass : pass s q := by
      unfold pass
      rw [hqe (s - 2), hqe (s + 1)]
      convert hcyc p hbound using 2 <;> ring_nf
    obtain ⟨f, hf, hle⟩ := cycle hs hc hqpass hqdom (hqd.trans hd)
    obtain ⟨c, hcm, hfe⟩ := params_of_shape hf
    refine ⟨c, hcm, fun z hz => ?_⟩
    refine (evalLaw_mono (hS z hz) ?_).trans (hbound z hz)
    intro x hx
    have ht : s - x ∈ Icc (s - 2) (s + 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1 := (hle (s - x) ht).2
    rw [hqe (s - x), show s - (s - x) = x by ring, hfe (s - x)] at h1
    exact h1
  · rintro ⟨c, hcm, hbound⟩
    have hf : Shape (s - 2) (s + 2) n (shapeVal (s - 2) (s + 2) n c) :=
      shape_of_params c hcm
    obtain ⟨q, hqd, hqdom, _, _, hqe⟩ := converse_pass hs hc hf
    let p : ℝ[X] := q.comp (C s - X)
    have ⟨hpd, hpe⟩ := shift_poly s q
    refine ⟨p, hpd.trans hqd, ?_, ?_⟩
    · intro x hx
      rw [hpe x]
      exact hqdom (s - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · intro z hz
      refine (evalLaw_mono (hS z hz) ?_).trans (hbound z hz)
      intro x hx
      rw [hpe x, hqe (s - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
      exact le_rfl

theorem canonEval_continuousOn (hs : 2 < s) {x : ℝ} :
    ContinuousOn (fun c : Fin (n / 2) → ℝ => canonEval s n c x)
      (Set.pi Set.univ fun _ => Icc (s - 2) (s + 2)) := by
  have h₀ : 0 < s - 2 := sub_pos.mpr hs
  have hval : ContinuousOn (fun c : Fin (n / 2) → ℝ => shapeVal (s - 2) (s + 2) n c (s - x))
      (Set.pi Set.univ fun _ => Icc (s - 2) (s + 2)) := by
    unfold shapeVal
    refine ContinuousOn.mul ?_ continuousOn_const
    refine continuousOn_finsetProd _ fun i _ => ?_
    refine ContinuousOn.pow ?_ 2
    refine continuousOn_const.sub (continuousOn_const.div (continuous_apply i).continuousOn ?_)
    intro c hc
    exact (h₀.trans_le (hc i (Set.mem_univ i)).1).ne'
  unfold canonEval full
  exact (continuousOn_const.add (continuousOn_const.mul hval)).div_const (s - x)

theorem compact_common_of_finite (hs : 2 < s)
    (S : Set (Law × ℝ)) (_hS : ∀ z ∈ S, validLaw z.1)
    (hfin : ∀ F : Finset (Law × ℝ), (F : Set (Law × ℝ)) ⊆ S →
      ∃ c : Fin (n / 2) → ℝ, (∀ i, c i ∈ Icc (s - 2) (s + 2)) ∧
        ∀ z ∈ F, evalLaw z.1 (canonEval s n c) ≤ z.2) :
    ∃ c : Fin (n / 2) → ℝ, (∀ i, c i ∈ Icc (s - 2) (s + 2)) ∧
      ∀ z ∈ S, evalLaw z.1 (canonEval s n c) ≤ z.2 := by
  let cube : Set (Fin (n / 2) → ℝ) := Set.pi Set.univ fun _ => Icc (s - 2) (s + 2)
  let K : S → Set (Fin (n / 2) → ℝ) := fun z =>
    {c ∈ cube | evalLaw z.1.1 (canonEval s n c) ≤ z.1.2}
  have hcomp : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
  have hc_cube : IsClosed cube := isClosed_set_pi fun _ _ => isClosed_Icc
  have hclosed : ∀ z : S, IsClosed (K z) := by
    intro z
    have hcont : ContinuousOn (fun c : Fin (n / 2) → ℝ => evalLaw z.1.1 (canonEval s n c)) cube := by
      unfold evalLaw
      exact continuousOn_finsetSum _ fun x _ =>
        continuousOn_const.mul (canonEval_continuousOn hs)
    exact hcont.preimage_isClosed_of_isClosed hc_cube isClosed_Iic
  have hne : ∀ t : Finset S, (cube ∩ ⋂ z ∈ t, K z).Nonempty := by
    classical
    intro t
    let F : Finset (Law × ℝ) := t.image Subtype.val
    have hF : (F : Set (Law × ℝ)) ⊆ S := by
      intro z hz
      simp only [F, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
      rcases hz with ⟨⟨w, hw⟩, _, rfl⟩
      exact hw
    obtain ⟨c, hcm, hcb⟩ := hfin F hF
    refine ⟨c, fun i _ => hcm i, Set.mem_iInter₂.mpr fun z hz => ?_⟩
    refine ⟨fun i _ => hcm i, hcb z.1 ?_⟩
    exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
  have htot : (cube ∩ ⋂ z : S, K z).Nonempty :=
    hcomp.inter_iInter_nonempty K hclosed hne
  obtain ⟨c, hc_cube, hc_all⟩ := htot
  exact ⟨c, fun i => hc_cube i (Set.mem_univ i), fun z hz =>
    (Set.mem_iInter.mp hc_all ⟨z, hz⟩).2⟩

end Clone2.Normal
