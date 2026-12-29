import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Extracting interval roots with normalization at zero. -/
noncomputable section
namespace Clone2.Normal
open Polynomial Set
variable {l r c : ℝ} {p q : ℝ[X]}

def On (p : ℝ[X]) (l r : ℝ) := ∀ t ∈ Icc l r, 0 ≤ p.eval t

theorem extend {f : ℝ → ℝ} (h : l < r) (hc : Continuous f)
    (hpos : ∀ t ∈ Ioo l r, 0 ≤ f t) : ∀ t ∈ Icc l r, 0 ≤ f t := by
  rw [←closure_Ioo h.ne]
  exact fun _ ht => (closure_minimal (t:={x | 0 ≤ f x}) (fun x hx => hpos x hx)
    (isClosed_le continuous_const hc)) ht

theorem extract (hc : 0 < c) (hp : p.eval 0 ≠ 0) (he : p.eval c = 0) :
    ∃ q : ℝ[X], q.eval 0 = -p.eval 0 ∧ q.natDegree + 1 ≤ p.natDegree ∧
      ∀ t, p.eval t = (t/c-1)*q.eval t := by
  obtain ⟨f,hf⟩ := (dvd_iff_isRoot.mpr (show p.IsRoot c from he))
  have hn : f ≠ 0 := by intro h; simp [hf,h] at hp
  refine ⟨C c*f,?_,?_,?_⟩
  · simp [hf]
  · rw [hf,natDegree_C_mul hc.ne', natDegree_mul (X_sub_C_ne_zero c) hn, natDegree_X_sub_C]
    omega
  · intro t
    simp only [hf,eval_mul,eval_sub,eval_X,eval_C]
    field_simp

theorem nonneg_right (hc : 0 < c) (hr : c < r)
    (hp : On p c r) (he : ∀ t, p.eval t = (t/c-1)*q.eval t) : On q c r := by
  apply extend hr q.continuous
  intro t ht
  have h := hp t ⟨ht.1.le,ht.2.le⟩
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (sub_pos.mpr ((one_lt_div hc).mpr ht.1))

theorem first (hl : 0 < l) (hr : l < r) (hp : On p l r) (h0 : p.eval 0 = -1) :
    ∃ q : ℝ[X], q.eval 0 = 1 ∧ q.natDegree + 1 ≤ p.natDegree ∧ On q l r ∧
      ∀ t ∈ Icc l r, (t/l-1)*q.eval t ≤ p.eval t := by
  obtain ⟨c,hc,he⟩ := intermediate_value_Icc hl.le p.continuousOn
    (show (0:ℝ) ∈ Icc (p.eval 0) (p.eval l) from
      ⟨by rw [h0];norm_num,hp _ ⟨le_rfl,hr.le⟩⟩)
  have h : 0 < c := lt_of_le_of_ne hc.1 (by intro h; subst c; linarith)
  obtain ⟨q,hq,hd,he'⟩ := extract h (by rw [h0];norm_num : p.eval 0 ≠ 0) he
  have hq' : On q l r := by
    apply extend hr q.continuous
    intro t ht
    have ht' := hp t ⟨ht.1.le,ht.2.le⟩
    rw [he'] at ht'
    exact nonneg_of_mul_nonneg_right ht'
      (sub_pos.mpr ((one_lt_div h).mpr (lt_of_le_of_lt hc.2 ht.1)))
  refine ⟨q,by linarith,hd,hq',?_⟩
  intro t ht
  rw [he']
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub (div_le_div_of_nonneg_left (hl.le.trans ht.1) h hc.2) le_rfl)
    (hq' t ht)

theorem pair (hl : 0 < l) (hcl : l ≤ c) (hcr : c < r) (hp : On p l r)
    (h0 : p.eval 0 = 1) (he : p.eval c = 0) :
    ∃ q : ℝ[X], q.eval 0 = 1 ∧ q.natDegree + 2 ≤ p.natDegree ∧ On q l r ∧
      ∀ t ∈ Icc l r, (1-t/c)^2*q.eval t ≤ p.eval t := by
  have hc := hl.trans_le hcl
  obtain ⟨f,hf,hd,he'⟩ := extract hc (by rw [h0];norm_num : p.eval 0 ≠ 0) he
  have hf' := nonneg_right hc hcr (fun t ht => hp t ⟨hcl.trans ht.1,ht.2⟩) he'
  rw [h0] at hf
  rcases hcl.eq_or_lt with h|h
  · subst c
    obtain ⟨q,hq,hd',hq',he''⟩ := first hl hcr hf' hf
    refine ⟨q,hq,by omega,hq',?_⟩
    intro t ht
    have h := mul_le_mul_of_nonneg_left (he'' t ht)
      (sub_nonneg.mpr ((one_le_div hl).mpr ht.1))
    rw [he']
    linarith only [h]
  have hneg : ∀ t ∈ Icc l c, 0 ≤ -f.eval t := by
    apply extend h f.continuous.neg
    intro t ht
    have hh := hp t ⟨ht.1.le, (ht.2.trans hcr).le⟩
    rw [he'] at hh
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr ((div_lt_one hc).mpr ht.2))
    simp only [Pi.neg_apply]
    linarith only [hh]
  have hfc : f.eval c = 0 := by
    linarith [hneg c ⟨h.le,le_rfl⟩,hf' c ⟨le_rfl,hcr.le⟩]
  obtain ⟨q,hq,hd',he''⟩ := extract hc (by rw [hf];norm_num : f.eval 0 ≠ 0) hfc
  refine ⟨q,by linarith,by omega,?_,?_⟩
  · intro t ht
    rcases le_total c t with ht'|ht'
    · exact nonneg_right hc hcr hf' he'' t ⟨ht',ht.2⟩
    refine extend h q.continuous ?_ t ⟨ht.1,ht'⟩
    intro y hy
    have hh := hneg y ⟨hy.1.le,hy.2.le⟩
    rw [he''] at hh
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr ((div_lt_one hc).mpr hy.2))
    linarith only [hh]
  · intro t _
    rw [he',he'']
    exact le_of_eq (by ring)

end Clone2.Normal
