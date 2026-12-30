import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Eliminate one real variable from an arbitrary finite family of
closed quadratic inequalities on the unit interval. Candidates use
field operations and real square roots. Each candidate is retested. -/
noncomputable section
open Set Filter
open scoped Topology Real
namespace Qutrit.QuadraticProbe

structure Quad where
  a : ℝ
  b : ℝ
  c : ℝ

def val (q : Quad) (x : ℝ) := q.a*x^2 + q.b*x + q.c
def root (q : Quad) (s : Bool) : ℝ :=
  if q.a = 0 then -q.c / q.b
  else (-q.b + (if s then 1 else -1) * √(q.b^2-4*q.a*q.c))/(2*q.a)

theorem zero_or_root {q : Quad} {x : ℝ} (h : val q x = 0) :
    (∀ y, val q y = 0) ∨ ∃ s, root q s = x := by
  unfold val at h
  by_cases ha : q.a = 0
  · rw [ha,zero_mul,zero_add] at h
    by_cases hb : q.b = 0
    · left
      rw [hb,zero_mul,zero_add] at h
      intro y; simp only [val,ha,hb,h,zero_mul,zero_add]
    · right
      refine ⟨true,?_⟩
      rw [root,if_pos ha,div_eq_iff hb]
      linarith only [h]
  have hd : q.b^2-4*q.a*q.c = (2*q.a*x+q.b)^2 := by
    linear_combination -4*q.a*h
  have hn : 2*q.a ≠ 0 := mul_ne_zero (by norm_num) ha
  right
  rcases le_total 0 (2*q.a*x+q.b) with hp|hp
  · refine ⟨true,?_⟩
    rw [root,if_neg ha,hd,Real.sqrt_sq hp,div_eq_iff hn]
    simp only [↓reduceIte]
    ring
  · refine ⟨false,?_⟩
    rw [root,if_neg ha,hd,Real.sqrt_sq_eq_abs,abs_of_nonpos hp,div_eq_iff hn]
    simp only [Bool.false_eq_true,↓reduceIte]
    ring

variable {ι : Type*}
def trial (F : ι → Quad) : Option (ι × Bool) → ℝ
  | none => 0
  | some (i,s) => root (F i) s

def Good (F : ι → Quad) (x : ℝ) : Prop := x ∈ Icc (0:ℝ) 1 ∧ ∀ i, 0 ≤ val (F i) x

theorem good_compact (F : ι → Quad) : IsCompact {x | Good F x} := by
  have h : IsClosed {x | ∀ i, 0 ≤ val (F i) x} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (by unfold val; fun_prop)
  exact (isCompact_Icc (a := (0:ℝ)) (b := 1)).inter_right h

theorem first_candidate [Finite ι] {F : ι → Quad} {x : ℝ} (h : Good F x)
    (hm : ∀ y, Good F y → x ≤ y) : ∃ j, trial F j = x := by
  rcases h.1.1.eq_or_lt with hx|hx
  · exact ⟨none,hx⟩
  by_contra! hn
  have hh : ∀ᶠ y : ℝ in 𝓝 x, ∀ i, 0 ≤ val (F i) y := by
    apply eventually_all.mpr
    intro i
    rcases (h.2 i).eq_or_lt with he|hp
    · rcases zero_or_root he.symm with hq|⟨s,hs⟩
      · exact Eventually.of_forall fun y => (hq y).ge
      · exact False.elim (hn (some (i,s)) hs)
    · have hc : Continuous (val (F i)) := by unfold val; fun_prop
      exact (hc.continuousAt.eventually (eventually_gt_nhds hp)).mono fun _ hy => hy.le
  have hl : ∀ᶠ y : ℝ in 𝓝[<] x, y < x := self_mem_nhdsWithin
  obtain ⟨y,hy,hp,hq⟩ := (hl.and (((eventually_gt_nhds hx).and hh).filter_mono
    nhdsWithin_le_nhds)).exists
  exact hy.not_ge (hm y ⟨⟨hp.le,hy.le.trans h.1.2⟩,hq⟩)

theorem finite_iff [Finite ι] (F : ι → Quad) :
    (∃ x, Good F x) ↔ ∃ j, Good F (trial F j) := by
  constructor
  · intro h
    obtain ⟨x,hx,hm⟩ := (good_compact F).exists_isMinOn h continuous_id.continuousOn
    obtain ⟨j,hj⟩ := first_candidate hx (fun _ hy => hm hy)
    exact ⟨j,by rwa [hj]⟩
  · rintro ⟨j,hj⟩
    exact ⟨_,hj⟩

#print axioms zero_or_root
#print axioms first_candidate
#print axioms finite_iff
end Qutrit.QuadraticProbe
