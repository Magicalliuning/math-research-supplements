import PolynomialFrame
/-! Strict Hildebrand tests by scalar arithmetic. The leading principal
minors suffice, and one fixed direction opens all boundary constraints. -/
noncomputable section
open Matrix Filter Topology Set
namespace Qutrit.Exact

def minors (a b c d e f : ℝ) : Prop :=
  0 < a ∧ 0 < a*b-d^2 ∧ 0 < a*b*c + 2*d*e*f - a*f^2 - b*e^2 - c*d^2

def form (a b c d e f u v w : ℝ) : ℝ :=
  a*u^2 + b*v^2 + c*w^2 + 2*d*u*v + 2*e*u*w + 2*f*v*w

theorem minors_iff (a b c d e f : ℝ) :
    minors a b c d e f ↔ ∀ u v w : ℝ, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) →
      0 < form a b c d e f u v w := by
  constructor
  · rintro ⟨ha,hd,hk⟩ u v w hn
    apply pos_of_mul_pos_right _ (mul_pos ha hd).le
    rw [show a * (a*b-d^2) * form a b c d e f u v w =
        (a*b-d^2)*(a*u+d*v+e*w)^2 + ((a*b-d^2)*v+(a*f-d*e)*w)^2 +
          a*(a*b*c + 2*d*e*f - a*f^2 - b*e^2 - c*d^2)*w^2 by unfold form; ring]
    by_cases hw : w = 0
    · subst w
      by_cases hv : v = 0
      · subst v
        have hu : u ≠ 0 := by simpa using hn
        simp only [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)]
        positivity
      simp only [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
    exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hd.le (sq_nonneg _))
      (sq_nonneg _)) (mul_pos (mul_pos ha hk) (sq_pos_of_ne_zero hw))
  · intro h
    have ha : 0 < a := by simpa [form] using h 1 0 0 (by simp)
    have hd : 0 < a*b-d^2 := by
      have he := h (-d) a 0 (Or.inr (Or.inl ha.ne'))
      apply pos_of_mul_pos_right _ ha.le
      unfold form at he
      linarith only [he]
    refine ⟨ha,hd,?_⟩
    apply pos_of_mul_pos_right _ hd.le
    have he := h (d*f-e*b) (d*e-a*f) (a*b-d^2) (Or.inr (Or.inr hd.ne'))
    unfold form at he
    linarith only [he]

def pass (x : Spec) (i j : Fin 9) : Prop :=
  minors (2*x 8) (2*x j) (2*x 3) (x 7-x 0) (x i-x 1) (x 4-x 2)

theorem pass_iff (x : Spec) (i j : Fin 9) :
    pass x i j ↔ ∀ z : Qutrit.V, z ≠ 0 → 0 < quad (H x i j) z := by
  have h (z : Qutrit.V) : quad (H x i j) z =
      form (2*x 8) (2*x j) (2*x 3) (x 7-x 0) (x i-x 1) (x 4-x 2) (z 0) (z 1) (z 2) := by
    norm_num [quad,H,mulVec,dotProduct,form,Fin.sum_univ_succ]
    ring!
  rw [pass,minors_iff]
  constructor
  · intro hp z hz
    rw [h]; apply hp
    by_contra! he
    apply hz
    funext k
    fin_cases k
    · exact he.1
    · exact he.2.1
    · exact he.2.2
  · intro hp u v w hn
    have hh : (![u,v,w] : Qutrit.V) ≠ 0 := by
      intro he
      rcases hn with hu|hv|hw
      · exact hu (congrFun he 0)
      · exact hv (congrFun he 1)
      · exact hw (congrFun he 2)
    have hq := hp _ hh
    rw [h] at hq
    exact hq

theorem pass_psd {x : Spec} {i j : Fin 9} (h : pass x i j) : (H x i j).PosSemidef := by
  apply (psd_iff (H_symm ..)).mpr
  intro z
  by_cases hz : z = 0
  · simp [hz]
  exact ((pass_iff x i j).mp h z hz).le

def StrictSpec (x : Spec) : Prop :=
  (∀ i : Fin 8, x i.succ < x i.castSucc) ∧ 0 < x 8 ∧ pass x 5 6 ∧ pass x 6 5

theorem strict_feasible {x : Spec} (h : StrictSpec x) : Feasible x := by
  have ho : Antitone x := Fin.antitone_iff_succ_le.mpr fun i => (h.1 i).le
  exact ⟨ho,fun i => h.2.1.le.trans (ho (Fin.le_last i)),
    pass_psd h.2.2.1,pass_psd h.2.2.2⟩

theorem strict_open : IsOpen {x : Spec | StrictSpec x} := by
  have hp (i j : Fin 9) : IsOpen {x : Spec | pass x i j} := by
    simp only [pass,minors,Set.ofPred_and]
    repeat' apply IsOpen.inter
    all_goals apply isOpen_lt <;> fun_prop
  simp only [StrictSpec,Set.ofPred_and,Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun i : Fin 8 => isOpen_lt (continuous_apply i.succ) (continuous_apply i.castSucc)).inter
    ((isOpen_lt continuous_const (continuous_apply _)).inter ((hp _ _).inter (hp _ _)))

def inward : Spec := fun i => 20 - i.val

theorem inward_strict : StrictSpec inward := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [inward]
  all_goals norm_num [inward,pass,minors]

theorem open_up {x : Spec} (h : Feasible x) {r : ℝ} (hr : 0 < r) :
    StrictSpec (x + r • inward) := by
  have he {i j : Fin 9} (h1 : (H x i j).PosSemidef) (h2 : pass inward i j) :
      pass (x + r • inward) i j := by
    rw [pass_iff]
    intro z hz
    rw [H_add,H_scale,quad_step]
    exact add_pos_of_nonneg_of_pos ((psd_iff h1.1).mp h1 z)
      (mul_pos hr ((pass_iff _ _ _).mp h2 z hz))
  refine ⟨fun i => ?_,add_pos_of_nonneg_of_pos (h.2.1 _) (mul_pos hr inward_strict.2.1),
    he h.2.2.1 inward_strict.2.2.1,he h.2.2.2 inward_strict.2.2.2⟩
  exact add_lt_add_of_le_of_lt (h.1 (Fin.castSucc_le_succ _))
    (mul_lt_mul_of_pos_left (inward_strict.1 i) hr)

#print axioms strict_feasible
#print axioms strict_open
#print axioms open_up
end Qutrit.Exact
