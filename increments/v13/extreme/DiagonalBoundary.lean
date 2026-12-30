import DiagonalComplete
import NormalStress
import FlatPivot

/-! The precise exceptional case in the single-mesh criterion. -/
open Set V13.Orbit.Extreme
noncomputable section
namespace V13.Orbit.Motion

variable {ι : Type} {v : ι → E} {p : ι → ι} {r : ι}

def singularOnly (v : ι → E) (r : ι) (p : ι → ι) :=
  ∃ a b c : E, a ≠ 0 ∧ b ≠ 0 ∧ inner ℝ a b = 0 ∧ generates a b c ∧
    tr (shadow a b) = 1 ∧ flatSteps v r p a b ∧ fixedPlane v r p a b ∧
    vertical v r p a b c ∧ ¬heightLP v r p a b c

theorem singularPass (h : singularOnly v r p) : closedPass v r p := by
  obtain ⟨a,b,_,_,_,_,_,eq,sat,_⟩ := h
  refine ⟨shadow a b,⟨eq,fun x => ?_⟩,fun i n => ?_⟩
  · rw [shadowEval]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  rw [testRow,shadowEval]
  exact sat i n

theorem singularBlocks (h : singularOnly v r p) : excludes v r p := by
  obtain ⟨a,b,c,n,_,_,span,_,ok,_,dual,_⟩ := h
  exact (vertical_iff span n ok).mpr dual

variable [Fintype ι]

theorem singular_iff (bx : box v r) (tree : rooted r p) :
    closedPass v r p ∧ excludes v r p ↔ singularOnly v r p := by
  refine ⟨?_,fun a => ⟨singularPass a,singularBlocks a⟩⟩
  rintro ⟨⟨z,⟨unit,ps⟩,test⟩,bad⟩
  have cont : Continuous energy := by unfold energy;fun_prop
  obtain ⟨y,mem,best⟩ := (compact v r p).exists_isMaxOn
    ⟨z,unit,ps,test⟩ cont.continuousOn
  have m : extremal v r p y := ⟨mem,fun _ h => best h⟩
  have fail : y ∉ positiveMetrics := fun pos => allowedMetric pos mem.2.2 bad
  obtain ⟨a,b,c,na,nb,ab,span,rfl⟩ := twoAxes bx tree mem fail
  have sat : flatSteps v r p a b := by
    intro i ne
    have h := mem.2.2 i ne
    rw [testRow,shadowEval] at h
    exact h
  have dual := (vertical_iff span na sat).mp bad
  exact ⟨a,b,c,na,nb,ab,span,mem.1,sat,twoTight m na nb ab,dual,
    fun h => heightIncompatible h dual⟩

def exceptional (n : ℕ) :=
  ∃ (r : Fin n) (p : Fin n → Fin n) (v : Fin n → E),
    rooted r p ∧ box v r ∧ singularOnly v r p

theorem obstructionSplit (n : ℕ) :
    (∀ N : ℕ, 0 < N → allI n N N = false) ↔ minimum ≤ n ∨ exceptional n := by
  have fail := not_congr (diagonal_iff n)
  push Not at fail
  simp only [Bool.not_eq_true] at fail
  rw [← fail]
  constructor
  · intro h
    unfold closedFree at h
    push Not at h
    obtain ⟨r,p,t,v,b,z⟩ := h
    by_cases bad : excludes v r p
    · exact Or.inr ⟨r,p,v,t,b,(singular_iff b t).mp ⟨z,bad⟩⟩
    obtain ⟨m,le,y⟩ := recover b t bad
    rw [Fintype.card_fin] at le
    exact Or.inl ((least.2 y).trans le)
  rintro (yes|⟨r,p,v,t,b,y⟩) no
  · exact (genuineLower no).not_ge yes
  exact no r p t v b (singularPass y)

theorem oneMesh (n : ℕ) :
    (∃ N : ℕ, 0 < N ∧ allI n N N = true) ↔ n < minimum ∧ ¬exceptional n := by
  have h := not_congr (obstructionSplit n)
  push Not at h
  simpa using h

end V13.Orbit.Motion
#print V13.Orbit.Motion.singularOnly
#print axioms V13.Orbit.Motion.singular_iff
#print axioms V13.Orbit.Motion.obstructionSplit
#print axioms V13.Orbit.Motion.oneMesh
