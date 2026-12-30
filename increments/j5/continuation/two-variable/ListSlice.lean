import ListEliminate
import OrientedPairs
import QuadraticProbe

/-! For the fixed first direction (1,v,w), eliminate the last variable
by a finite family of quadratic tests. The signs deciding which
determinants to include do not depend on the second direction. -/
noncomputable section
open Set
namespace Qutrit.CommonList
open Qutrit.QuadraticProbe

def fit (f : ℝ → ℝ) : Quad :=
  ⟨(f 1 + f (-1))/2 - f 0,(f 1-f (-1))/2,f 0⟩

def rightCurve (b : Fees) (v w : ℝ) (i : Fin 8) : Quad :=
  fit (fun r => marginAt 6 5 b (dir r (2*v*r-w)) i)

theorem right_eval (b : Fees) (v w r : ℝ) (i : Fin 8) :
    val (rightCurve b v w i) r = marginAt 6 5 b (dir r (2*v*r-w)) i := by
  simp only [val,rightCurve,fit,marginAt,charge,halfForm,mass,LinearMap.coe_mk,
    AddHom.coe_mk,dir_first,dir_middle,dir_last]
  ring

def blend (a c : ℝ) (u v : Quad) : Quad :=
  ⟨u.a*c-a*v.a,u.b*c-a*v.b,u.c*c-a*v.c⟩

theorem blend_eval (a c : ℝ) (u v : Quad) (r : ℝ) :
    val (blend a c u v) r = val u r * c - a * val v r := by
  unfold val blend
  dsimp only
  ring

abbrev Choice := Option (Option (Fin 8 × Option (Fin 8)))

open Classical in
def tests (S : Mask) (b : Fees) (v w : ℝ) : Choice → Quad :=
  let f := marginAt 5 6 b (dir v w)
  let g := rightCurve b v w
  fun
  | none => ⟨-1,2*v,-w⟩
  | some none => ⟨0,1-2*v,w⟩
  | some (some (i,none)) =>
    if i ∈ S ∧ f i < 0 then g i else ⟨0,0,0⟩
  | some (some (i,some j)) =>
    if i ∈ S ∧ j ∈ S ∧ f i < 0 ∧ 0 ≤ f j then
      blend (f i) (f j) (g i) (g j)
    else ⟨0,0,0⟩

theorem cond1 (S : Mask) (b : Fees) (v w r : ℝ) :
    0 ≤ val (tests S b v w none) r ↔ r^2 ≤ 2*v*r-w := by
  simp only [tests,val]
  constructor <;> intro h <;> linarith only [h]

theorem cond2 (S : Mask) (b : Fees) (v w r : ℝ) :
    0 ≤ val (tests S b v w (some none)) r ↔ 2*v*r-w ≤ r := by
  simp only [tests,val]
  constructor <;> intro h <;> linarith only [h]

theorem point_iff (S : Mask) (b : Fees) (v w r : ℝ) :
    Section S b v w r ↔ Sector v w ∧ w ≤ v^2 ∧ Good (tests S b v w) r := by
  classical
  let f := marginAt 5 6 b (dir v w)
  let g := marginAt 6 5 b (dir r (2*v*r-w))
  change Chart v w r ∧ Pairs S f g ↔ _
  rw [oriented_iff]
  constructor
  · rintro ⟨⟨h₁,⟨h₂,h₃,h₄⟩,h₅,h₆⟩,h⟩
    refine ⟨h₁,h₅,⟨h₂.trans h₃,h₄⟩,?_⟩
    rintro (_|(_|⟨i,(_|j)⟩))
    · exact (cond1 S b v w r).mpr h₆
    · exact (cond2 S b v w r).mpr h₃
    · simp only [tests]
      split
      · next ha => rw [right_eval]; exact h.1 i ha.1 ha.2
      · simp [val]
    · simp only [tests]
      split
      · next ha =>
          rw [blend_eval,right_eval,right_eval]
          exact h.2 i ha.1 j ha.2.1 ha.2.2.1 ha.2.2.2
      · simp [val]
  · rintro ⟨h₁,h₂,hr,h⟩
    have h₃ := (cond1 S b v w r).mp (h none)
    have h₄ := (cond2 S b v w r).mp (h (some none))
    refine ⟨⟨h₁,⟨(sq_nonneg r).trans h₃,h₄,hr.2⟩,h₂,h₃⟩,?_,?_⟩
    · intro i hi hf
      have hx := h (some (some (i,none)))
      simp only [tests] at hx
      rw [if_pos (And.intro hi hf),right_eval] at hx
      exact hx
    · intro i hi j hj hf hf'
      have hx := h (some (some (i,some j)))
      simp only [tests] at hx
      rw [if_pos (And.intro hi (And.intro hj (And.intro hf hf'))),
        blend_eval,right_eval,right_eval] at hx
      exact hx

abbrev Index := Option (Choice × Bool)

def Slice (S : Mask) (b : Fees) (v w : ℝ) : Prop :=
  ∃ i : Index, Section S b v w (trial (tests S b v w) i)

theorem index_count : Fintype.card Index = 149 := by
  simp [Index,Choice]

theorem slice_iff (S : Mask) (b : Fees) (v w : ℝ) :
    Slice S b v w ↔ ∃ r, Section S b v w r := by
  constructor
  · rintro ⟨_,h⟩; exact ⟨_,h⟩
  · rintro ⟨r,hr⟩
    obtain ⟨h₁,h₂,h₃⟩ := (point_iff S b v w r).mp hr
    obtain ⟨i,hi⟩ := (finite_iff (tests S b v w)).mp ⟨r,h₃⟩
    exact ⟨i,(point_iff ..).mpr ⟨h₁,h₂,hi⟩⟩

theorem two_variable (S : Mask) (b : Fees) :
    ValidOn S b ↔ ∃ v w : ℝ, Sector v w ∧ w ≤ v^2 ∧ Slice S b v w := by
  rw [three_variable]
  constructor
  · rintro ⟨v,w,r,h⟩
    exact ⟨v,w,h.1.1,h.1.2.2.1,(slice_iff ..).mpr ⟨r,h⟩⟩
  · rintro ⟨v,w,_,_,h⟩
    exact ⟨v,w,(slice_iff ..).mp h⟩

#print axioms right_eval
#print axioms point_iff
#print axioms index_count
#print axioms slice_iff
#print axioms two_variable
end Qutrit.CommonList
