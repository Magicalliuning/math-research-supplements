import DiameterProof
import Spine
import EightWindow

/-!
At any choice of center, a label remains at distance at least four
from it in the underlying undirected parent tree. A further argument
uses a deepest label to force a pair at distance at least seven.
-/
open V13.Orbit V13.Separation V13.FanCover
noncomputable section
namespace V13.Diameter

variable {ι : Type} {p : ι → ι} {r x i : ι} {X : ι → E} {d : ι → ℕ}

def meet (p : ι → ι) (d : ι → ℕ) (i j : ι) (k : ℕ) :=
  ∃ a ≤ d i, ∃ b ≤ d j, a+b ≤ k ∧ p^[a] i = p^[b] j

def distant (r : ι) (p : ι → ι) (k : ℕ) :=
  ∃ d : ι → ℕ, depthLaw r p d ∧ ∃ i j, ¬meet p d i j k

def above (p : ι → ι) (d : ι → ℕ) (x : ι) (m : ℕ) := p^[min m (d x)] x

theorem ancestorComparison (hd : depthLaw r p d) (w : V13.Separation.allowed X r p)
    (x : ι) (m : ℕ) : canStep (X (above p d x (m+1))) (X (above p d x m)) := by
  by_cases h : m < d x
  · have nz : p^[m] x ≠ r := by
      have t := hd.iter h.le
      intro eq
      rw [eq,hd.1] at t
      omega
    rw [above,above,min_eq_left h,min_eq_left h.le,Function.iterate_succ_apply',
      canStep,real_inner_comm]
    exact w _ nz
  have e : min (m+1) (d x) = min m (d x) := by omega
  rw [above,above,e,canStep,real_inner_self_eq_norm_sq]

theorem endRoot (hd : depthLaw r p d) (x : ι) {m : ℕ} (le : d x ≤ m) :
    above p d x m = r := by rw [above,min_eq_right le,hd.reaches]

theorem withinThree {K : Set E} {P Q : E} (h : Walk K 0 3 P Q) :
    ∃ x y : E, canStep P x ∧ canStep x y ∧ canStep y Q := by
  cases h with
  | @cons _ _ X _ _ a b =>
    cases b with
    | @cons _ _ Y _ _ e h =>
      cases h with
      | cons _ s t =>
        cases t
        simp only [sub_zero] at a e s
        exact ⟨X,Y,a,e,s⟩

theorem withinTwo {K : Set E} {P Q : E} (h : Walk K 0 2 P Q) :
    ∃ x : E, canStep P x ∧ canStep x Q := by
  cases h with
  | @cons _ _ X _ _ a b =>
    cases b with
    | cons _ s t =>
      cases t
      simp only [sub_zero] at a s
      exact ⟨X,a,s⟩

theorem withinOne {K : Set E} {P Q : E} (h : Walk K 0 1 P Q) : canStep P Q := by
  cases h with
  | cons _ a b =>
    cases b
    simpa only [sub_zero] using a

theorem covered (hd : depthLaw r p d) (w : V13.Separation.allowed X r p)
    (top : d i ≤ d x) (eq : meet p d x i 6) :
    reach (X (above p d x 6)) (X (above p d x 5)) (X (above p d x 4))
      (X (above p d x 3)) (X i) := by
  obtain ⟨a,la,b,lb,le,same⟩ := eq
  have bb : b ≤ a := by
    have h := hd.iter la
    have j := hd.iter lb
    rw [same] at h
    omega
  have atA : walk X (above p d x a) i b := by
    rw [above,min_eq_left la,same]
    exact ancestorWalk hd w lb
  by_cases early : a ≤ 3
  · right
    let m := min 3 (d x)
    have am : a ≤ m := by unfold m;omega
    have len : m-a ≤ d (p^[a] x) := by have := hd.iter la;unfold m;omega
    have mid := ancestorWalk hd w len
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel am,same] at mid
    have tail := ancestorWalk hd w lb
    have joined := joinPaths mid tail
    exact withinThree (Walk.pad joined (by unfold m;omega))
  left
  have cases' : a=4 ∨ a=5 ∨ a=6 := by omega
  rcases cases' with rfl|rfl|rfl
  · exact Or.inr (Or.inr (withinTwo (Walk.pad atA (by omega))))
  · exact Or.inr (Or.inl (withinOne (Walk.pad atA (by omega))))
  have z : b=0 := by omega
  subst b
  left
  rw [above,min_eq_left la,same,Function.iterate_zero_apply]

theorem noStar (hd : depthLaw r p d) (w : V13.Separation.allowed X r p)
    (nz : X r ≠ 0) (low : V13.Separation.support X 0)
    (x : ι) (deep : ∀ i, d i ≤ d x) (close : ∀ i, meet p d x i 6) : False := by
  have height : d x ≤ 6 := by
    obtain ⟨a,ha,b,hb,le,e⟩ := close r
    rw [hd.1] at hb
    have z := Nat.eq_zero_of_le_zero hb
    subst b
    rw [Function.iterate_zero_apply] at e
    have t := hd.iter ha
    rw [e,hd.1] at t
    omega
  have eq := endRoot hd x height
  apply radiusThree (show X (above p d x 6) ≠ 0 by rw [eq];exact nz)
    (ancestorComparison hd w x 5) (ancestorComparison hd w x 4) (ancestorComparison hd w x 3)
  intro u A ha
  obtain ⟨a,ea⟩ : ∃ a, A = X a := by
    rcases ha with h|h|h <;> exact ⟨_,h⟩
  obtain ⟨j,q⟩ := low u a
  refine ⟨X j,covered hd w (deep j) (close j),?_⟩
  rw [ea,inner_add_right,inner_add_right,inner_add_right]
  linarith only [q]

theorem seven [Fintype ι] (tree : rooted r p) (w : V13.Separation.allowed X r p)
    (nz : X r ≠ 0) (low : V13.Separation.support X 0) : distant r p 6 := by
  obtain ⟨d,hd⟩ := depthExists tree
  obtain ⟨x,_,hi⟩ := Finset.exists_max_image Finset.univ d ⟨r,Finset.mem_univ _⟩
  refine ⟨d,hd,x,?_⟩
  by_contra! close
  exact noStar hd w nz low x (fun i => hi i (Finset.mem_univ _)) close

theorem originalSeven [Fintype ι] {v : ι → E} (h : Shape v) (w : works v r p) :
    distant r p 6 :=
  seven (rankSteps h w) (stepFromWorks h w)
    (sub_ne_zero.mpr (rootNe h.body (mono_of_works h w))) (zeroSupport h.body)

end V13.Diameter
#print axioms V13.Diameter.covered
#print axioms V13.Diameter.noStar
#print axioms V13.Diameter.seven
#print axioms V13.Diameter.originalSeven
