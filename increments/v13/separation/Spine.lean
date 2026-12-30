import TreeHeight
import MarkedReach

/-!
Fix a deepest label and retain the whole ancestor chain to that label.
All off-chain branches have a common budget, including branches that leave
before a chosen intermediate mark. This retains more information than a
union of independent reachable regions about the two marks.
-/
open V13.Orbit V13.Separation
noncomputable section
namespace V13.FanCover

variable {ι : Type} {p : ι → ι} {r i x : ι} {X : ι → E} {d : ι → ℕ}

def axisLabel (p : ι → ι) (x : ι) (h t : ℕ) := p^[h-t] x

theorem ancestorWalk (hd : depthLaw r p d) (ok : Separation.allowed X r p)
    {j : ℕ} (le : j ≤ d i) : walk X (p^[j] i) i j := by
  induction j generalizing i with
  | zero => exact self _ _ _
  | succ j ih =>
    have n : i ≠ r := fun e => by have h := (hd.zero _).mpr e;omega
    rw [Function.iterate_succ_apply]
    apply oneMore ok n
    exact ih (by have e := hd.2 _ n;omega)

theorem between (hd : depthLaw r p d) (ok : Separation.allowed X r p)
    (x : ι) {a b : ℕ} (ab : a ≤ b) (be : b ≤ d x) :
    walk X (axisLabel p x (d x) a) (axisLabel p x (d x) b) (b-a) := by
  have atB : d (p^[d x-b] x) = b := by
    have t := hd.iter (x:=x) (j:=d x-b) (by omega)
    omega
  have w := ancestorWalk hd ok (i:=p^[d x-b] x) (j:=b-a) (by omega)
  rw [← Function.iterate_add_apply,show b-a+(d x-b)=d x-a by omega] at w
  exact w

variable [Fintype ι]
theorem attaches (hd : depthLaw r p d) (ok : Separation.allowed X r p)
    (hi : ∀ i, d i ≤ d x) (i : ι) :
    ∃ t j : ℕ, t+j ≤ d x ∧ j+d x+1 ≤ Fintype.card ι ∧
      walk X (axisLabel p x (d x) t) i j := by
  classical
  have start : r ∈ segment p (d x) x := mem.mpr ⟨d x,le_rfl,hd.reaches x⟩
  obtain ⟨j,hj,hit,sz⟩ := hd.offCount start i
  rw [hd.length] at sz
  obtain ⟨m,hm,e⟩ := mem.mp hit
  have eql := hd.iter hm
  rw [e] at eql
  have dep := hd.iter hj
  have up := hi i
  refine ⟨d x-m,j,by omega,by omega,?_⟩
  unfold axisLabel
  rw [show d x-(d x-m)=m by omega,e]
  exact ancestorWalk hd ok hj

def markedSpine (X : ι → E) (r : ι) (A : ℕ → ι) (h : ℕ) :=
  A 0 = r ∧ h < Fintype.card ι ∧
  (∀ a b, a ≤ b → b ≤ h → walk X (A a) (A b) (b-a)) ∧
  ∀ a ≤ h, ∀ i, walk X (A a) i (h-a) ∨
    ∃ t < a, walk X (A t) i (Fintype.card ι-1-h)

theorem withSpine (tree : rooted r p) (ok : Separation.allowed X r p) :
    ∃ (A : ℕ → ι) (h : ℕ), markedSpine X r A h := by
  classical
  obtain ⟨d,hd⟩ := depthExists tree
  obtain ⟨x,_,greatest⟩ := Finset.exists_max_image Finset.univ d ⟨r,Finset.mem_univ _⟩
  have le (i) := greatest i (Finset.mem_univ _)
  have count := Finset.card_le_univ (segment p (d x) x)
  rw [hd.length] at count
  let A := axisLabel p x (d x)
  refine ⟨A,d x,?_,by omega,fun _ _ ab be => between hd ok x ab be,?_⟩
  · simpa [A,axisLabel] using hd.reaches x
  intro a _ i
  obtain ⟨t,j,up,sz,w⟩ := attaches hd ok le i
  rcases lt_or_ge t a with lt|leq
  · exact Or.inr ⟨t,lt,Walk.pad w (by omega)⟩
  left
  have link : walk X (A a) (A t) (t-a) := between hd ok x leq (by omega)
  have join {a b c : E} {u v : ℕ} (l : Walk (hull X) 0 u a b) (r : Walk (hull X) 0 v b c) :
      Walk (hull X) 0 (u+v) a c := by
    induction l with
    | nil => simpa using r
    | cons h e _ ih =>
      rw [Nat.succ_add]
      exact .cons h e (ih r)
  exact Walk.pad (join link w) (by omega)

end V13.FanCover
#print axioms V13.FanCover.between
#print axioms V13.FanCover.attaches
#print axioms V13.FanCover.withSpine
