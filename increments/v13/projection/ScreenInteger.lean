import ScreenLift

/-! An integer checker for a fixed footprint. The height vector is
arbitrary and the centroid still uses the original volume integral. -/
open V13.Partition
namespace V13.Screen
abbrev IP := ℤ × ℤ

def detI (p q : IP) := p.1*q.2-p.2*q.1
def turnI (p q r : IP) := detI p q + detI q r + detI r p
def gapI (b : ℤ) (p q u v : IP) :=
  (u.1-v.1)*(p.1-q.1)+(u.2-v.2)*(p.2-q.2)-(p.1+q.1-4*b)*detI p q ^ 2

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def innerI (p : ι → IP) (i j : ι) :=
  decide ((∃ k, turnI (p i) (p j) (p k)<0) ∧ (∃ t, 0<turnI (p i) (p j) (p t)))

def independentI (p : ι → IP) := decide
  (∀ i j k, i ≠ j → k ≠ i → k ≠ j → turnI (p i) (p j) (p k) ≠ 0)

def pairI (p u : ι → IP) (b : ℤ) :=
  decide (∀ i j, i ≠ j →
    if innerI p i j then 0 ≤ gapI b (p i) (p j) (u i) (u j)
    else gapI b (p i) (p j) (u i) (u j) ≤ 0)

def shiftI (p : ι → IP) (r : ι) : ι → IP := fun i => p i - p r

noncomputable section

def embed (p : IP) : Plan := (p.1,p.2)

theorem turnCast (p q r : IP) :
    area (embed p) (embed q) (embed r) = (turnI p q r:ℝ) := by
  simp [embed,area,cross,detI,turnI]

theorem gapCast (p q u v : IP) (b : ℤ) :
    gap b (embed p) (embed q) (embed u) (embed v) = (gapI b p q u v:ℝ) := by
  simp [embed,gap,gapI,cross,dot,detI]

variable {p u : ι → IP} {b : ℤ}

theorem regular (h : independentI p = true) : proper (embed ∘ p) := by
  have g := of_decide_eq_true h
  intro i j k a c e
  simp only [Function.comp_apply,turnCast]
  exact_mod_cast g i j k a c e

omit [DecidableEq ι] in
theorem bothI (p : ι → IP) (i j : ι) :
    internal (embed ∘ p) i j ↔ innerI p i j = true := by
  simp only [internal,innerI,Function.comp_apply,turnCast,decide_eq_true_eq,
    Int.cast_pos]
  exact ⟨fun ⟨k,l,h,e⟩ => ⟨⟨k,by exact_mod_cast h⟩,⟨l,e⟩⟩,fun ⟨⟨k,h⟩,⟨l,e⟩⟩ => ⟨k,l,by exact_mod_cast h,e⟩⟩

theorem soundI (h : pairI p u b = true) : tested (embed ∘ p) (embed ∘ u) b := by
  have rule := of_decide_eq_true h
  intro i j ne
  have q := rule i j ne
  simp only [bothI,Function.comp_apply,gapCast]
  constructor
  · intro k
    rw [if_pos k] at q
    exact_mod_cast q
  intro k
  rw [if_neg k] at q
  exact_mod_cast q

end

section
variable {α : Type} [LinearOrder α] [Fintype α] {v : α → E} {x y : Form}
  {P U : α → IP} {B : ℤ} {r : α}

theorem checkedLower (body : Body (hull v)) (px : ∀ i, x (v i)=(P i).1)
    (py : ∀ i, y (v i)=(P i).2)
    (pos : independentI (shiftI P r) = true)
    (pass : pairI (shiftI P r) U (B-(P r).1) = true) :
    (B:ℝ) ≤ x (centroid (hull v)) := by
  have eq : footprint x y v r = embed ∘ shiftI P r := by
    funext i
    simp [footprint,projected,image,embed,shiftI,px,py]
  have a := regular pos
  have h := soundI pass
  rw [← eq] at a h
  have e := allHeights body r a h
  rw [px,Int.cast_sub] at e
  linarith only [e]

end
end V13.Screen
#print axioms V13.Screen.regular
#print axioms V13.Screen.soundI
#print axioms V13.Screen.checkedLower
