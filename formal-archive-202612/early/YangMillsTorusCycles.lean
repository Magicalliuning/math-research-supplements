import Mathlib.Tactic

/-! Integer cells and nearest-neighbour steps in a Wilson torus with a spatial shift. -/
namespace YangMillsTorusCycles
abbrev Cell := ℤ × ℤ

def rel (L s r : ℤ) (u v : Cell) : Prop :=
  ∃ a b : ℤ, v.1 = u.1+L*a+s*b ∧ v.2 = u.2+r*b

def lattice (L s r : ℤ) : Setoid Cell where
  r := rel L s r
  iseqv := {
    refl := fun u => ⟨0,0,by ring,by ring⟩
    symm := by
      rintro x y ⟨a,b,h,k⟩
      exact ⟨-a,-b,by linarith,by linarith⟩
    trans := by
      rintro x y z ⟨a,b,h,k⟩ ⟨c,d,s,t⟩
      exact ⟨a+c,b+d,by linarith,by linarith⟩ }

/-- Changing the screw-period basis is an exact integer identity. -/
theorem swap_iff (p n r : ℤ) (u v : Cell) :
    rel (p*n) n r u v ↔ rel (p*r) r n u.swap v.swap := by
  constructor
  · rintro ⟨a,b,h,k⟩
    exact ⟨-a,p*a+b,by change v.2 = _; dsimp; linarith,
      by change v.1 = _; dsimp; linarith⟩
  · rintro ⟨c,d,h,k⟩
    change v.2 = u.2 + p*r*c+r*d at h
    change v.1 = u.1 + n*d at k
    exact ⟨-c,p*c+d,by linarith,by linarith⟩

/-- Every Fourier twist can be re-sliced. Here s=g*h, L=g*l and
a*h+b*l=1; the other spatial extent is l*r and the new twist is a*r. -/
theorem bezout_swap (g l h a b r : ℤ) (bez : a*h+b*l=1) (u v : Cell) :
    rel (g*l) (g*h) r u v ↔ rel (l*r) (a*r) g u.swap v.swap := by
  constructor
  · rintro ⟨i,j,hx,ht⟩
    refine ⟨b*j-a*i,l*i+h*j,?_,?_⟩
    · change v.2 = u.2 + _ + _
      nlinarith only [ht,congrArg (fun z : ℤ => r*j*z) bez]
    · change v.1 = u.1 + _
      linarith only [hx]
  · rintro ⟨i,j,ht,hx⟩
    change v.2 = u.2+(l*r)*i+(a*r)*j at ht
    change v.1 = u.1+g*j at hx
    refine ⟨-h*i+b*j,l*i+a*j,?_,?_⟩
    · nlinarith only [hx,congrArg (fun z : ℤ => g*j*z) bez]
    · linarith only [ht]

def swapTorus (p n r : ℤ) :
    Quotient (lattice (p*n) n r) ≃ Quotient (lattice (p*r) r n) where
  toFun := Quotient.map' Prod.swap (fun u v => (swap_iff p n r u v).mp)
  invFun := Quotient.map' Prod.swap (fun u v h => (swap_iff p n r u.swap v.swap).mpr h)
  left_inv := by intro x; induction x using Quotient.inductionOn; rfl
  right_inv := by intro x; induction x using Quotient.inductionOn; rfl

def shift (L s r : ℤ) (a : Cell) :
    Quotient (lattice L s r) → Quotient (lattice L s r) :=
  Quotient.map' (fun u => u+a) (by
    rintro u v ⟨i,j,h,k⟩
    exact ⟨i,j,by change v.1+a.1 = u.1+a.1+L*i+s*j; linarith,
      by change v.2+a.2 = u.2+a.2+r*j; linarith⟩)

theorem swap_shift (p n r : ℤ) (a : Cell) (u : Quotient (lattice (p*n) n r)) :
    swapTorus p n r (shift (p*n) n r a u) = shift (p*r) r n a.swap (swapTorus p n r u) := by
  induction u using Quotient.inductionOn
  rfl
end YangMillsTorusCycles
