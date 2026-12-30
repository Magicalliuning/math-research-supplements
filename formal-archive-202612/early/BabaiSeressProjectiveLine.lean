import BabaiSeressForkedEdges
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Fixed points of permutations preserving the cross-ratio up to a field automorphism -/

namespace BabaiSeressProjectiveLine

open Equiv Equiv.Perm Finset Function

abbrev Line (K : Type*) := Option K
variable {K : Type*} [Field K]

def vector : Line K → K × K
  | none => (1,0)
  | some z => (z,1)

def bracket (x y : Line K) : K := (vector x).1*(vector y).2-(vector x).2*(vector y).1

private theorem bracket_ne {x y : Line K} (h : x≠y) : bracket x y≠0 := by
  cases x <;> cases y <;> simp_all [bracket,vector,sub_ne_zero]

private theorem eq_of_bracket {x y : Line K} (h : bracket x y=0) : x=y := by
  by_contra ne; exact bracket_ne ne h

def ratio (a b c x : Line K) := bracket x b * bracket c a / (bracket x a * bracket c b)

private theorem ratio_inj {a b c x y : Line K} (ab : a≠b) (ca : c≠a) (cb : c≠b)
    (xa : x≠a) (ya : y≠a) (h : ratio a b c x=ratio a b c y) : x=y := by
  have eq := (div_eq_div_iff (mul_ne_zero (bracket_ne xa) (bracket_ne cb)) (mul_ne_zero (bracket_ne ya) (bracket_ne cb))).mp h
  have plucker : bracket x b*bracket y a-bracket y b*bracket x a=bracket x y*bracket b a := by unfold bracket; ring
  have zero : (bracket x b*bracket y a-bracket y b*bracket x a)*(bracket c a*bracket c b)=0 := by linear_combination eq
  have first := (mul_eq_zero.mp zero).resolve_right (mul_ne_zero (bracket_ne ca) (bracket_ne cb))
  rw [plucker] at first
  exact eq_of_bracket ((mul_eq_zero.mp first).resolve_right (bracket_ne ab.symm))

/-- All four entries may coincide. The chosen ratio is field-valued, with `x=a`
handled separately whenever injectivity is used. -/
def Twisted (σ : K ≃+* K) (p : Perm (Line K)) :=
  ∀ a b c x, ratio (p a) (p b) (p c) (p x)=σ (ratio a b c x)

theorem twisted_one : Twisted (1 : K ≃+* K) 1 := fun _ _ _ _ => rfl

theorem twisted_mul {σ τ : K ≃+* K} {p q : Perm (Line K)} (hp : Twisted σ p) (hq : Twisted τ q) : Twisted (σ*τ) (p*q) := by
  intro a b c x; change ratio (p (q a)) (p (q b)) (p (q c)) (p (q x))=_
  rw [hp,hq]; rfl

theorem twisted_inv {σ : K ≃+* K} {p : Perm (Line K)} (hp : Twisted σ p) : Twisted σ⁻¹ p⁻¹ := by
  intro a b c x; apply σ.injective
  have eq := hp (p.symm a) (p.symm b) (p.symm c) (p.symm x)
  change σ (ratio (p.symm a) (p.symm b) (p.symm c) (p.symm x))=σ (σ.symm _)
  simpa only [apply_symm_apply,RingEquiv.apply_symm_apply] using eq.symm

theorem projectivity (p : Perm (Line K)) (A B C D : K) (det : A*D-B*C≠0)
    (s : Line K → K) (nz : ∀ x, s x≠0)
    (form : ∀ x, vector (p x)=(s x*(A*(vector x).1+B*(vector x).2),s x*(C*(vector x).1+D*(vector x).2))) :
    Twisted 1 p := by
  have scale (x y : Line K) : bracket (p x) (p y)=(A*D-B*C)*s x*s y*bracket x y := by
    unfold bracket; rw [form,form]; dsimp; ring
  intro a b c x
  let t := (A*D-B*C)^2*s a*s b*s c*s x
  have tn : t≠0 := by dsimp [t]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ det) (nz a)) (nz b)) (nz c)) (nz x)
  unfold ratio
  rw [scale,scale,scale,scale]
  change _=bracket x b*bracket c a/(bracket x a*bracket c b)
  calc
    _ = (t*(bracket x b*bracket c a))/(t*(bracket x a*bracket c b)) := by congr 1 <;> dsimp [t] <;> ring
    _ = _ := mul_div_mul_left _ _ tn

/-- A projectivity which fixes three distinct points is the identity. -/
theorem identity_of_three {p : Perm (Line K)} (hp : Twisted 1 p) {a b c : Line K}
    (ab : a≠b) (ca : c≠a) (cb : c≠b) (fa : p a=a) (fb : p b=b) (fc : p c=c) : p=1 := by
  ext1 x
  change p x=x
  by_cases eq : x=a
  · exact eq ▸ fa
  · have other : p x≠a := fa ▸ p.injective.ne eq
    exact ratio_inj ab ca cb other eq (by have t := hp a b c x; rw [fa,fb,fc] at t; exact t)

variable [Fintype K] [DecidableEq K]

def fixedPoints {Y : Type*} [Fintype Y] [DecidableEq Y] (p : Perm Y) := univ.filter fun x => p x=x

omit [Field K] in
private theorem three {p : Perm (Line K)} (many : 2<(fixedPoints p).card) :
    ∃ a b c : Line K, a≠b ∧ c≠a ∧ c≠b ∧ p a=a ∧ p b=b ∧ p c=c := by
  obtain ⟨v⟩ := Embedding.nonempty_of_card_le (show Fintype.card (Fin 3)≤Fintype.card (fixedPoints p) by simp only [Fintype.card_fin,Fintype.card_coe]; omega)
  let u := v.trans (Embedding.subtype _)
  have f (i) : p (u i)=u i := (mem_filter.mp (v i).2).2
  exact ⟨u 0,u 1,u 2,u.injective.ne (by decide),u.injective.ne (by decide),u.injective.ne (by decide),f _,f _,f _⟩

theorem projective_fixed {p : Perm (Line K)} (hp : Twisted 1 p) (ne : p≠1) : (fixedPoints p).card≤2 := by
  by_contra! many
  obtain ⟨_,_,_,ab,ca,cb,fa,fb,fc⟩ := three many
  exact ne (identity_of_three hp ab ca cb fa fb fc)

/-- A fixed frame embeds every other fixed point except its pole into the fixed field. -/
theorem twisted_fixed {σ : K ≃+* K} {p : Perm (Line K)} (hp : Twisted σ p) :
    (fixedPoints p).card≤ max 2 ((fixedPoints σ.toEquiv).card+1) := by
  by_cases many : 2<(fixedPoints p).card
  · obtain ⟨a,b,c,ab,ca,cb,fa,fb,fc⟩ := three many
    let r := (fixedPoints p).erase a
    let encode (x : r) : fixedPoints σ.toEquiv := ⟨ratio a b c x, mem_filter.mpr ⟨mem_univ _,by
      have fx := (mem_filter.mp (mem_of_mem_erase x.2)).2
      change σ (ratio a b c x)=ratio a b c x
      simpa only [fa,fb,fc,fx] using (hp a b c x).symm⟩⟩
    have size := Fintype.card_le_of_injective encode (fun x y eq => Subtype.ext (ratio_inj ab ca cb (ne_of_mem_erase x.2) (ne_of_mem_erase y.2) (congrArg Subtype.val eq)))
    simp only [Fintype.card_coe,r] at size
    have mem : a∈fixedPoints p := mem_filter.mpr ⟨mem_univ _,fa⟩
    rw [card_erase_of_mem mem] at size; omega
  · omega

end BabaiSeressProjectiveLine
