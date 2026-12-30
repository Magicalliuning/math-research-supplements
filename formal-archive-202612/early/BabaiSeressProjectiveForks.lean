import BabaiSeressProjectiveLine

/-! # Frobenius with independently prescribed second edges on a projective line -/

namespace BabaiSeressProjectiveLine

open Equiv Equiv.Perm Finset Function

variable {K : Type*} [Field K] [DecidableEq K]

private def invPoint : Line K → Line K
  | none => some 0
  | some x => if x=0 then none else some x⁻¹

private def inversion : Perm (Line K) where
  toFun := invPoint
  invFun := invPoint
  left_inv := by
    rintro (_|x)
    · simp [invPoint]
    · by_cases h : x=0 <;> simp [invPoint,h]
  right_inv := by
    rintro (_|x)
    · simp [invPoint]
    · by_cases h : x=0 <;> simp [invPoint,h]

private theorem inv_twisted : Twisted (1 : K ≃+* K) inversion := by
  let s : Line K → K := fun x => match x with
    | none => 1
    | some z => if z=0 then 1 else z⁻¹
  apply projectivity inversion 0 1 1 0 (by simp) s
  · rintro (_|z); · exact one_ne_zero
    by_cases h : z=0 <;> simp [s,h]
  · rintro (_|z); · simp [inversion,invPoint,vector,s]
    by_cases h : z=0 <;> simp [s,inversion,invPoint,vector,h]

private def affine (b a : K) (nz : a≠0) : Perm K where
  toFun x := a*x+b
  invFun y := (y-b)/a
  left_inv x := by field_simp; ring
  right_inv x := by field_simp; ring

private def affineLine (b a : K) (nz : a≠0) : Perm (Line K) := (affine b a nz).optionCongr

omit [DecidableEq K] in
private theorem affine_twisted (b a : K) (nz : a≠0) : Twisted 1 (affineLine b a nz) := by
  apply projectivity _ a b 0 1 (by simpa using nz) (fun x => match x with | none => a⁻¹ | some _ => 1)
  · rintro (_|x); · exact inv_ne_zero nz
    exact one_ne_zero
  · rintro (_|x)
    · change (1,0)=(a⁻¹*(a*1+b*0),a⁻¹*(0*1+1*0)); simp [nz]
    · change (a*x+b,1)=(1*(a*x+b*1),1*(0*x+1*1)); simp

private def normTriple (x y z : K) (zy : z≠y) : Perm (Line K) :=
  let h := affineLine (-x) 1 one_ne_zero
  let b := (z-x)⁻¹-(y-x)⁻¹
  let nz : b≠0 := sub_ne_zero.mpr (fun eq => zy (sub_left_injective (inv_injective eq)))
  affineLine (-(y-x)⁻¹/b) b⁻¹ (inv_ne_zero nz) * inversion * h

private theorem norm_data (x y z : K) (xy : x≠y) (zx : z≠x) (zy : z≠y) :
    let h := normTriple x y z zy
    Twisted 1 h ∧ h (some x)=none ∧ h (some y)=some 0 ∧ h (some z)=some 1 := by
  let b := (z-x)⁻¹-(y-x)⁻¹
  have nz : b≠0 := sub_ne_zero.mpr (fun eq => zy (sub_left_injective (inv_injective eq)))
  have proj := twisted_mul (twisted_mul (affine_twisted (-(y-x)⁻¹/b) b⁻¹ (inv_ne_zero nz)) (inv_twisted (K := K))) (affine_twisted (-x) 1 one_ne_zero)
  change Twisted 1 (affineLine (-(y-x)⁻¹/b) b⁻¹ (inv_ne_zero nz)*inversion*affineLine (-x) 1 one_ne_zero) ∧ _
  refine ⟨by simpa only [one_mul] using proj,?_,?_,?_⟩
  · simp [normTriple,affineLine,affine,inversion,invPoint,mul_apply]
  · simp [normTriple,affineLine,affine,inversion,invPoint,mul_apply,←sub_eq_add_neg,sub_ne_zero.mpr xy.symm]; ring
  · simp [normTriple,affineLine,affine,inversion,invPoint,mul_apply,←sub_eq_add_neg,sub_ne_zero.mpr zx]
    change b⁻¹*(z-x)⁻¹ + (-(y-x)⁻¹/b)=1
    calc
      _ = b⁻¹*b := by dsimp [b]; ring
      _ = _ := inv_mul_cancel₀ nz

def fieldAction (σ : K ≃+* K) : Perm (Line K) := σ.toEquiv.optionCongr

omit [DecidableEq K] in
theorem field_twisted (σ : K ≃+* K) : Twisted σ (fieldAction σ) := by
  have xy (x y : Line K) : bracket (fieldAction σ x) (fieldAction σ y)=σ (bracket x y) := by
    cases x <;> cases y <;> simp [fieldAction,bracket,vector]
  intro a b c x
  simp only [ratio,xy,map_div₀,map_mul]

/-- The labels are all points except the fixed first two. The products of any two
members disagree away from at most two points. -/
theorem projective_forks [Fintype K] (σ : K ≃+* K) (x : K) (xy : x≠σ x)
    (zx : σ (σ x)≠x) :
    ∃ w : {a : K // a≠0} → Perm (Line K),
      (∀ a, Twisted σ (w a) ∧ IsConj (fieldAction σ) (w a) ∧
        w a none=some 0 ∧ w a (some 0)=some a.val) ∧
      ∀ a b, a≠b → (fixedPoints (w a*w b*(w a)⁻¹*(w b)⁻¹)).card≤2 := by
  have zy := σ.injective.ne xy.symm
  let l := normTriple x (σ x) (σ (σ x)) zy
  obtain ⟨ltw,lx,ly,lz⟩ := norm_data x (σ x) (σ (σ x)) xy zx zy
  -- The frame already sends the three consecutive orbit points to infinity, zero, one.
  let d (a : {a : K // a≠0}) := affineLine 0 a.val a.2 * l
  let w (a : {a : K // a≠0}) := d a * fieldAction σ * (d a)⁻¹
  have dt (a) : Twisted 1 (d a) := by simpa only [one_mul] using twisted_mul (affine_twisted 0 a.val a.2) ltw
  have hit (a i) : w a (d a (some i))=d a (some (σ i)) := by
    change d a (fieldAction σ ((d a).symm (d a (some i))))=_; rw [symm_apply_apply]; rfl
  have dx (a) : d a (some x)=none := by change affineLine 0 _ _ (l (some x))=_; rw [show l (some x)=none from lx]; rfl
  have dy (a) : d a (some (σ x))=some 0 := by change affineLine 0 _ _ (l (some (σ x)))=_; rw [show l (some (σ x))=some 0 from ly]; simp [affineLine,affine]
  have dz (a) : d a (some (σ (σ x)))=some a.val := by change affineLine 0 _ _ (l (some (σ (σ x))))=_; rw [show l (some (σ (σ x)))=some 1 from lz]; simp [affineLine,affine]
  have e1 (a) := (dx a ▸ hit a x).trans (dy a)
  have e2 (a) := (dy a ▸ hit a (σ x)).trans (dz a)
  have wt (a) : Twisted σ (w a) := by simpa using twisted_mul (twisted_mul (dt a) (field_twisted σ)) (twisted_inv (dt a))
  refine ⟨w,fun a => ⟨wt a,isConj_iff.mpr ⟨d a,rfl⟩,e1 a,e2 a⟩,?_⟩
  intro a b ab
  have trivial : σ*σ*σ⁻¹*σ⁻¹=1 := by group
  have comm : Twisted 1 (w a*w b*(w a)⁻¹*(w b)⁻¹) := by
    simpa only [trivial] using twisted_mul (twisted_mul (twisted_mul (wt a) (wt b)) (twisted_inv (wt a))) (twisted_inv (wt b))
  apply projective_fixed comm
  intro eq
  have same : w a*w b=w b*w a := calc
    _ = (w a*w b*(w a)⁻¹*(w b)⁻¹)*(w b*w a) := by group
    _ = _ := by rw [eq,one_mul]
  have chaos := congrArg (fun p : Perm (Line K) => p none) same
  change w a (w b none)=w b (w a none) at chaos
  rw [e1,e1,e2,e2] at chaos; exact ab (Subtype.ext (Option.some.inj chaos))

private def turn3 : Perm (Line K) := affineLine 0 (-1) (neg_ne_zero.mpr one_ne_zero) * inversion * affineLine (-1) 1 one_ne_zero

omit [DecidableEq K] in
private theorem twisted_power {σ : K ≃+* K} {h : Perm (Line K)} (tw : Twisted σ h) (j : ℕ) : Twisted (σ^j) (h^j) := by
  induction j with
  | zero => simpa only [pow_zero] using (twisted_one (K := K))
  | succ j ih => simpa only [pow_succ] using twisted_mul ih tw

/-- Each branch is an actual three-cycle through infinity, zero and its label.
The conjugators are even, and the same Frobenius twist is used on every branch. -/
theorem projective_triangles [Fintype K] (σ : K ≃+* K) (period : σ^7=1)
    (roots : ∀ a : K, ∃ r, r*r=a) :
    ∃ w : {a : K // a≠0} → Perm (Line K),
      (∀ a, Twisted σ (w a) ∧ (w a)^21=1 ∧ w a none=some 0 ∧ w a (some 0)=some a.val ∧ w a (some a.val)=none) ∧
      (∀ a b, ∃ h : Perm (Line K), sign h=1 ∧ h*w a*h⁻¹=w b) ∧
      ∀ a b, a≠b → (fixedPoints (w a*w b*(w a)⁻¹*(w b)⁻¹)).card≤2 := by
  classical
  let t := turn3 (K := K)
  have plain : Twisted 1 t := by
    change Twisted 1 (affineLine 0 (-1:K) (neg_ne_zero.mpr one_ne_zero)*inversion*affineLine (-1) 1 one_ne_zero)
    simpa only [one_mul] using twisted_mul (twisted_mul (affine_twisted 0 (-1:K) (neg_ne_zero.mpr one_ne_zero)) inv_twisted) (affine_twisted (-1:K) 1 one_ne_zero)
  let g := t*fieldAction σ
  have tw : Twisted σ g := by simpa only [one_mul] using twisted_mul plain (field_twisted σ)
  have f0 : g none=some 0 := by simp [g,t,turn3,affineLine,affine,fieldAction,inversion,invPoint,mul_apply]
  have f1 : g (some 0)=some 1 := by simp [g,t,turn3,affineLine,affine,fieldAction,inversion,invPoint,mul_apply]
  have f2 : g (some 1)=none := by simp [g,t,turn3,affineLine,affine,fieldAction,inversion,invPoint,mul_apply]
  have kill : g^21=1 := by
    have s21 : σ^21=1 := by rw [show (21:ℕ)=7*3 by decide,pow_mul,period,one_pow]
    apply identity_of_three (s21 ▸ twisted_power tw 21) (a := none) (b := some 0) (c := some 1) (by simp) (by simp) (by simp)
    all_goals
      rw [show (21:ℕ)=3*7 by decide,pow_mul]
      apply IsFixedPt.perm_pow (e := g^3)
      change g (g (g _))=_
      simp only [f0,f1,f2]
  choose r rr using roots
  have nz (a : {a : K // a≠0}) : r a.val≠0 := fun h => a.2 (by rw [←rr a.val,h,zero_mul])
  let e (a) := affineLine 0 (r a.val) (nz a)
  let d (a) := e a*e a
  have even (a) : sign (d a)=1 := by rw [show d a=e a*e a from rfl,map_mul,Int.units_mul_self]
  have ordinary (a) : Twisted 1 (d a) := by simpa only [one_mul] using twisted_mul (affine_twisted 0 (r a.val) (nz a)) (affine_twisted 0 (r a.val) (nz a))
  let w (a) := d a*g*(d a)⁻¹
  have intertwines (a) (x : Line K) : w a (d a x)=d a (g x) := by change d a (g ((d a).symm (d a x)))=_; rw [symm_apply_apply]
  have p0 (a) : d a none=none := rfl
  have p1 (a) : d a (some 0)=some 0 := by simp [d,e,affineLine,affine,mul_apply]
  have p2 (a) : d a (some 1)=some a.val := by simp [d,e,affineLine,affine,mul_apply,rr]
  have edge0 (a) : w a none=some 0 := by simpa only [p0,f0,p1] using intertwines a none
  have edge1 (a) : w a (some 0)=some a.val := by simpa only [p1,f1,p2] using intertwines a (some 0)
  have edge2 (a) : w a (some a.val)=none := by simpa only [p2,f2,p0] using intertwines a (some 1)
  have wt (a) : Twisted σ (w a) := by simpa using twisted_mul (twisted_mul (ordinary a) tw) (twisted_inv (ordinary a))
  refine ⟨w,fun a => ⟨wt a,?_,edge0 a,edge1 a,edge2 a⟩,fun a b => ?_,?_⟩
  · have classEq : IsConj g (w a) := isConj_iff.mpr ⟨d a,rfl⟩
    obtain ⟨c,eq⟩ := isConj_iff.mp (IsConj.pow 21 classEq)
    simpa only [kill,mul_one,mul_inv_cancel] using eq.symm
  · refine ⟨d b*(d a)⁻¹,by simp [even],?_⟩; dsimp [w]; group
  · intro a b ab
    have tr : σ*σ*σ⁻¹*σ⁻¹=1 := by group
    apply projective_fixed (tr ▸ twisted_mul (twisted_mul (twisted_mul (wt a) (wt b)) (twisted_inv (wt a))) (twisted_inv (wt b)))
    intro eq
    have same : w a*w b=w b*w a := calc
      _ = (w a*w b*(w a)⁻¹*(w b)⁻¹)*(w b*w a) := by group
      _ = _ := by rw [eq,one_mul]
    have witness := congrArg (fun p : Perm (Line K) => p none) same
    change w a (w b none)=w b (w a none) at witness
    rw [edge0,edge0,edge1,edge1] at witness
    exact ab (Subtype.ext (Option.some.inj witness))

end BabaiSeressProjectiveLine
