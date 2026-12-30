import BabaiSeressAmbientPeriod

/-! # 用循环坐标构造四次幂的近似对合 -/

namespace BabaiSeressOrbitMultiplier

open Equiv Equiv.Perm Finset Function BabaiSeressLetterPeriods BabaiSeressBrokenEdges
open scoped Classical

variable {X : Type*} [Fintype X]

private noncomputable def origin (g : Perm X) (x : X) : X :=
  (Quotient.mk (SameCycle.setoid g) x).out

omit [Fintype X] in
private theorem reaches (g : Perm X) (x : X) : g.SameCycle (origin g x) x := by
  apply @Quotient.exact _ (SameCycle.setoid g)
  exact Quotient.out_eq _

omit [Fintype X] in
private theorem same_origin {g : Perm X} {x y : X} (same : g.SameCycle x y) :
    origin g x=origin g y :=
  congrArg Quotient.out (@Quotient.sound _ (SameCycle.setoid g) _ _ same)

private noncomputable def index (g : Perm X) (x : X) :=
  Classical.choose ((reaches g x).exists_nat_pow_eq)

private theorem at_index (g : Perm X) (x : X) : (g^(index g x)) (origin g x)=x :=
  Classical.choose_spec ((reaches g x).exists_nat_pow_eq)

/-- For a chosen origin on each cycle, multiply the orbit coordinate by `b`. -/
noncomputable def scale (g : Perm X) (b : ℕ) (x : X) :=
  (g^(index g x))^[b] (origin g x)

omit [Fintype X] in
private theorem equal_powers_at {p q : Perm X} (comm : Commute p q) {x : X}
    (eq : p x=q x) (b : ℕ) : (p^b) x=(q^b) x := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [pow_succ p,pow_succ' q,mul_apply,mul_apply,eq,← ih]
    exact congrArg (fun u : Perm X => u x) (comm.pow_left b).eq

private theorem scaled (g : Perm X) {o x : X} (ho : origin g x=o)
    {k : ℕ} (pos : (g^k) o=x) (b : ℕ) : scale g b x=(g^(k*b)) o := by
  have val := at_index g x
  rw [ho] at val
  have e := equal_powers_at (((Commute.refl g).pow_left (index g x)).pow_right k) (val.trans pos.symm) b
  unfold scale
  rw [ho,← Perm.coe_pow,pow_mul]
  exact e

private theorem scale_action (g : Perm X) (b : ℕ) (x : X) :
    scale g b (g x)=(g^b) (scale g b x) := by
  let k := index g x
  let o := origin g x
  have pos : (g^k) o=x := at_index g x
  have same : origin g (g x)=o := (same_origin (g := g) (show g.SameCycle x (g x) by simpa using (SameCycle.rfl : g.SameCycle x x))).symm
  have next : (g^(k+1)) o=g x := by rw [pow_succ',mul_apply,pos]
  rw [scaled g same next,scaled g (o := o) rfl pos,Nat.succ_mul,pow_add,← mul_apply]
  exact congrArg (fun p : Perm X => p o) (((Commute.refl g).pow_left (k*b)).pow_right b).eq

private theorem fixed_iff (g : Perm X) {x y : X} (same : g.SameCycle x y) (m : ℕ) :
    (g^m) x=x ↔ (g^m) y=y := by
  obtain ⟨j,rfl⟩ := same.exists_nat_pow_eq
  have c := (((Commute.refl g).pow_left m).pow_right j).eq
  have e := congrArg (fun t : Perm X => t x) c
  change (g^m) ((g^j) x)=(g^j) ((g^m) x) at e
  rw [e]; exact (g^j).injective.eq_iff.symm

private theorem on_orbit (g : Perm X) (b : ℕ) (x : X) : g.SameCycle x (scale g b x) := by
  have e := scaled g rfl (at_index g x) b
  rw [e]
  exact (reaches g x).symm.trans (sameCycle_pow_right.mpr SameCycle.rfl)

private theorem scale_twice (g : Perm X) (b m c : ℕ) (factor : b*b=1+m*c)
    {x : X} (fix : (g^m) x=x) : scale g b (scale g b x)=x := by
  let o := origin g x
  let k := index g x
  have pos : (g^k) o=x := at_index g x
  have first := scaled g (o := o) rfl pos b
  have same : origin g (scale g b x)=o := (same_origin (on_orbit g b x)).symm
  have ofix : (g^m) o=o := (fixed_iff g (reaches g x) m).mpr fix
  have many := IsFixedPt.perm_pow (show IsFixedPt (g^m : Perm X) o from ofix) (c*k)
  have zero : (g^(m*(c*k))) o=o := by rw [pow_mul]; exact many
  rw [scaled g same first.symm,show k*b*b=k+m*(c*k) by rw [Nat.mul_assoc,factor]; ring,
    pow_add,mul_apply,zero,pos]

variable [DecidableEq X]

private noncomputable def turn (g : Perm X) (x : X) : X :=
  if (g^15) x=x then scale g 4 x else x

private theorem turn_twice (g : Perm X) (x : X) : turn g (turn g x)=x := by
  by_cases f : (g^15) x=x
  · have fresh := (fixed_iff g (on_orbit g 4 x) 15).mp f
    simp only [turn,if_pos f,if_pos fresh]
    exact scale_twice g 4 15 1 (by decide) f
  · simp only [turn,if_neg f]

private noncomputable def comparison (g : Perm X) : Perm X where
  toFun := turn g
  invFun := turn g
  left_inv := turn_twice g
  right_inv := turn_twice g

/-- The exact exceptional set for this involution is the support of the
fifteenth power. No hypothesis on the input permutation is needed. -/
theorem period_involution (g : Perm X) :
    ∃ h : Perm X, h^2=1 ∧ breaks (g^4) (h*g*h⁻¹)=(g^15).support := by
  let h := comparison g
  have square : h^2=1 := by ext1 x; exact turn_twice g x
  refine ⟨h,square,?_⟩
  ext x
  have same : g.SameCycle x (g x) := (SameCycle.rfl : g.SameCycle x x).apply_right
  have hits {z : X} (a : (g^15) z=z) : h z=scale g 4 z := if_pos a
  have outside {z : X} (a : (g^15) z≠z) : h z=z := if_neg a
  rw [breaks,mem_filter,Perm.mem_support]
  simp only [mem_univ,true_and]
  change (h (g (h x))≠(g^4) x ∧ h (g (h x))≠(g^4).symm x) ↔ _
  by_cases good : (g^15) x=x
  · have orbit : g.SameCycle x (h x) := (hits good).symm ▸ on_orbit g 4 x
    have a := (fixed_iff g orbit 15).mp good
    have b := (fixed_iff g orbit.apply_right 15).mp good
    have eq : h (g (h x))=(g^4) x := by
      rw [hits b,scale_action,← hits a]; exact congrArg (fun z => (g^4) z) (turn_twice g x)
    simp [eq,good]
  · rw [outside good,outside (fun z => good ((fixed_iff g same 15).mpr z))]
    apply iff_of_true _ good
    constructor
    · intro eq
      have fixed : (g^3) x=x := g.injective (by
        rw [show (4:ℕ)=1+3 by decide,pow_add,pow_one,mul_apply] at eq; exact eq.symm)
      exact good (show (g^15) x=x by rw [show (15:ℕ)=3*5 by decide,pow_mul]; exact IsFixedPt.perm_pow (show IsFixedPt (g^3 : Perm X) x from fixed) 5)
    · intro eq
      have fixed : (g^5) x=x := (congrArg (fun z => (g^4) z) eq).trans ((g^4).apply_symm_apply x)
      exact good (show (g^15) x=x by rw [show (15:ℕ)=5*3 by decide,pow_mul]; exact IsFixedPt.perm_pow (show IsFixedPt (g^5 : Perm X) x from fixed) 3)

end BabaiSeressOrbitMultiplier

#print axioms BabaiSeressOrbitMultiplier.period_involution
