import BabaiSeressColorPowers
import Mathlib.Algebra.Order.Chebyshev

/-! # A sharp lower bound on crossings averaged over a coset -/

namespace BabaiSeressCrossingFloor

open Equiv Finset
open scoped Classical

private theorem paired_squares {I : Type*} [Fintype I] (u v : I → ℚ) :
    (Fintype.card I : ℚ)*(∑ i, (u i-v i)^2) ≤ 2*∑ i, ∑ j, (u i-v j)^2 := by
  let n : ℚ := Fintype.card I
  have row (i : I) : (∑ j, (u i-v j)^2)=n*u i^2-(2*u i)*(∑ j, v j)+∑ j, v j^2 := by
    simp [n,sub_sq,sum_add_distrib,sum_sub_distrib,←mul_sum]
  have twice : (∑ i, ∑ j, (u i-v j)^2)=
      n*(∑ i, u i^2)-2*(∑ i, u i)*(∑ i, v i)+n*(∑ i, v i^2) := by
    simp only [row,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,sum_const,card_univ,nsmul_eq_mul,n]
  have cross := sq_sum_le_card_mul_sum_sq (s := (univ : Finset I)) (f := fun i => u i+v i)
  have plus : (∑ i, (u i+v i)^2)=(∑ i,u i^2)+2*(∑ i, u i*v i)+(∑ i,v i^2) := by
    simp_rw [add_sq,mul_assoc,sum_add_distrib,←mul_sum]
  have minus : (∑ i, (u i-v i)^2)=(∑ i,u i^2)-2*(∑ i, u i*v i)+(∑ i,v i^2) := by
    simp_rw [sub_sq,mul_assoc,sum_add_distrib,sum_sub_distrib,←mul_sum]
  rw [card_univ,plus,sum_add_distrib] at cross
  rw [twice,minus]
  dsimp [n]
  nlinarith only [cross,sq_nonneg ((∑ i, u i)-(∑ i,v i))]

private def gap {C : Type*} [DecidableEq C] (a b : C) : ℚ := if a=b then 0 else 1

private def ind {C : Type*} [DecidableEq C] (a c : C) : ℚ := if c=a then 1 else 0

private theorem colors {C : Type*} [Fintype C] [DecidableEq C] (a b : C) :
    (∑ c, (ind a c-ind b c)^2)=2*gap a b := by
  by_cases ab : a=b
  · simp [ab,gap]
  · have point (c : C) : (ind a c-ind b c)^2=ind a c+ind b c := by
      by_cases ca : c=a <;> by_cases cb : c=b <;> simp_all [ind]
    simp_rw [point]
    norm_num [sum_add_distrib,ind,gap,ab]

private theorem paired {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C] (A B : I → C) :
    (Fintype.card I : ℚ)*(∑ i, gap (A i) (B i))≤2*(∑ i, ∑ j, gap (A i) (B j)) := by
  have win := sum_le_sum (s := (univ : Finset C))
    (fun c _ => paired_squares (fun i => ind (A i) c) (fun i => ind (B i) c))
  rw [←mul_sum,←mul_sum,sum_comm (s := (univ : Finset C))] at win
  have all : (∑ c, ∑ i, ∑ j, (ind (A i) c-ind (B j) c)^2)=
      ∑ i, ∑ j, 2*gap (A i) (B j) := by
    rw [sum_comm]; apply sum_congr rfl; intro i _
    rw [sum_comm]; simp_rw [colors]
  rw [all] at win
  simp only [colors,←mul_sum] at win
  linarith

variable {X C H : Type*} [Fintype X] [Fintype C] [DecidableEq C] [Group H] [Fintype H]

private def count (r : X → C) (g : Perm X) : ℚ := ∑ x, gap (r x) (r (g x))

/-- For every finite group action and every permutation `g`, the uniform
average over `gH` is at least half the crossings of `g` itself. -/
theorem coset_floor (r : X → C) (g : Perm X) (act : H →* Perm X) :
    (Fintype.card H : ℚ)*(BabaiSeressLayerRepair.crossings r g).card ≤
      2*∑ h : H, ((BabaiSeressLayerRepair.crossings r (g*act h)).card : ℚ) := by
  classical
  have same (f : Perm X) : ((BabaiSeressLayerRepair.crossings r f).card : ℚ)=count r f := by
    simp only [BabaiSeressLayerRepair.crossings,card_filter,Nat.cast_sum,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero,ite_not,count,gap]
    exact sum_congr rfl (fun x _ => if_congr eq_comm rfl rfl)
  simp only [same]
  let A (x : X) (i : H) := r (act i x)
  let B (x : X) (i : H) := r (g (act i x))
  have diag (i : H) : (∑ x, gap (A x i) (B x i))=count r g :=
    Equiv.sum_comp (act i) (fun x => gap (r x) (r (g x)))
  have two (i j : H) : (∑ x, gap (A x i) (B x j))=count r (g*act (j*i⁻¹)) := by
    have hit (x : X) : (g*act (j*i⁻¹)) (act i x)=g (act j x) := by
      simp [map_mul,map_inv,Perm.mul_apply]
    simpa only [count,hit,A,B] using
      Equiv.sum_comp (act i) (fun x => gap (r x) (r ((g*act (j*i⁻¹)) x)))
  have pairs (i : H) : (∑ j, count r (g*act (j*i⁻¹)))=∑ j, count r (g*act j) :=
    Equiv.sum_comp (Equiv.mulRight i⁻¹) (fun j => count r (g*act j))
  have one := sum_le_sum (s := (univ : Finset X)) (fun x _ => paired (A x) (B x))
  rw [←mul_sum,←mul_sum,sum_comm (s := (univ : Finset X))] at one
  have rhs : (∑ x, ∑ i, ∑ j, gap (A x i) (B x j))=
      (Fintype.card H : ℚ)*∑ i, count r (g*act i) := by
    rw [sum_comm]
    calc
      _ = ∑ i, ∑ j, count r (g*act (j*i⁻¹)) := by
        apply sum_congr rfl; intro i _; rw [sum_comm]; simp only [two]
      _ = _ := by simp only [pairs,sum_const,card_univ,nsmul_eq_mul]
  rw [rhs] at one
  simp only [diag,sum_const,card_univ,nsmul_eq_mul] at one
  have pos : (0:ℚ)<Fintype.card H := by exact_mod_cast Fintype.card_pos
  exact (mul_le_mul_iff_right₀ pos).mp (by linarith only [one] :
    (Fintype.card H : ℚ)*((Fintype.card H : ℚ)*count r g)≤
      (Fintype.card H : ℚ)*(2*∑ i, count r (g*act i)))

open BabaiSeressPeriodicReturns BabaiSeressColorPowers BabaiSeressLayerRepair Function

private theorem mean_multiple (f : ℕ → ℚ) {L : ℕ} (hl : 0<L)
    (per : ∀ j, f (j+L)=f j) {k : ℕ} (hk : 0<k) : mean (k*L) f=mean L f := by
  have shift (s j : ℕ) : f (s*L+j)=f j := by
    induction s with
    | zero => simp
    | succ s ih => rw [Nat.succ_mul,Nat.add_right_comm,per,ih]
  have total (s : ℕ) : (∑ j ∈ range (s*L), f j)=(s:ℚ)*∑ j ∈ range L, f j := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.succ_mul,sum_range_add,ih]; simp only [shift,Nat.cast_succ]; ring
  unfold mean
  rw [total,Nat.cast_mul]
  field_simp

/-- The orbit-by-orbit average in `seed_of_mean_crossings` cannot reduce
the initial crossing count by more than a factor of two. -/
theorem mean_crossing_floor (r : X → ℕ) (g : Perm X) (a b : ℕ) :
    ((crossings r (g^a)).card : ℚ)≤2*meanCrossings r g a b := by
  classical
  let Y := ↥(univ.image r)
  let c (x : X) : Y := ⟨r x,mem_image_of_mem _ (mem_univ _)⟩
  have changeColor (w : Perm X) : crossings c w=crossings r w := by
    ext x
    simp only [crossings,mem_filter,mem_univ,true_and]
    apply not_congr
    change (⟨r (w x),_⟩ : Y)=⟨r x,_⟩ ↔ r (w x)=r x
    exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  let k := g^b
  let L := orderOf k
  let J := Subgroup.zpowers k
  let obs (x : X) (t : ℕ) : ℚ := if r ((g^(a+b*t)) x)=r x then 0 else 1
  have big : 0<L := orderOf_pos k
  have permPow (j : ℕ) : g^(a+b*j)=(g^a)*k^j := by rw [pow_add,pow_mul]
  have common (x : X) (j : ℕ) : obs x (j+L)=obs x j := by
    simp only [obs,permPow,pow_add,show k^L=1 from pow_orderOf_eq_one k,mul_one]
  have localAvg (x : X) : mean L (obs x)=mean (minimalPeriod (g : X → X) x) (obs x) := by
    let q := minimalPeriod (g : X → X) x
    have pos : 0<q := minimalPeriod_pos_of_mem_periodicPts (by
      rw [injective_iff_periodicPts_eq_univ.mp g.injective]; trivial)
    have per (j : ℕ) : obs x (j+q)=obs x j := by
      have ret : (g^(b*q)) x=x := by
        rw [Perm.coe_pow]; apply isPeriodicPt_iff_minimalPeriod_dvd.mpr
        exact dvd_mul_left _ _
      simp only [obs,Nat.mul_add,pow_add,Perm.mul_apply,ret]
    exact (mean_multiple (obs x) big (common x) pos).symm.trans
      ((congrArg (fun m => mean m (obs x)) (Nat.mul_comm q L)).trans (mean_multiple (obs x) pos per big))
  have floor := coset_floor c (g^a) J.subtype
  simp only [changeColor] at floor
  let e := finEquivZPowers (isOfFinOrder_of_finite k)
  have coef : Fintype.card J=L := Fintype.card_zpowers
  have sums (j : ℕ) : ((crossings r (g^a*k^j)).card : ℚ)=∑ x, obs x j := by
    simp only [crossings,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_not,obs,permPow]
  have all : (∑ h : J, ((crossings r (g^a*J.subtype h)).card : ℚ))=
      (L:ℚ)*meanCrossings r g a b := by
    rw [←Equiv.sum_comp e]
    change (∑ j : Fin L, ((crossings r (g^a*k^j.val)).card : ℚ))=_
    simp only [sums]
    rw [sum_comm]
    unfold meanCrossings
    change (∑ x, ∑ j : Fin L, obs x j.val)= (L:ℚ)*∑ x, mean (minimalPeriod (g : X → X) x) (obs x)
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [←localAvg,mean,Fin.sum_univ_eq_sum_range]
    field_simp
  rw [all,coef] at floor
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast big : (0:ℚ)<L)).mp
  linarith only [floor]

/-- Two equally large classes attain the factor two for the progression
`1+3j`, although its exponent four preserves both classes exactly. -/
theorem sharp_flip (I : Type*) [Fintype I] :
    ∃ (g : Perm (Bool × I)) (r : Bool × I → ℕ),
      (crossings r g).card=2*Fintype.card I ∧ meanCrossings r g 1 3=Fintype.card I ∧
      (crossings r (g^4)).card=0 := by
  classical
  let g : Perm (Bool × I) :=
    ⟨fun x => (!x.1,x.2),fun x => (!x.1,x.2),by rintro ⟨b,i⟩; cases b <;> rfl,
      by rintro ⟨b,i⟩; cases b <;> rfl⟩
  let r (x : Bool × I) : ℕ := if x.1 then 1 else 0
  have diff (x : Bool × I) : r (g x)≠r x := by rcases x with ⟨b,i⟩; cases b <;> simp [r,g]
  have sq : g^2=1 := by ext1 ⟨b,i⟩; cases b <;> rfl
  have four : g^4=1 := by rw [show 4=2*2 by decide,pow_mul,sq,one_pow]
  have per (x : Bool × I) : minimalPeriod (g : Bool × I → Bool × I) x=2 := by
    have dvd : minimalPeriod (g : Bool × I → Bool × I) x ∣ 2 := by
      apply isPeriodicPt_iff_minimalPeriod_dvd.mp
      change (g : Bool × I → Bool × I)^[2] x=x; rw [←Perm.coe_pow,sq]; rfl
    rcases (Nat.dvd_prime Nat.prime_two).mp dvd with bad|right
    · have fixed : IsPeriodicPt (g : Bool × I → Bool × I) 1 x :=
        isPeriodicPt_iff_minimalPeriod_dvd.mpr (by rw [bad])
      exact (diff x (congrArg r (show g x=x from fixed))).elim
    · exact right
  have single (x : Bool × I) : mean 2 (fun t : ℕ => if r ((g^(1+3*t)) x)=r x then 0 else 1)=1/2 := by
    norm_num [mean,sum_range_succ,four,diff]
  refine ⟨g,r,?_,?_,?_⟩
  · simp [crossings,diff]
  · simp [meanCrossings,per,single]; ring
  · simp [crossings,four]

end BabaiSeressCrossingFloor

#print axioms BabaiSeressCrossingFloor.coset_floor
#print axioms BabaiSeressCrossingFloor.mean_crossing_floor
#print axioms BabaiSeressCrossingFloor.sharp_flip
