import BabaiSeressLetterPeriods
import BabaiSeressFixedLetter
import Mathlib.GroupTheory.Perm.Fin

/-! # 长循环在对合下的五分之一界可以取到 -/

namespace BabaiSeressFifthBarrier

open Equiv Equiv.Perm Finset BabaiSeressBrokenEdges BabaiSeressLetterPeriods
open scoped Classical

private def digit {q : ℕ} (m : ℕ) (x : Fin (15*q)) : Fin (15*q) :=
  ⟨15*(x.val/15)+(m*(x.val%15))%15,by have := x.isLt; omega⟩

private theorem compose_digit {q : ℕ} (a b c : ℕ)
    (rule : ∀ z : Fin 15, (a*((b*z.val)%15))%15=(c*z.val)%15) (x : Fin (15*q)) :
    digit a (digit b x)=digit c x := by
  apply Fin.ext
  let t := (b*(x.val%15))%15
  have small : t<15 := Nat.mod_lt _ (by decide)
  change 15*((15*(x.val/15)+t)/15)+(a*((15*(x.val/15)+t)%15))%15=_
  rw [show (15*(x.val/15)+t)/15=x.val/15 by omega,
    show (15*(x.val/15)+t)%15=t by omega,rule ⟨x.val%15,Nat.mod_lt _ (by decide)⟩]
  rfl

private theorem digit_one {q : ℕ} (x : Fin (15*q)) : digit 1 x=x := by
  apply Fin.ext; change 15*(x.val/15)+(1*(x.val%15))%15=x.val
  omega

private def root (q : ℕ) : Perm (Fin (15*q)) where
  toFun := digit 2
  invFun := digit 8
  left_inv x := (compose_digit 8 2 1 (by decide) x).trans (digit_one x)
  right_inv x := (compose_digit 2 8 1 (by decide) x).trans (digit_one x)

private def flip (q : ℕ) : alternatingGroup (Fin (15*q)) :=
  ⟨root q*root q,mem_alternatingGroup.mpr (by rw [map_mul,Int.units_mul_self])⟩

private theorem flip_apply {q : ℕ} (x : Fin (15*q)) : (flip q).val x=digit 4 x :=
  compose_digit 2 2 4 (by decide) x

private theorem flip_square (q : ℕ) : flip q ^ 2=1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change (flip q).val ((flip q).val x)=x
  rw [flip_apply,flip_apply,compose_digit 4 4 1 (by decide),digit_one]

private theorem rotate_val {n : ℕ} (x : Fin n) (k : ℕ) :
    ((finRotate n ^ k) x).val=(x.val+k)%n := by
  have := x.neZero
  induction k with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    rw [pow_succ',mul_apply,finRotate_apply,Fin.val_add,ih]
    change ((x.val+k)%n+1%n)%n=(x.val+(k+1))%n
    rw [← Nat.add_mod,Nat.add_assoc]

private theorem rotate_small {n : ℕ} (x : Fin n) {k : ℕ} (small : k≤n) :
    ((finRotate n ^ k) x).val=if x.val+k<n then x.val+k else x.val+k-n := by
  rw [rotate_val]
  split_ifs with inside
  · exact Nat.mod_eq_of_lt inside
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by have := x.isLt; omega)]

private def exceptional {q : ℕ} (z : Fin q × Fin 3) : Fin (15*q) :=
  ⟨15*z.1.val+4*z.2.val+3,by have := z.1.isLt; have := z.2.isLt; omega⟩

private def indexFour (x : ℕ) := 15*(x/15)+(4*(x%15))%15

private theorem regular_index {q x : ℕ} (hx : x<15*q)
    (res : x%15≠3 ∧ x%15≠7 ∧ x%15≠11) :
    indexFour (if x+1<15*q then x+1 else x+1-15*q)=
      (if indexFour x+4<15*q then indexFour x+4 else indexFour x+4-15*q) := by
  unfold indexFour
  let b := x/15
  let z : Fin 15 := ⟨x%15,Nat.mod_lt _ (by decide)⟩
  have repr : x=15*b+z.val := by dsimp [b,z]; omega
  have rem : x%15=z.val := rfl
  change z.val≠3 ∧ z.val≠7 ∧ z.val≠11 at res
  have block : b<q := by omega
  by_cases endBlock : z.val=14
  · rw [rem,endBlock]
    rw [show (4*14)%15=11 by decide]
    by_cases endAll : b+1=q
    · have ex : x+1=15*q := by omega
      rw [ex,if_neg (by omega),Nat.sub_self]
      change 0=(if 15*b+11+4<15*q then _ else _)
      rw [if_neg (by omega)]; omega
    · have div : (x+1)/15=b+1 := by omega
      have mod : (x+1)%15=0 := by omega
      rw [if_pos (by omega : x+1<15*q),div,mod]
      simp only [Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
      rw [if_pos (by omega : 15*(x/15)+11+4<15*q)]
      omega
  · have hz := z.isLt
    have div : (x+1)/15=b := by omega
    have mod : (x+1)%15=z.val+1 := by omega
    have step : ∀ i : Fin 15, i.val≠3 → i.val≠7 → i.val≠11 → i.val≠14 →
        (4*(i.val+1))%15=(4*i.val)%15+4 := by decide
    have j := step z res.1 res.2.1 res.2.2 endBlock
    have lt : (4*z.val)%15+4<15 := j ▸ Nat.mod_lt _ (by decide)
    rw [if_pos (by omega : x+1<15*q),div,mod,rem,j]
    rw [if_pos (by change 15*b+((4*z.val)%15)+4<15*q; omega)]
    omega

private theorem flip_budget {q : ℕ} (pos : 2≤q) :
    (breaks (finRotate (15*q)^4) ((flip q).val*finRotate (15*q)*(flip q).val⁻¹)).card≤3*q := by
  let n := 15*q
  let a := finRotate n
  let s := (flip q).val
  let bad := univ.image (exceptional (q := q))
  have regular (x : Fin n) (away : x∉bad) : s (a x)=(a^4) (s x) := by
    have res : x.val%15≠3 ∧ x.val%15≠7 ∧ x.val%15≠11 := by
      have out (j : Fin 3) : x.val%15≠4*j.val+3 := by
        intro eq
        let b : Fin q := ⟨x.val/15,by have i : x.val<15*q := x.isLt; omega⟩
        apply away
        refine mem_image.mpr ⟨(b,j),mem_univ _,Fin.ext ?_⟩
        change 15*(x.val/15)+4*j.val+3=x.val
        omega
      exact ⟨out 0,out 1,out 2⟩
    have step : (a x).val=if x.val+1<n then x.val+1 else x.val+1-n := by
      simpa only [pow_one] using rotate_small x (k := 1) (by dsimp [n]; omega)
    apply Fin.ext
    rw [rotate_small (s x) (k := 4) (by omega)]
    have left := congrArg Fin.val (flip_apply (a x))
    have right := congrArg Fin.val (flip_apply x)
    change ((flip q).val (a x)).val=_
    rw [left,show (s x).val=(digit 4 x).val from right]
    change 15*((a x).val/15)+(4*((a x).val%15))%15=_
    simp only [digit,Fin.val_mk,step]
    exact regular_index x.isLt res
  have inc : breaks (a^4) (s*a*s⁻¹) ⊆ bad.map s.toEmbedding := by
    intro y hy
    obtain ⟨x,rfl⟩ := s.surjective y
    apply (mem_map' (f := s.toEmbedding)).mpr
    by_contra away
    have eq : (s*a*s⁻¹) (s x)=s (a x) := by simp [mul_apply]
    exact (mem_filter.mp hy).2.1 (eq.trans (regular x away))
  exact (card_le_card inc).trans (by rw [card_map]; exact card_image_le.trans (by simp [Nat.mul_comm]))

private theorem high_period {q : ℕ} (x : Fin (15*q)) {k : ℕ}
    (nz : 0<k) (small : k<15*q) : ((finRotate (15*q))^k) x≠x := by
  intro e
  have h := congrArg Fin.val e
  rw [rotate_small x small.le] at h
  split_ifs at h <;> omega

/-- For each odd `q ≥ 3`, the long cycle and the optimizing involution are
both even. The lower bound also holds against all odd involutions in `Sym`. -/
theorem sharp_fifth_for_long_cycle {q : ℕ} (odd : Odd q) (size : 2≤q) :
    ∃ g s : alternatingGroup (Fin (15*q)), g.val=finRotate (15*q) ∧
      orderOf s=2 ∧ (breaks (g.val^4) (s.val*g.val*s.val⁻¹)).card=3*q ∧
      ∀ h : Perm (Fin (15*q)), h^2=1 →
        3*q≤(breaks (g.val^4) (h*g.val*h⁻¹)).card := by
  let n := 15*q
  have even : Even (n-1) := by
    obtain ⟨k,hk⟩ := odd
    exact ⟨15*k+7,by dsimp [n]; omega⟩
  let g : alternatingGroup (Fin n) := ⟨finRotate n,mem_alternatingGroup.mpr (by rw [sign_finRotate,even.neg_one_pow])⟩
  have nt : NoTwo g.val := by
    intro x e
    exact (high_period x (k := 2) (by decide) (by omega) e).elim
  have full : (univ.filter fun x : Fin n => (g.val^15) x≠x ∧ (g.val^17) x≠x)=univ := by
    apply filter_true_of_mem
    intro x _
    exact ⟨high_period x (by decide) (by omega),high_period x (by decide) (by omega)⟩
  have lower (h : Perm (Fin n)) (hh : h^2=1) : 3*q≤(breaks (g.val^4) (h*g.val*h⁻¹)).card := by
    have b := square_letter_periods h g.val nt
    rw [full,card_univ,Fintype.card_fin,hh] at b
    simp only [Perm.support_one,card_empty,Nat.mul_zero,Nat.add_zero] at b
    dsimp only [n] at b
    omega
  have ns : flip q≠1 := by
    intro trivial
    let x : Fin n := ⟨1,by dsimp [n]; omega⟩
    have h := flip_apply x
    rw [trivial] at h
    have eq := congrArg Fin.val h
    have one : (digit 4 x).val=4 := by change 15*(1/15)+(4*(1%15))%15=4; decide
    rw [one] at eq
    exact (by decide : (1:ℕ)≠4) (show x.val=4 from eq)
  exact ⟨g,flip q,rfl,orderOf_eq_prime (flip_square q) ns,Nat.le_antisymm (flip_budget size)
    (lower _ (congrArg Subtype.val (flip_square q))),lower⟩

/-- The four marked points enforce a genuine crossing even while the
remaining long orbit forces the previous obstruction. -/
theorem marked_obstruction {q : ℕ} (odd : Odd q) (size : 2≤q) :
    let X := Fin 4 ⊕ Fin (15*q)
    ∃ g s : alternatingGroup X, Odd (orderOf g) ∧ orderOf s=2 ∧
      BabaiSeressUnorientedPower.Crossing (g^4).val (s*g*s⁻¹).val ∧
      ∀ h : Perm X, h^2=1 →
        Fintype.card X < 8*(breaks (g.val^4) (h*g.val*h⁻¹)).card := by
  obtain ⟨r,_,rotation,_,_,_⟩ := sharp_fifth_for_long_cycle odd size
  let X := Fin 4 ⊕ Fin (15*q)
  let m := BabaiSeressUnorientedPower.rotation
  let t := swap (0 : Fin 4) 2 * swap 1 3
  have me : sign m=1 := by decide
  have te : sign t=1 := by decide
  let g : alternatingGroup X := ⟨m.sumCongr r.val,mem_alternatingGroup.mpr (by
    rw [sign_sumCongr,me,mem_alternatingGroup.mp r.2,one_mul])⟩
  let s : alternatingGroup X := ⟨t.sumCongr (1 : Perm (Fin (15*q))),mem_alternatingGroup.mpr (by
    rw [sign_sumCongr,te,map_one,one_mul])⟩
  let v : Fin 4 ↪ X := ⟨Sum.inl,Sum.inl_injective⟩
  have powers (k : ℕ) (z : Fin (15*q)) : (g.val^k) (.inr z)=.inr ((finRotate (15*q)^k) z) := by
    induction k generalizing z with
    | zero => rfl
    | succ k ih =>
      have step : g.val (.inr z)=.inr (finRotate (15*q) z) := congrArg Sum.inr (DFunLike.congr_fun rotation z)
      simpa only [pow_succ,mul_apply,step] using ih (finRotate (15*q) z)
  have nt : NoTwo g.val := by
    rintro (z|z) eq
    · exact congrArg Sum.inl ((by decide : ∀ i, m (m i)=i → m i=i) z (Sum.inl.inj eq))
    · have h := powers 2 z
      have ret : (finRotate (15*q)^2) z=z := Sum.inr.inj (h.symm.trans eq)
      exact (high_period z (by decide : 0<2) (by omega) ret).elim
  have cycleOrder : orderOf r.val=15*q := by
    rw [rotation,(isCycle_finRotate_of_le (by omega : 2≤15*q)).orderOf,
      support_finRotate_of_le (by omega),card_univ,Fintype.card_fin]
  have annihilate : g^(3*(15*q))=1 := by
    apply Subtype.ext
    change (sumCongrHom (Fin 4) (Fin (15*q)) (m,r.val))^_=1
    rw [← map_pow]
    have mp : m^(3*(15*q))=1 := by rw [pow_mul,show m^3=1 by decide,one_pow]
    have annihilator := pow_orderOf_eq_one r.val
    rw [cycleOrder] at annihilator
    have rp : r.val^(3*(15*q))=1 := by
      rw [show 3*(15*q)=(15*q)*3 by ring,pow_mul,annihilator,one_pow]
    have both : (m,r.val)^(3*(15*q))=1 := Prod.ext mp rp
    rw [both,map_one]
  have go : Odd (orderOf g) := ((by decide : Odd 3).mul ((by decide : Odd 15).mul odd)).of_dvd_nat
    (orderOf_dvd_of_pow_eq_one annihilate)
  have st : s^2=1 := by
    apply Subtype.ext
    change (sumCongrHom (Fin 4) (Fin (15*q)) (t,1))^2=1
    rw [← map_pow,show (t,(1:Perm (Fin (15*q))))^2=1 from Prod.ext (by decide : t^2=1) (one_pow _),map_one]
  have nontrivial : s≠1 := fun e => (by decide : (2:Fin 4)≠0) (Sum.inl.inj
    (congrArg (fun u : alternatingGroup X => u.val (v 0)) e))
  refine ⟨g,s,go,orderOf_eq_prime st nontrivial,
    BabaiSeressFixedLetter.marked_cross v (Or.inr rfl) rfl (fun _ => rfl),fun h sq => ?_⟩
  let F := univ.filter fun x : X => (g.val^15) x≠x ∧ (g.val^17) x≠x
  let f (z : Fin (15*q)) : F := ⟨.inr z,mem_filter.mpr ⟨mem_univ _,by
    constructor
    · rw [powers]; exact fun eq => high_period z (by decide) (by omega) (Sum.inr.inj eq)
    · rw [powers]; exact fun eq => high_period z (by decide) (by omega) (Sum.inr.inj eq)⟩⟩
  have lower : 15*q≤F.card := by
    simpa using Fintype.card_le_of_injective f (fun _ _ eq => Sum.inr.inj (congrArg Subtype.val eq))
  have b := square_letter_periods h g.val nt
  change F.card≤_ at b
  rw [sq] at b
  simp only [Perm.support_one,card_empty,Nat.mul_zero,Nat.add_zero] at b
  simp only [Fintype.card_sum,Fintype.card_fin]
  omega

end BabaiSeressFifthBarrier

#print axioms BabaiSeressFifthBarrier.sharp_fifth_for_long_cycle
#print axioms BabaiSeressFifthBarrier.marked_obstruction
