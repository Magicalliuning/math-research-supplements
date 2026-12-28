import BabaiSeressSeventeen

/-! # Gluing involutions across cycles of length seventeen -/

namespace BabaiSeressSeventeen

open Equiv Equiv.Perm Function Finset BabaiSeressBrokenEdges BabaiSeressIsolatedCycles
  BabaiSeressExactMarker
open scoped Classical

universe u v
variable {X : Type u} {P : Type v} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]

private abbrev errors (g h : Perm X) := breaks (g^4) (h*g*h⁻¹)

def outside (g : Perm X) := (g^15).support ∩ (g^17).support

omit [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P] in
private theorem pow_pin (v : P ↪ X) {a : Perm P} {g : Perm X}
    (step : ∀ i, g (v i)=v (a i)) (k : ℕ) (i : P) : (g^k) (v i)=v ((a^k) i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [pow_succ,mul_apply,step,ih]

omit [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P] in
private theorem inv_pin (v : P ↪ X) {a : Perm P} {g : Perm X}
    (step : ∀ i, g (v i)=v (a i)) (i : P) : g.symm (v i)=v (a.symm i) := by
  apply g.injective
  simp only [apply_symm_apply, step]

private theorem error_pin (v : P ↪ X) {a b : Perm P} {g h : Perm X}
    (gs : ∀ i, g (v i)=v (a i)) (hs : ∀ i, h (v i)=v (b i)) (i : P) :
    v i ∈ errors g h ↔ i ∈ errors a b := by
  simp only [errors, breaks, mem_filter, mem_univ,true_and,mul_apply]
  change (h (g (h.symm (v i))) ≠ (g^4) (v i) ∧ h (g (h.symm (v i))) ≠ (g^4).symm (v i)) ↔ _
  rw [inv_pin v hs,gs,hs,pow_pin v gs,inv_pin v (pow_pin v gs 4)]
  have eqv (i j : P) : v i=v j ↔ i=j := v.injective.eq_iff
  simp only [ne_eq,eqv]; rfl

omit [DecidableEq P] in
private def restPerm (v : P ↪ X) (g : Perm X) (a : Perm P) (step : ∀ i, g (v i)=v (a i)) :
    Perm (Rest v) := g.subtypePermOfFintype (by
  intro x out inside
  obtain ⟨i,_,e⟩ := mem_map.mp inside
  exact out (mem_map.mpr ⟨a.symm i,mem_univ _,g.injective (by simpa only [step,apply_symm_apply] using e)⟩))

private theorem outside_le (v : P ↪ X) {g : Perm X} {a : Perm P}
    (gs : ∀ i, g (v i)=v (a i)) : (outside a).card≤(outside g).card := by
  have inc : (outside a).map v ⊆ outside g := by
    rintro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    have eqv (i j : P) : v i=v j ↔ i=j := v.injective.eq_iff
    simpa only [outside,mem_inter,Perm.mem_support,pow_pin v gs,ne_eq,eqv] using hi
  simpa only [card_map] using card_le_card inc

private theorem glue (v : P ↪ X) (g : Perm X) (a : Perm P) (gs : ∀ i, g (v i)=v (a i))
    (b : Perm P) (d : Perm (Rest v)) (bs : b^2=1) (ds : d^2=1) :
    ∃ h : Perm X, h^2=1 ∧ (errors g h).card≤(errors a b).card+(errors (restPerm v g a gs) d).card := by
  let h := blocks v (b,d)
  let w : Rest v ↪ X := Embedding.subtype _
  have hs (z : P ⊕ Rest v) : h (splitPins v z)=splitPins v ((b.sumCongr d) z) := by
    change (splitPins v).permCongr (b.sumCongr d) (splitPins v z)=_
    simp
  have pin (i : P) : h (v i)=v (b i) := hs (.inl i)
  have tail (x : Rest v) : h (w x)=w (d x) := hs (.inr x)
  have acts (x : Rest v) : g (w x)=w (restPerm v g a gs x) := rfl
  have square : h^2=1 := by
    change (blocks v (b,d))^2=1
    rw [← map_pow,show (b,d)^2=(1:Perm P × Perm (Rest v)) from Prod.ext bs ds,map_one]
  let left := (errors a b).map v
  let right := (errors (restPerm v g a gs) d).map w
  have inc : errors g h ⊆ left ∪ right := by
    intro x hx
    obtain ⟨z,rfl⟩ := (splitPins v).surjective x
    cases z with
    | inl i => exact mem_union_left _ (mem_map.mpr ⟨i,(error_pin v gs pin i).mp hx,rfl⟩)
    | inr i => exact mem_union_right _ (mem_map.mpr ⟨i,(error_pin w acts tail i).mp hx,rfl⟩)
  exact ⟨h,square,by simpa only [left,right,card_map] using (card_le_card inc).trans (card_union_le left right)⟩

private def HasCycle (g : Perm X) := ∃ x, (g^17) x=x ∧ g x≠x

omit [Fintype X] [DecidableEq X] in
private theorem find_cycle (g : Perm X) (found : HasCycle g) :
    ∃ v : Fin 17 ↪ X, ∀ i, g (v i)=v (rotation i) := by
  obtain ⟨x,yes,no⟩ := found
  have per : minimalPeriod g x=17 := by
    have dvd := isPeriodicPt_iff_minimalPeriod_dvd.mp (show IsPeriodicPt g 17 x by change g^[17] x=x; simpa only [Perm.coe_pow] using yes)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp dvd with h|h
    · exact (no (show IsFixedPt g x from (isPeriodicPt_iff_minimalPeriod_dvd.mpr (show minimalPeriod g x∣1 by rw [h])))).elim
    · exact h
  let v : Fin 17 ↪ X := ⟨fun i => g^[i.val] x, fun i j eq => Fin.ext <|
    (iterate_eq_iterate_iff_of_lt_minimalPeriod (per.symm ▸ i.isLt) (per.symm ▸ j.isLt)).mp eq⟩
  refine ⟨v,fun i => ?_⟩
  change g (g^[i.val] x)=g^[(rotation i).val] x
  rw [← Function.iterate_succ_apply' (⇑g) i.val x, finRotate_apply,Fin.val_add]
  change g^[i.val+1] x=g^[(i.val+1)%17] x
  simpa only [per] using (iterate_mod_minimalPeriod_eq (f := (⇑g)) (x := x) (n := i.val+1)).symm

private theorem no_cycle (g : Perm X) (none : ¬HasCycle g) :
    ∃ h : Perm X, h^2=1 ∧ (errors g h).card≤(outside g).card := by
  obtain ⟨h,sq,eq⟩ := BabaiSeressOrbitMultiplier.period_involution g
  refine ⟨h,sq,?_⟩
  change (breaks (g^4) (h*g*h⁻¹)).card≤_
  rw [eq]; apply card_le_card
  intro x hx
  refine mem_inter.mpr ⟨hx,mem_support.mpr (fun fixed => none ⟨x,fixed,fun one => ?_⟩)⟩
  exact (mem_support.mp hx) (IsFixedPt.perm_pow (show IsFixedPt g x from one) _)

private theorem organize (n : ℕ) : ∀ (Y : Type u) [Fintype Y] [DecidableEq Y],
    Fintype.card Y=n → ∀ g : Perm Y, ∃ h : Perm Y, h^2=1 ∧
      (errors g h).card≤(outside g).card+5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y _ _ size g
    by_cases first : HasCycle g
    · obtain ⟨v,vs⟩ := find_cycle g first
      let p := restPerm v g rotation vs
      let w : Rest v ↪ Y := Embedding.subtype _
      have ps (x : Rest v) : g (w x)=w (p x) := rfl
      by_cases second : HasCycle p
      · obtain ⟨j,js⟩ := find_cycle p second
        let u : Bool × Fin 17 ↪ Y := {
          toFun := fun (b,i) => if b then w (j i) else v i
          inj' := by
            rintro ⟨b,i⟩ ⟨c,k⟩ eq
            cases b <;> cases c <;> simp only [Bool.false_eq_true,if_false,if_true] at eq
            · exact congrArg (Prod.mk false) (v.injective eq)
            · exact ((j k).2 (mem_map.mpr ⟨i,mem_univ _,eq⟩)).elim
            · exact ((j i).2 (mem_map.mpr ⟨k,mem_univ _,eq.symm⟩)).elim
            · exact congrArg (Prod.mk true) (j.injective (w.injective eq)) }
        have us (z) : g (u z)=u (twinRotation z) := by
          obtain ⟨b,i⟩ := z; cases b
          · exact vs i
          · exact (ps (j i)).trans (congrArg w (js i))
        let q := restPerm u g twinRotation us
        let t : Rest u ↪ Y := Embedding.subtype _
        have qs (x : Rest u) : g (t x)=t (q x) := rfl
        have lt : Fintype.card (Rest u)<n := by
          rw [Fintype.card_subtype_compl (fun x => x ∈ univ.map u), Fintype.card_coe,card_map,card_univ,size]
          have cap := Fintype.card_le_of_embedding u
          simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,size] at cap ⊢
          omega
        obtain ⟨d,ds,dt⟩ := ih _ lt (Rest u) rfl q
        obtain ⟨b,bs,bt⟩ := paired
        obtain ⟨h,hs,hc⟩ := glue u g twinRotation us b d bs ds
        have lower := outside_le t qs
        change (errors twinRotation b).card=0 at bt
        change (errors g h).card≤(errors twinRotation b).card+(errors q d).card at hc
        exact ⟨h,hs,by omega⟩
      · obtain ⟨d,ds,dt⟩ := no_cycle p second
        obtain ⟨b,bs,bt⟩ := single
        obtain ⟨h,hs,hc⟩ := glue v g rotation vs b d bs ds
        have lower := outside_le w ps
        change (errors rotation b).card=5 at bt
        change (errors g h).card≤(errors rotation b).card+(errors p d).card at hc
        exact ⟨h,hs,by omega⟩
    · obtain ⟨h,hs,hc⟩ := no_cycle g first
      exact ⟨h,hs,by omega⟩

/-- The additive cost is incurred at most once, even for arbitrarily many cycles. -/
theorem involution_with_five_extra (g : Perm X) :
    ∃ h : Perm X, h^2=1 ∧ (breaks (g^4) (h*g*h⁻¹)).card ≤
      ((g^15).support ∩ (g^17).support).card+5 :=
  organize (Fintype.card X) X rfl g

end BabaiSeressSeventeen

#print axioms BabaiSeressSeventeen.involution_with_five_extra
