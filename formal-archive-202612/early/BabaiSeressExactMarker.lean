import BabaiSeressPrimeFreeGenerators
import BabaiSeressPowerConjugacy

/-! # 奇阶短词的四次幂共轭仅在标记的三个点上有误差 -/

namespace BabaiSeressExactMarker

open Equiv Equiv.Perm Function Finset BabaiSeressDiameterTransfer BabaiSeressIsolatedCycles
  BabaiSeressMarkedSquare BabaiSeressPrimeFreeGenerators BabaiSeressPowerConjugacy
open scoped Classical

variable {X P : Type*} [Fintype X] [DecidableEq X] [Fintype P]

noncomputable def splitPins (v : P ↪ X) : (P ⊕ Rest v) ≃ X :=
  Equiv.ofBijective (Sum.elim v Subtype.val) ⟨by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (v.injective h)
    · exact (j.2 (mem_map.mpr ⟨i,mem_univ _,h⟩)).elim
    · exact (i.2 (mem_map.mpr ⟨j,mem_univ _,h.symm⟩)).elim
    · exact congrArg Sum.inr (Subtype.ext h),by
    intro x
    by_cases hx : x ∈ univ.map v
    · obtain ⟨i,_,hi⟩ := mem_map.mp hx
      exact ⟨.inl i,hi⟩
    · exact ⟨.inr ⟨x,hx⟩,rfl⟩⟩

noncomputable def blocks (v : P ↪ X) : Perm P × Perm (Rest v) →* Perm X :=
  (splitPins v).permCongrHom.toMonoidHom.comp (sumCongrHom P (Rest v))

omit [Fintype X] in
private theorem acts (v : P ↪ X) (a : Perm P) (b : Perm (Rest v)) (z : P ⊕ Rest v) :
    blocks v (a,b) (splitPins v z)=splitPins v ((a.sumCongr b) z) := by
  change (splitPins v).permCongr (a.sumCongr b) (splitPins v z)=_
  simp

/-- For odd order, an even ambient conjugator realizes the fourth power exactly
on the complement. Its action on the pins can be any prescribed even permutation. -/
theorem error_on_pins_with_action [DecidableEq P] (v : P ↪ X) (g : alternatingGroup X)
    (a : Perm P) (pin : ∀ i, g.val (v i)=v (a i)) (odd : Odd (orderOf g)) (t : alternatingGroup P) :
    ∃ h : alternatingGroup X, (∀ i, h.val (v i)=v (t.val i)) ∧
      ((g^4)⁻¹*(h*g*h⁻¹)).val=blocks v ((a^4)⁻¹*(t.val*a*t.val⁻¹),1) := by
  classical
  have stays (x : X) (out : x ∉ univ.map v) : g.val x ∉ univ.map v := by
    rintro inside
    obtain ⟨i,_,hi⟩ := mem_map.mp inside
    apply out
    refine mem_map.mpr ⟨a.symm i,mem_univ _,g.val.injective ?_⟩
    simpa only [pin,Equiv.apply_symm_apply] using hi
  let p := g.val.subtypePermOfFintype stays
  have rest (x : Rest v) : g.val x=(p x).val := rfl
  have pd := order_dvd_of_pins (Embedding.subtype _) g p rest
  have po : Odd (orderOf p) := odd.of_dvd_nat pd
  let b : alternatingGroup (Rest v) := ⟨p,mem_alternatingGroup.mpr (by
    rcases Int.units_eq_one_or (sign p) with ok|neg
    · exact ok
    · have signPow := congrArg sign (pow_orderOf_eq_one p)
      simp only [map_pow,map_one,neg,po.neg_one_pow] at signPow
      exact (by decide : (-1 : ℤˣ)≠1) signPow |>.elim)⟩
  obtain ⟨j,jc⟩ := even_power_conjugator b 2 po.coprime_two_left
  have jr : j.val*p*j.val⁻¹=p^4 := congrArg Subtype.val jc
  let h : alternatingGroup X := ⟨blocks v (t.val,j.val),mem_alternatingGroup.mpr (by
    change sign ((splitPins v).permCongr (t.val.sumCongr j.val))=1
    rw [sign_permCongr,sign_sumCongr,mem_alternatingGroup.mp t.2,mem_alternatingGroup.mp j.2,one_mul])⟩
  have gb : g.val=blocks v (a,p) := by
    ext x
    obtain ⟨z,rfl⟩ := (splitPins v).surjective x
    rw [acts]
    cases z with
    | inl i => exact pin i
    | inr x => exact rest x
  refine ⟨h,fun i => acts v t.val j.val (.inl i),?_⟩
  change (g.val^4)⁻¹*(blocks v (t.val,j.val)*g.val*(blocks v (t.val,j.val))⁻¹)=_
  rw [gb,← map_pow,← map_inv,← map_mul,← map_inv,← map_mul,← map_mul]
  apply congrArg (blocks v)
  apply Prod.ext
  · rfl
  · change (p^4)⁻¹*(j.val*p*j.val⁻¹)=1
    rw [jr,inv_mul_cancel]

theorem error_on_pins [DecidableEq P] (v : P ↪ X) (g : alternatingGroup X)
    (a : Perm P) (pin : ∀ i, g.val (v i)=v (a i)) (odd : Odd (orderOf g)) (t : alternatingGroup P) :
    ∃ h : alternatingGroup X,
      ((g^4)⁻¹*(h*g*h⁻¹)).val=blocks v ((a^4)⁻¹*(t.val*a*t.val⁻¹),1) := by
  obtain ⟨h,_,eq⟩ := error_on_pins_with_action v g a pin odd t
  exact ⟨h,eq⟩

private theorem blocks_support (v : P ↪ X) [DecidableEq P] (a : Perm P) :
    (blocks v (a,1)).support=a.support.map v := by
  classical
  ext x
  obtain ⟨z,rfl⟩ := (splitPins v).surjective x
  rw [Perm.mem_support,acts]
  cases z with
  | inl i =>
    change v (a i)≠v i ↔ v i ∈ a.support.map v
    rw [Finset.mem_map',Perm.mem_support]; exact not_congr v.injective.eq_iff
  | inr x =>
    change x.val≠x.val ↔ x.val ∈ a.support.map v
    refine ⟨fun ne => (ne rfl).elim,fun hx => (x.2 ?_).elim⟩
    obtain ⟨i,_,hi⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨i,mem_univ _,hi⟩

/-- Given five pins, the discrepancy can be made a three-cycle on the first
three. Only the original odd-order word has a length bound here. -/
theorem exact_three_point_error {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (v : Fin 5 ↪ X) (room : 7≤Fintype.card X) :
    ∃ g h : alternatingGroup X, Short S (Fintype.card X^6) g ∧ Odd (orderOf g) ∧
      ((g^4)⁻¹*(h*g*h⁻¹)).val.support={v 0,v 1,v 2} := by
  let σ : Perm (Fin 5) := swap 0 1*swap 1 2
  let t : alternatingGroup (Fin 5) := ⟨swap 0 1*swap 3 4,by rw [mem_alternatingGroup,map_mul,sign_swap (by decide : (0 : Fin 5)≠1),sign_swap (by decide : (3 : Fin 5)≠4)]; decide⟩
  have so : orderOf σ=3 := orderOf_eq_prime (by decide : σ^3=1) (by decide : σ≠1)
  obtain ⟨g,cost,free,_,e,ep,pins⟩ := short_prime_free_pins gen 2 3 (by decide) (by decide) (by decide) v σ so room
  have odd : Odd (orderOf g) := Nat.not_even_iff_odd.mp (fun ev => free (even_iff_two_dvd.mp ev))
  obtain ⟨h,rel⟩ := error_on_pins v g (σ^e) pins odd t
  have period : σ^e=σ^(e%3) := by rw [← so,pow_mod_orderOf]
  have residue : e%3=1 ∨ e%3=2 := by omega
  have cube : σ^3=1 := by decide
  have inv2 : σ^2=σ⁻¹ := calc
    _ = σ^3*σ⁻¹ := by group
    _ = _ := by rw [cube,one_mul]
  have flip : t.val*σ*t.val⁻¹=σ⁻¹ := by ext i; fin_cases i <;> decide
  have powerFlip := map_pow (MulAut.conj t.val).toMonoidHom σ e
  change t.val*σ^e*t.val⁻¹=(t.val*σ*t.val⁻¹)^e at powerFlip
  rw [flip,inv_pow] at powerFlip
  have cubeE : (σ^e)^3=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,cube,one_pow]
  have fourE : (σ^e)^4=σ^e := by rw [show 4=3+1 by decide,pow_succ,cubeE,one_mul]
  have same : ((σ^e)^4)⁻¹*(t.val*σ^e*t.val⁻¹)=σ^e := calc
    _ = ((σ^e)^2)⁻¹ := by rw [fourE,powerFlip,sq,mul_inv_rev]
    _ = ((σ^e)^2)⁻¹*(σ^e)^3 := by rw [cubeE,mul_one]
    _ = _ := by group
  have supp : σ.support=({0,1,2} : Finset (Fin 5)) := by ext i; fin_cases i <;> decide
  have marked : (((σ^e)^4)⁻¹*(t.val*σ^e*t.val⁻¹)).support=({0,1,2} : Finset (Fin 5)) := by
    rw [same,period]
    rcases residue with eq|eq
    · simpa only [eq,pow_one] using supp
    · simpa only [eq,inv2,Perm.support_inv] using supp
  refine ⟨g,h,cost,odd,?_⟩
  rw [rel,blocks_support,marked]
  simp

/-- Requiring a polynomial bound on the conjugator in the three-point identity
is equivalent to the original diameter conjecture. -/
theorem conjecture_iff_exact_marked_conjugator :
    (type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating) ↔
    ∃ D : ℕ, ∀ n : ℕ, 7≤n → ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S=⊤ →
      ∀ v : Fin 5 ↪ Fin n, ∃ g h : alternatingGroup (Fin n), Short S (n^6) g ∧ Odd (orderOf g) ∧
        Short S (n^D) h ∧ ((g^4)⁻¹*(h*g*h⁻¹)).val.support={v 0,v 1,v 2} := by
  constructor
  · rintro ⟨D,all⟩
    refine ⟨D,fun n hn S gen v => ?_⟩
    obtain ⟨g,h,cost,odd,err⟩ := exact_three_point_error gen v (by simpa only [Fintype.card_fin] using hn)
    exact ⟨g,h,by simpa only [Fintype.card_fin] using cost,odd,
      BabaiSeressOrderWindow.short_of_global_diameter gen (by exact_mod_cast all n) h,err⟩
  · rintro ⟨D,pair⟩
    let E := max 6 D
    apply BabaiSeressQuarterSupport.conjecture_iff_quarter_support.mpr
    refine ⟨E+1,fun n hn S gen => ?_⟩
    obtain ⟨v⟩ := Embedding.nonempty_of_card_le (show Fintype.card (Fin 5)≤Fintype.card (Fin n) by simp; omega)
    obtain ⟨g,h,gc,_,hc,err⟩ := pair n (by omega) S gen v
    have gs := short_mono (Nat.pow_le_pow_right (by omega : 0<n) (le_max_left 6 D)) gc
    have hs := short_mono (Nat.pow_le_pow_right (by omega : 0<n) (le_max_right 6 D)) hc
    have square := short_mul gs gs
    have four := short_mono (show (n^E+n^E)+(n^E+n^E)≤4*n^E by omega) (short_mul square square)
    rw [← sq,← sq,← pow_mul] at four
    have wc := short_mul (short_inv four) (short_mul (short_mul hs gs) (short_inv hs))
    refine ⟨(g^4)⁻¹*(h*g*h⁻¹),?_,short_mono ?_ wc,?_⟩
    · intro trivial
      have hit : v 0 ∈ ((g^4)⁻¹*(h*g*h⁻¹)).val.support := by rw [err]; simp
      simp [trivial] at hit
    · rw [pow_succ']; change 4*n^E+(n^E+n^E+n^E)≤n*n^E
      exact (show 4*n^E+(n^E+n^E+n^E)=7*n^E by ring).le.trans (Nat.mul_le_mul_right _ (by omega))
    · rw [err]
      have cap : ({v 0,v 1,v 2} : Finset (Fin n)).card≤3 := by grw [card_insert_le,card_insert_le,card_singleton]
      omega

end BabaiSeressExactMarker


#print axioms BabaiSeressExactMarker.error_on_pins

#print axioms BabaiSeressExactMarker.exact_three_point_error

#print axioms BabaiSeressExactMarker.conjecture_iff_exact_marked_conjugator
