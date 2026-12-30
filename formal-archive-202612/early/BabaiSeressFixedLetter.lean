import BabaiSeressUnorientedPower

/-! # 预先指定原生成集中的共轭字母 -/

namespace BabaiSeressFixedLetter

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressUnorientedPower
  BabaiSeressBrokenEdges
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem fresh (a b c : X) (room : 4≤Fintype.card X) :
    ∃ x : X, x≠a ∧ x≠b ∧ x≠c := by
  have cap : ({a,b,c} : Finset X).card≤3 := by grw [card_insert_le,card_insert_le,card_singleton]
  obtain ⟨x,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b,c} : Finset X).card < (univ : Finset X).card by rw [card_univ]; omega)
  exact ⟨x,by simpa using out⟩

/-- The image of the first point stays in the marked triangle while that
of the second leaves the triangle. Only four prescribed points are used. -/
theorem choose_pins (s : Perm X) (ne : s≠1) (room : 4≤Fintype.card X) :
    ∃ v : Fin 4 ↪ X, (s (v 0)=v 0 ∨ s (v 0)=v 2) ∧ s (v 1)=v 3 := by
  obtain ⟨b,hb⟩ : ∃ b, s b≠b := by
    by_contra! fixed
    exact ne (Equiv.ext fixed)
  obtain ⟨u,ub,ud,ui⟩ := fresh b (s b) (s.symm b) room
  have suB : s u≠b := fun e => ui (s.injective (e.trans (s.apply_symm_apply b).symm))
  have wChoice : ∃ w : X, w≠u ∧ w≠b ∧ w≠s b ∧ (s u=u ∨ s u=w) := by
    by_cases h : s u=u
    · obtain ⟨w,wu,wb,wd⟩ := fresh u b (s b) room
      exact ⟨w,wu,wb,wd,Or.inl h⟩
    · exact ⟨s u,h,suB,fun e => ub (s.injective e),Or.inr rfl⟩
  obtain ⟨w,wu,wb,wd,move⟩ := wChoice
  let v : Fin 4 → X := ![u,b,w,s b]
  have inj : Function.Injective v := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [v,Ne.symm ub,Ne.symm ud,Ne.symm wu,
      Ne.symm wb,Ne.symm wd,Ne.symm hb]
  exact ⟨⟨v,inj⟩,move,rfl⟩

theorem marked_cross {s g : alternatingGroup X} (v : Fin 4 ↪ X)
    (inTri : s.val (v 0)=v 0 ∨ s.val (v 0)=v 2) (out : s.val (v 1)=v 3)
    (pin : ∀ i, g.val (v i)=v (BabaiSeressUnorientedPower.rotation i)) :
    Crossing (g^4).val (s*g*s⁻¹).val := by
  have powers (j : ℕ) (i : Fin 4) : (g^j).val (v i)=v ((BabaiSeressUnorientedPower.rotation^j) i) := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih => simpa only [pow_succ,Subgroup.coe_mul,mul_apply,pin] using ih (BabaiSeressUnorientedPower.rotation i)
  have hit : (s*g*s⁻¹).val (s.val (v 0))=v 3 := by
    change s.val (g.val (s.val.symm (s.val (v 0))))=v 3
    rw [symm_apply_apply,pin]; exact out
  refine ⟨s.val (v 0),?_,by rw [hit]; exact powers 4 3⟩
  rcases inTri with r|r
  · rw [r,powers]; exact fun e => (by decide : (1 : Fin 4)≠0) (v.injective e)
  · rw [r,powers]; exact fun e => (by decide : (0 : Fin 4)≠2) (v.injective e)

/-- After fixing any nonidentity permutation in the alternating group, every
generating set supplies a short odd word forcing a crossing for that letter. -/
theorem short_crossing_for_fixed_letter {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (s : alternatingGroup X) (nonid : s≠1) (room : 6≤Fintype.card X) :
    ∃ g : alternatingGroup X, Short S (Fintype.card X^5) g ∧ Odd (orderOf g) ∧
      Crossing (g^4).val (s*g*s⁻¹).val := by
  obtain ⟨v,inside,outside⟩ := choose_pins s.val (fun e => nonid (Subtype.ext e)) (by omega)
  obtain ⟨g,cost,odd,pin⟩ := marked_odd gen v room
  exact ⟨g,cost,odd,marked_cross v inside outside pin⟩

/-- A three-cycle realizes the crossing with at most five exceptions. -/
theorem ambient_for_fixed_letter (s : alternatingGroup X) (nonid : s≠1)
    (room : 6≤Fintype.card X) :
    ∃ g : alternatingGroup X, g.val.IsThreeCycle ∧ Odd (orderOf g) ∧ Crossing (g^4).val (s*g*s⁻¹).val ∧
      (breaks (g^4).val (s*g*s⁻¹).val).card≤5 := by
  obtain ⟨v,inside,outside⟩ := choose_pins s.val (fun e => nonid (Subtype.ext e)) (by omega)
  let g₀ := swap (v 0) (v 1) * swap (v 1) (v 2)
  have ne (i j : Fin 4) (h : i≠j) : v i≠v j := fun e => h (v.injective e)
  have cyc : g₀.IsThreeCycle := by
    dsimp only [g₀]; rw [swap_comm (v 0) (v 1)]
    exact isThreeCycle_swap_mul_swap_same (ne 1 0 (by decide)) (ne 1 2 (by decide)) (ne 0 2 (by decide))
  let g : alternatingGroup X := ⟨g₀,cyc.mem_alternatingGroup⟩
  have pin (i : Fin 4) : g.val (v i)=v (BabaiSeressUnorientedPower.rotation i) := by
    fin_cases i <;> simp [g,g₀,BabaiSeressUnorientedPower.rotation,mul_apply,swap_apply_def,v.injective.eq_iff]
  have ord : orderOf g=3 := by rw [← Subgroup.orderOf_coe g]; exact cyc.orderOf
  have four : g^4=g := by
    have cube : g^3=1 := ord ▸ pow_orderOf_eq_one g
    rw [show 4=3+1 by decide,pow_succ,cube,one_mul]
  have cross := marked_cross v inside outside pin
  refine ⟨g,cyc,by rw [ord]; decide,cross,?_⟩
  rw [four] at cross ⊢
  let q := (s*g*s⁻¹).val
  have sub : breaks g.val q ⊆ g.val.support ∪ q.support := by
    intro x hx
    by_contra outsideBoth
    have h := not_or.mp (fun h => outsideBoth (mem_union.mpr h))
    exact (mem_filter.mp hx).2.1 ((notMem_support.mp h.2).trans (notMem_support.mp h.1).symm)
  have cq : q.support.card=3 := (card_support_conj (σ := s.val) (τ := g.val)).trans cyc.card_support
  obtain ⟨x,moved,fix⟩ := cross
  have hit : x∈g.val.support ∩ q.support := mem_inter.mpr ⟨mem_support.mpr moved,mem_support.mpr
    (fun e => moved (by change g.val (q x)=q x at fix; simpa only [e] using fix))⟩
  have pos := card_pos.mpr ⟨x,hit⟩
  have both := card_union_add_card_inter g.val.support q.support
  change _+_=g₀.support.card+q.support.card at both
  rw [cyc.card_support,cq] at both
  exact (card_le_card sub).trans (by omega)

/-- The conjugator can be universally quantified over the original
nonidentity letters. Only the odd word has to be found after that choice. -/
theorem conjecture_iff_fixed_letter :
    (type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating) ↔
    ∃ D : ℕ, ∀ n : ℕ, 400≤n → ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S=⊤ →
      ∀ s ∈ S, s≠1 → ∃ g : alternatingGroup (Fin n), Short S (n^D) g ∧ Odd (orderOf g) ∧
        Crossing (g^4).val (s*g*s⁻¹).val ∧ 8*(breaks (g^4).val (s*g*s⁻¹).val).card≤n := by
  constructor
  · rintro ⟨D,diam⟩
    refine ⟨D,fun n hn S gen s _ nonid => ?_⟩
    obtain ⟨g,_,odd,cross,small⟩ := ambient_for_fixed_letter s nonid (by simp; omega)
    exact ⟨g,BabaiSeressOrderWindow.short_of_global_diameter gen (by exact_mod_cast diam n) g,
      odd,cross,by omega⟩
  · rintro ⟨D,get⟩
    apply BabaiSeressQuarterSupport.conjecture_iff_quarter_support.mpr
    refine ⟨D+1,fun n hn S gen => ?_⟩
    have : Nontrivial (alternatingGroup (Fin n)) :=
      alternatingGroup.nontrivial_of_three_le_card (by simp; omega)
    obtain ⟨s,sm,sn⟩ : ∃ s∈S, s≠1 := by
      by_contra! trivial
      have le : Subgroup.closure S≤⊥ := (Subgroup.closure_le _).mpr (fun s hs => trivial s hs)
      exact top_ne_bot (le_antisymm (gen ▸ le) le_top)
    obtain ⟨g,gc,odd,cross,cap⟩ := get n hn S gen s sm sn
    obtain ⟨w,nonid,cost,sparse⟩ := seed_of_crossing gc (short_generator sm) odd cross
    refine ⟨w,nonid,short_mono ?_ cost,by omega⟩
    rw [pow_succ']
    have pos : 1≤n^D := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
    nlinarith only [Nat.mul_le_mul_right (n^D) (show 14≤n by omega),pos]

end BabaiSeressFixedLetter

#print axioms BabaiSeressFixedLetter.short_crossing_for_fixed_letter
#print axioms BabaiSeressFixedLetter.ambient_for_fixed_letter
#print axioms BabaiSeressFixedLetter.conjecture_iff_fixed_letter
