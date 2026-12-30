import BabaiSeressInvariantSets

/-! # 在保留标记二循环的同时提升补集上的共轭元 -/

namespace BabaiSeressMarkedSquare

open Equiv Equiv.Perm Finset Function BabaiSeressDiameterTransfer
  BabaiSeressIsolatedCycles BabaiSeressInvariantSets
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

private def OnRest (v : Fin 2 ↪ X) (g : Perm X) (p : Perm (Rest v)) :=
  ∀ z : Rest v, g z=(p z).val

omit [Fintype X] [DecidableEq X] in
private theorem rest_mul {v : Fin 2 ↪ X} {a b : Perm X} {p q : Perm (Rest v)}
    (ap : OnRest v a p) (bq : OnRest v b q) : OnRest v (a*b) (p*q) :=
  fun x => (congrArg a (bq x)).trans (ap (q x))

omit [Fintype X] [DecidableEq X] in
private theorem rest_inv {v : Fin 2 ↪ X} {a : Perm X} {p : Perm (Rest v)}
    (ap : OnRest v a p) : OnRest v a⁻¹ p⁻¹ := by
  intro x
  apply a.injective
  rw [ap (p⁻¹ x)]
  simp

private theorem extend_even (v : Fin 2 ↪ X) (j : Perm (Rest v)) :
    ∃ h : alternatingGroup X, OnRest v h.val j := by
  classical
  let u : Perm X := ofSubtype j
  have ur : OnRest v u j := fun x => ofSubtype_apply_of_mem j x.2
  by_cases pos : sign u=1
  · exact ⟨⟨u,mem_alternatingGroup.mpr pos⟩,ur⟩
  have neg := (Int.units_eq_one_or (sign u)).resolve_left pos
  have diff : v 0≠v 1 := v.injective.ne (by decide)
  have out (z : Rest v) (i : Fin 2) : z.val≠v i := fun eq =>
    z.2 (mem_map.mpr ⟨i,mem_univ _,eq.symm⟩)
  refine ⟨⟨u*swap (v 0) (v 1),mem_alternatingGroup.mpr (by simp [neg,diff])⟩,fun z => ?_⟩
  change u (swap (v 0) (v 1) z.val)=_
  rw [swap_apply_of_ne_of_ne (out z 0) (out z 1)]; exact ur z

private theorem support_on_rest {v : Fin 2 ↪ X} {g : Perm X} {p : Perm (Rest v)}
    (acts : OnRest v g p) : g.support.card≤p.support.card+2 := by
  classical
  have sub : g.support ⊆ (p.support.map (Embedding.subtype _)) ∪ univ.map v := by
    intro x hx
    by_cases pin : x ∈ univ.map v
    · exact mem_union_right _ pin
    · let z : Rest v := ⟨x,pin⟩
      exact mem_union_left _ (mem_map.mpr ⟨z,mem_support.mpr (fun eq =>
        mem_support.mp hx ((acts z).trans (congrArg Subtype.val eq))),rfl⟩)
  simpa only [card_map,card_univ,Fintype.card_fin] using (card_le_card sub).trans (card_union_le ..)

/-- A two-cycle on the pins forces the word to have even order independently of
its restriction to the complement. -/
theorem order_dvd_of_pins {I : Type*} (v : I ↪ X) (g : alternatingGroup X) (σ : Perm I)
    (pin : ∀ i, g.val (v i)=v (σ i)) : orderOf σ ∣ orderOf g := by
  have acts (j : ℕ) (i : I) : (g^j).val (v i)=v ((σ^j) i) := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih => simpa only [pow_succ,Subgroup.coe_mul,mul_apply,pin] using ih (σ i)
  apply orderOf_dvd_of_pow_eq_one
  ext i
  apply v.injective
  simpa only [pow_orderOf_eq_one,Subgroup.coe_one,one_apply] using (acts (orderOf g) i).symm

private theorem square_error_on_rest {v : Fin 2 ↪ X} {g h : alternatingGroup X}
    {p j : Perm (Rest v)} (rest : OnRest v g.val p) (hr : OnRest v h.val j) :
    ((g^2)⁻¹*(h*g*h⁻¹)).val.support.card≤((p^2)⁻¹*(j*p*j⁻¹)).support.card+2 := by
  apply support_on_rest (v := v)
  simpa only [sq,Subgroup.coe_mul,Subgroup.coe_inv] using
    rest_mul (rest_inv (rest_mul rest rest)) (rest_mul (rest_mul hr rest) (rest_inv hr))

/-- Extending a conjugator from the complement costs at most the two marked
points in Hamming distance. The extension always has even sign. -/
theorem lift_square_conjugator (v : Fin 2 ↪ X) (g : alternatingGroup X) (p j : Perm (Rest v))
    (rest : ∀ z : Rest v, g.val z=(p z).val) :
    ∃ h : alternatingGroup X,
      ((g^2)⁻¹*(h*g*h⁻¹)).val.support.card≤((p^2)⁻¹*(j*p*j⁻¹)).support.card+2 := by
  obtain ⟨h,hr⟩ := extend_even v j
  exact ⟨h,square_error_on_rest rest hr⟩

/-- An even conjugator already on the complement extends by the identity on the
pins and has the same order there as in the full alternating group. -/
theorem lift_square_with_order (v : Fin 2 ↪ X) (g : alternatingGroup X) (p : Perm (Rest v))
    (rest : ∀ z : Rest v, g.val z=(p z).val) (j : alternatingGroup (Rest v)) :
    ∃ h : alternatingGroup X, orderOf h=orderOf j ∧
      ((g^2)⁻¹*(h*g*h⁻¹)).val.support.card≤((p^2)⁻¹*(j.val*p*j.val⁻¹)).support.card+2 := by
  classical
  let h : alternatingGroup X := ⟨ofSubtype j.val,mem_alternatingGroup.mpr
    (by rw [sign_ofSubtype]; exact mem_alternatingGroup.mp j.2)⟩
  have hr : OnRest v h.val j.val := fun z => ofSubtype_apply_of_mem j.val z.2
  refine ⟨h,?_,square_error_on_rest rest hr⟩
  exact (Subgroup.orderOf_coe h).symm.trans ((orderOf_injective ofSubtype ofSubtype_injective j.val).trans (Subgroup.orderOf_coe j))


/-- The only input about squaring is local to the complement. Both estimates
refer to the same short word. -/
theorem marked_square_from_surgery {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (large : 648≤Fintype.card X) (v : Fin 2 ↪ X)
    (surgery : ∀ p : Perm (Rest v), ∃ j : Perm (Rest v),
      ((p^2)⁻¹*(j*p*j⁻¹)).support.card≤2*(p.cycleFactorsFinset.filter (fun c => Even c.support.card)).card) :
    ∃ g h : alternatingGroup X, Short S (Fintype.card X^2+2*Fintype.card X^74) g ∧
      (∀ i, g.val (v i)=v (swap (0 : Fin 2) 1 i)) ∧ 2 ∣ orderOf g ∧
      4*((g^2)⁻¹*(h*g*h⁻¹)).val.support.card≤Fintype.card X := by
  let σ : Perm (Fin 2) := swap 0 1
  obtain ⟨g,p,cost,pins,rest,count⟩ := prescribed_few_even_cycles gen v σ (by simp; omega)
  obtain ⟨j,budget⟩ := surgery p
  obtain ⟨h,error⟩ := lift_square_conjugator v g p j rest
  have rc : Fintype.card (Rest v)=Fintype.card X-2 := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ univ.map v),Fintype.card_coe,card_map,card_univ,Fintype.card_fin]
  have ord : orderOf σ=2 := IsSwap.orderOf ⟨0,1,by decide,rfl⟩
  refine ⟨g,h,by simpa only [Fintype.card_fin] using cost,pins,ord ▸ order_dvd_of_pins v g σ pins,?_⟩
  rw [rc] at count
  omega

end BabaiSeressMarkedSquare

#print axioms BabaiSeressMarkedSquare.lift_square_conjugator

#print axioms BabaiSeressMarkedSquare.marked_square_from_surgery
