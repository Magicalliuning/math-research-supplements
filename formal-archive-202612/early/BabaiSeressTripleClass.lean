import BabaiSeressBlockProjection

/-!
# 所有无不动点的三阶置换给出的生成集

在 `6m` 个点上，所有无不动点的三阶置换生成交错群，每个三循环是两个
原字母之积。对任意点对划分，有一个原字母将每一对送到两个不同的块。
因此对任何块标号置换，至少一半的点会给出错误标号。
-/

namespace BabaiSeressTripleClass

open Equiv Equiv.Perm Finset BabaiSeressBlockProjection BabaiSeressDiameterTransfer
open scoped Classical

abbrev Domain (I : Type*) := Points (I × ZMod 3)
variable {I : Type*} [Fintype I] [DecidableEq I]

def letters (X : Type*) [Fintype X] [DecidableEq X] : Set (alternatingGroup X) :=
  {r | (r : Perm X)^3=1 ∧ ∀ x, (r : Perm X) x≠x}

private theorem even_of_cube {X : Type*} [Fintype X] [DecidableEq X] {p : Perm X}
    (cube : p^3=1) : p∈alternatingGroup X := by
  apply mem_alternatingGroup.mpr
  rcases Int.units_eq_one_or (sign p) with good|bad
  · exact good
  · have h := congrArg sign cube
    rw [map_pow,map_one,bad] at h
    exact False.elim ((by decide : (-1 : ℤˣ)^3≠1) h)

private def shift (f : I → ZMod 2 → ZMod 3) : Perm (Domain I) where
  toFun x := ((x.1.1,x.1.2+f x.1.1 x.2),x.2)
  invFun x := ((x.1.1,x.1.2-f x.1.1 x.2),x.2)
  left_inv x := by simp
  right_inv x := by simp

omit [Fintype I] [DecidableEq I] in
private theorem shift_cube (f : I → ZMod 2 → ZMod 3) : (shift f)^3=1 := by
  ext ⟨⟨i,x⟩,j⟩
  · rfl
  · exact (by decide : ∀ a b : ZMod 3, a+b+b+b=a) x (f i j)
  · rfl

private def evenShift (f : I → ZMod 2 → ZMod 3) : alternatingGroup (Domain I) :=
  ⟨shift f,even_of_cube (shift_cube f)⟩

private theorem shift_mem (f : I → ZMod 2 → ZMod 3) (nz : ∀ i j, f i j≠0) :
    evenShift f ∈ letters (Domain I) := by
  refine ⟨shift_cube _,fun x h => nz x.1.1 x.2 ?_⟩
  have eq := congrArg (fun y : Domain I => y.1.2) h
  change x.1.2+f x.1.1 x.2=x.1.2 at eq
  simpa using eq

private theorem conj_cube {X : Type*} {p : Perm X} (v : Perm X) (cube : p^3=1) :
    (v*p*v⁻¹)^3=1 := by
  rw [show (v*p*v⁻¹)^3=v*p^3*v⁻¹ by simp [pow_succ,mul_assoc],cube]
  simp

private theorem conj_free {X : Type*} {p : Perm X} (v : Perm X) (free : ∀ x, p x≠x) :
    ∀ x, (v*p*v⁻¹) x≠x := by
  intro x eq
  apply free (v.symm x)
  apply v.injective
  exact eq.trans (v.apply_symm_apply x).symm

private theorem conj_mem {X : Type*} [Fintype X] [DecidableEq X] {r : alternatingGroup X}
    (hr : r∈letters X) (v : alternatingGroup X) : v*r*v⁻¹∈letters X :=
  ⟨conj_cube (v : Perm X) hr.1,conj_free (v : Perm X) hr.2⟩

private theorem two_letters (i₀ : I) :
    ∃ a ∈ letters (Domain I), ∃ b ∈ letters (Domain I),
      ((a*b : alternatingGroup (Domain I)) : Perm (Domain I)).IsThreeCycle := by
  let f (_ : I) (_ : ZMod 2) : ZMod 3 := 1
  let h (i : I) (j : ZMod 2) : ZMod 3 := if i=i₀ ∧ j=0 then 1 else -1
  let a := evenShift f
  let b := evenShift h
  refine ⟨a,shift_mem f (by intros; decide),b,shift_mem h (by intros; unfold h; split <;> decide),?_⟩
  let emb : ZMod 3 ↪ Domain I := ⟨fun x => ((i₀,x),0),fun _ _ eq => congrArg (fun y => y.1.2) eq⟩
  have supp : ((a*b : alternatingGroup _) : Perm _).support=univ.map emb := by
    ext ⟨⟨i,x⟩,j⟩
    rw [mem_support]
    by_cases same : i=i₀ ∧ j=0
    · obtain ⟨rfl,rfl⟩ := same
      have moved : ((a*b : alternatingGroup (Domain I)) : Perm (Domain I)) ((i,x),0)≠((i,x),0) := by
        intro eq
        have val := congrArg (fun y : Domain I => y.1.2) eq
        exact (by decide : ∀ z : ZMod 3, z+1+1≠z) x (by simpa [a,b,evenShift,shift,f,h] using val)
      exact iff_of_true moved (mem_map.mpr ⟨x,mem_univ _,rfl⟩)
    · have fixed : ((a*b : alternatingGroup _) : Perm _) ((i,x),j)=((i,x),j) := by
        change ((i,x+h i j+f i j),j)=_
        simp [h,f,same]
      refine iff_of_false (fun hn => hn fixed) ?_
      rintro m
      obtain ⟨y,_,eq⟩ := mem_map.mp m
      exact same ⟨(congrArg (fun t : Domain I => t.1.1) eq).symm,
        (congrArg (fun t : Domain I => t.2) eq).symm⟩
  exact card_support_eq_three_iff.mp (by rw [supp,card_map,card_univ,ZMod.card])

theorem generating_and_diameter [Nonempty I] :
    Subgroup.closure (letters (Domain I))=⊤ ∧
    (BabaiSeressConjectures.cayleyGraph (letters (Domain I))).diam≤2*Fintype.card (Domain I) := by
  obtain ⟨i⟩ : Nonempty I := inferInstance
  obtain ⟨a,ha,b,hb,hc⟩ := two_letters i
  have room : 5≤Fintype.card (Domain I) := by
    have positive := Fintype.card_pos (α := I)
    simp only [Domain,Points,Fintype.card_prod,ZMod.card]
    omega
  have fac (d : alternatingGroup (Domain I)) (hd : (d : Perm (Domain I)).IsThreeCycle) :
      ∃ u ∈ letters (Domain I), ∃ v ∈ letters (Domain I), u*v=d := by
    obtain ⟨g,eq⟩ := isConj_iff.mp
      (alternatingGroup.isThreeCycle_isConj (by simpa using room) hc hd)
    refine ⟨g*a*g⁻¹,conj_mem ha g,g*b*g⁻¹,conj_mem hb g,?_⟩
    simpa [mul_assoc] using eq
  constructor
  · apply le_antisymm le_top
    rw [← alternatingGroup.closure_isThreeCycles_eq_top,Subgroup.closure_le]
    intro d hd
    obtain ⟨u,hu,v,hv,rfl⟩ := fac d hd
    exact Subgroup.mul_mem _ (Subgroup.subset_closure hu) (Subgroup.subset_closure hv)
  · rw [Nat.mul_comm]
    apply diameter_of_three_cycles_short
    intro d hd
    obtain ⟨u,hu,v,hv,rfl⟩ := fac d hd
    exact short_mul (short_generator hu) (short_generator hv)

/-- The relabelling is chosen first. The same actual generator then defeats
every possible base permutation for that particular matching. -/
theorem every_pairing_fails (v : Perm (Domain I)) :
    ∃ r ∈ letters (Domain I), ∀ a : Perm (I × ZMod 3),
      Fintype.card (I × ZMod 3)≤(projectionErrors (v⁻¹*(r : Perm _)*v) a).card := by
  let f (_ : I) (j : ZMod 2) : ZMod 3 := if j=0 then 1 else -1
  let g := shift f
  have free := (shift_mem f (by intros; unfold f; split <;> decide)).2
  let p := v*g*v⁻¹
  have cube : p^3=1 := conj_cube v (shift_cube f)
  let r : alternatingGroup (Domain I) := ⟨p,even_of_cube cube⟩
  refine ⟨r,⟨cube,conj_free v free⟩,fun a => ?_⟩
  change _≤(projectionErrors (v⁻¹*(v*g*v⁻¹)*v) a).card
  rw [show v⁻¹*(v*g*v⁻¹)*v=g by group]
  have hit (x : I × ZMod 3) : ∃ j : ZMod 2, (x,j)∈projectionErrors g a := by
    by_cases eq : a x=(x.1,x.2+1)
    · refine ⟨1,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      rw [eq]
      intro same
      have val := congrArg Prod.snd same
      exact (by decide : ∀ z : ZMod 3, z+(-1)≠z+1) x.2 (by simpa [g,f,shift] using val)
    · exact ⟨0,mem_filter.mpr ⟨mem_univ _,by simpa [g,f,shift] using Ne.symm eq⟩⟩
  choose j hj using hit
  let pick (x : I × ZMod 3) : projectionErrors g a := ⟨(x,j x),hj x⟩
  have inj : Function.Injective pick := fun _ _ eq => congrArg (fun z : projectionErrors g a => z.val.1) eq
  simpa using Fintype.card_le_of_injective pick inj

end BabaiSeressTripleClass

#print axioms BabaiSeressTripleClass.generating_and_diameter
#print axioms BabaiSeressTripleClass.every_pairing_fails
