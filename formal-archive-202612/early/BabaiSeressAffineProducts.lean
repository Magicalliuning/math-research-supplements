import BabaiSeressCyclicIntersection
import Mathlib.FieldTheory.Finite.Basic

/-!
# 仿射群中的短词乘积及其不动点

在有限域的两份副本上同时作用，使每个仿射置换成为偶置换。
令 `H` 为乘法群，令 `t` 为加一。双陪集的乘积表示唯一，
但任何两个不同的乘积至多在两个点上取相同值。
-/

namespace BabaiSeressAffineProducts

open Equiv Equiv.Perm Finset Function
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private def double (s : Perm K) : alternatingGroup (K ⊕ K) :=
  ⟨s.sumCongr s,mem_alternatingGroup.mpr (by
    rw [sign_sumCongr]
    rcases Int.units_eq_one_or (sign s) with h|h <;> rw [h] <;> decide)⟩

def scalar (a : Kˣ) : alternatingGroup (K ⊕ K) := double a.mulLeft

private def scalarHom : Kˣ →* alternatingGroup (K ⊕ K) where
  toFun := scalar
  map_one' := by
    apply Subtype.ext
    ext x
    cases x with
    | inl x => exact congrArg Sum.inl (one_mul x)
    | inr x => exact congrArg Sum.inr (one_mul x)
  map_mul' a b := by
    apply Subtype.ext
    ext x
    cases x with
    | inl x => exact congrArg Sum.inl (mul_assoc a.val b.val x)
    | inr x => exact congrArg Sum.inr (mul_assoc a.val b.val x)

/-- The entire scalar dictionary consists of the first powers of one
fixed even permutation. -/
theorem cyclic_dictionary : ∃ g : alternatingGroup (K ⊕ K),
    ∀ a : Kˣ, ∃ e < Fintype.card Kˣ, g^e=scalar a := by
  classical
  obtain ⟨u,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Kˣ)
  refine ⟨scalar u,fun a => ?_⟩
  have ha : a ∈ Subgroup.zpowers u := gen ▸ Subgroup.mem_top a
  obtain ⟨e,he,eq⟩ := mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp ha)
  have bound : orderOf u=Fintype.card Kˣ := (orderOf_eq_card_of_zpowers_eq_top gen).trans
    Nat.card_eq_fintype_card
  exact ⟨e,bound ▸ mem_range.mp he,(map_pow scalarHom u e).symm.trans (congrArg scalar eq)⟩

def translation : alternatingGroup (K ⊕ K) := double (Equiv.addRight 1)

def product (i : Kˣ × Kˣ) := scalar i.1 * translation * scalar i.2

private def value (i : Kˣ × Kˣ) (x : K) : K := i.1.val * (i.2.val*x+1)

private theorem at_left (i : Kˣ × Kˣ) (x : K) :
    (product i : Perm (K ⊕ K)) (.inl x)=.inl (value i x) := rfl

private theorem at_right (i : Kˣ × Kˣ) (x : K) :
    (product i : Perm (K ⊕ K)) (.inr x)=.inr (value i x) := rfl

omit [Fintype K] [DecidableEq K] in
private theorem two_values {i j : Kˣ × Kˣ} {x y : K} (xy : x≠y)
    (hx : value i x=value j x) (hy : value i y=value j y) : i=j := by
  let a := i.1.val
  let b := i.2.val
  let c := j.1.val
  let d := j.2.val
  change a*(b*x+1)=c*(d*x+1) at hx
  change a*(b*y+1)=c*(d*y+1) at hy
  have fact : (a*b-c*d)*(x-y)=0 := by linear_combination hx-hy
  have slope : a*b=c*d := sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right (sub_ne_zero.mpr xy))
  have ac : a=c := by linear_combination hx-x*slope
  have adj : a*b=a*d := slope.trans (congrArg (· * d) ac.symm)
  have bd : b=d := mul_left_cancel₀ (show a≠0 from i.1.ne_zero) adj
  exact Prod.ext (Units.ext ac) (Units.ext bd)

theorem product_injective : Injective (product (K := K)) := by
  intro i j eq
  have same (x : K) : value i x=value j x := Sum.inl.inj
    ((at_left i x).symm.trans ((congrArg (fun a : alternatingGroup (K ⊕ K) =>
      (a : Perm (K ⊕ K)) (.inl x)) eq).trans (at_left j x)))
  exact two_values zero_ne_one (same 0) (same 1)

theorem agreement_le_two {i j : Kˣ × Kˣ} (diff : i≠j) :
    (univ.filter (fun z : K ⊕ K => (product i : Perm (K ⊕ K)) z=(product j : Perm (K ⊕ K)) z)).card≤2 := by
  classical
  let U := univ.filter (fun z : K ⊕ K => (product i : Perm (K ⊕ K)) z=(product j : Perm (K ⊕ K)) z)
  have field_eq (z : K ⊕ K) (hz : z∈U) : value i (Sum.elim id id z)=value j (Sum.elim id id z) := by
    have e := (mem_filter.mp hz).2
    cases z with
    | inl x => exact Sum.inl.inj ((at_left i x).symm.trans (e.trans (at_left j x)))
    | inr x => exact Sum.inr.inj ((at_right i x).symm.trans (e.trans (at_right j x)))
  rcases U.eq_empty_or_nonempty with empty|⟨z,hz⟩
  · change U.card≤2
    simp [empty]
  let x := Sum.elim id id z
  have inc : U ⊆ {Sum.inl x,Sum.inr x} := by
    intro w hw
    have eq : Sum.elim id id w=x := by
      by_contra ne
      exact diff (two_values ne (field_eq w hw) (field_eq z hz))
    cases w with
    | inl a => exact mem_insert.mpr (Or.inl (congrArg Sum.inl eq))
    | inr a =>
        apply mem_insert_of_mem
        apply mem_singleton.mpr
        exact congrArg Sum.inr eq
  exact (card_le_card inc).trans (by grw [card_insert_le,card_singleton])

private def affineMap (a b : K) (z : K ⊕ K) : K ⊕ K :=
  Sum.map (fun x => a*x+b) (fun x => a*x+b) z

private def affineSubgroup : Subgroup (alternatingGroup (K ⊕ K)) where
  carrier := {w | ∃ a : K, a≠0 ∧ ∃ b : K, ∀ z, (w : Perm (K ⊕ K)) z=affineMap a b z}
  one_mem' := ⟨1,one_ne_zero,0,fun z => by cases z <;> simp [affineMap]⟩
  mul_mem' := by
    rintro u v ⟨a,an,b,hu⟩ ⟨c,cn,d,hv⟩
    refine ⟨a*c,mul_ne_zero an cn,a*d+b,fun z => ?_⟩
    change (u : Perm (K ⊕ K)) ((v : Perm (K ⊕ K)) z)=_
    rw [hu,hv]
    cases z <;> simp [affineMap,mul_add,mul_assoc,add_assoc]
  inv_mem' := by
    rintro u ⟨a,an,b,hu⟩
    refine ⟨a⁻¹,inv_ne_zero an,-(a⁻¹*b),fun z => ?_⟩
    apply (u : Perm (K ⊕ K)).injective
    change (u : Perm (K ⊕ K)) ((u : Perm (K ⊕ K)).symm z)=_
    rw [Equiv.apply_symm_apply,hu]
    cases z <;> simp [affineMap,mul_add,an]

/-- Even allowing arbitrary words in the whole scalar group and the
translation, every nonidentity word fixes at most two points. -/
theorem every_affine_word_fixes_le_two (w : alternatingGroup (K ⊕ K))
    (word : w ∈ Subgroup.closure (insert translation (Set.range (scalar (K := K)))))
    (ne : w≠1) :
    (univ.filter (fun z : K ⊕ K => (w : Perm (K ⊕ K)) z=z)).card≤2 := by
  classical
  have incl : Subgroup.closure (insert translation (Set.range (scalar (K := K)))) ≤ affineSubgroup := by
    apply (Subgroup.closure_le _).mpr
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl|⟨a,rfl⟩
    · refine ⟨1,one_ne_zero,1,fun z => ?_⟩
      cases z <;> simp [affineMap,translation,double,Equiv.addRight]
    · refine ⟨a.val,a.ne_zero,0,fun z => ?_⟩
      cases z <;> simp [affineMap,scalar,double,Units.mulLeft]
  obtain ⟨a,_,b,act⟩ := incl word
  let U := univ.filter (fun z : K ⊕ K => (w : Perm (K ⊕ K)) z=z)
  have fix (z : K ⊕ K) (hz : z∈U) :
      a*Sum.elim id id z+b=Sum.elim id id z := by
    have e := (act z).symm.trans (mem_filter.mp hz).2
    cases z with
    | inl x => exact Sum.inl.inj e
    | inr x => exact Sum.inr.inj e
  rcases U.eq_empty_or_nonempty with empty|⟨z,hz⟩
  · change U.card≤2
    simp [empty]
  let x := Sum.elim id id z
  have hx : a*x+b=x := fix z hz
  have inc : U ⊆ {Sum.inl x, Sum.inr x} := by
    intro t ht
    let y := Sum.elim id id t
    have hy : a*y+b=y := fix t ht
    have eq : y=x := by
      by_contra diff
      have zero : (a-1)*(y-x)=0 := by linear_combination hy-hx
      have a1 := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr diff))
      have b0 : b=0 := by simpa [a1] using hx
      apply ne
      apply Subtype.ext
      ext v
      rw [act]
      cases v <;> simp [affineMap,a1,b0]
    cases t with
    | inl t => exact mem_insert.mpr (Or.inl (congrArg Sum.inl eq))
    | inr t => exact mem_insert_of_mem (mem_singleton.mpr (congrArg Sum.inr eq))
  exact (card_le_card inc).trans (by grw [card_insert_le,card_singleton])

end BabaiSeressAffineProducts

#print axioms BabaiSeressAffineProducts.cyclic_dictionary
#print axioms BabaiSeressAffineProducts.product_injective
#print axioms BabaiSeressAffineProducts.agreement_le_two
#print axioms BabaiSeressAffineProducts.every_affine_word_fixes_le_two
