import BabaiSeressCyclicIntersection
import BabaiSeressQuarterSupport
import Mathlib.FieldTheory.Finite.Basic

/-!
# 从点对上的仿射作用提取局部换位

在奇数阶有限域的每个点上放置两个坐标。如果短词在这些点对上实现全部
仿射变换，并有一个非恒定的短词在部分点对内交换两点，则可以构造只在两个
指定点对内翻转的短词。仿射变换的提升可以逐点选择是否交换两个坐标。
-/

namespace BabaiSeressFiberMasks

open Equiv Equiv.Perm Finset Function BabaiSeressDiameterTransfer

variable {K : Type*} [Fintype K] [DecidableEq K]

private abbrev G (K : Type*) [Fintype K] [DecidableEq K] := alternatingGroup (K × ZMod 2)

/-- A word acts within each pair, with `f x` recording its flip. -/
def Mask (w : G K) (f : K → ZMod 2) : Prop :=
  ∀ x i, (w : Perm (K × ZMod 2)) (x,i)=(x,i+f x)

/-- A lift of a map on the pairs can use a different flip on every pair. -/
def Lift (g : G K) (p : K → K) : Prop :=
  ∃ k : K → ZMod 2, ∀ x i, (g : Perm (K × ZMod 2)) (x,i)=(p x,i+k x)

private theorem multiply {u v : G K} {f k : K → ZMod 2} (hu : Mask u f) (hv : Mask v k) :
    Mask (u*v) (fun x => f x+k x) := by
  intro x i
  change (u : Perm _) ((v : Perm _) (x,i))=_
  rw [hv,hu]
  congr 1
  abel

private theorem pullback {S : Set (G K)} {D L : ℕ} {w g : G K} {f : K → ZMod 2} {p : K → K}
    (wc : Short S L w) (gc : Short S D g) (mw : Mask w f) (lift : Lift g p) :
    ∃ z : G K, Short S (2*D+L) z ∧ Mask z (fun x => f (p x)) := by
  obtain ⟨k,hk⟩ := lift
  refine ⟨g⁻¹*w*g,short_mono (by omega) (short_mul (short_mul (short_inv gc) wc) gc),?_⟩
  intro x i
  apply (g : Perm _).injective
  change (g : Perm _) ((g : Perm _).symm ((w : Perm _) ((g : Perm _) (x,i))))=_
  rw [Equiv.apply_symm_apply,hk,mw,hk]
  congr 1
  abel

private theorem finite_sum {I : Type*} (T : Finset I) {S : Set (G K)} {D : ℕ}
    (f : I → K → ZMod 2)
    (words : ∀ i ∈ T, ∃ w : G K, Short S D w ∧ Mask w (f i)) :
    ∃ w : G K, Short S (T.card*D) w ∧ Mask w (fun x => ∑ i ∈ T, f i x) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1,fun x => by simp,fun x i => by simp⟩
  | @insert u T outside ih =>
    obtain ⟨z,zc,mz⟩ := words u (mem_insert_self ..)
    obtain ⟨w,wc,mw⟩ := ih (fun i hi => words i (mem_insert_of_mem hi))
    refine ⟨z*w,?_,?_⟩
    · simpa only [card_insert_of_notMem outside,Nat.add_mul,one_mul,Nat.add_comm] using short_mul zc wc
    · simpa only [sum_insert outside] using multiply mz mw

variable [Field K]

private theorem all_but_one {S : Set (G K)} {D L : ℕ}
    (odd : (Fintype.card K : ZMod 2)=1)
    (lifts : ∀ a : K, a≠0 → ∀ b : K, ∃ h : G K, Short S D h ∧ Lift h (fun x => a*x+b))
    {w : G K} {f : K → ZMod 2} (wc : Short S L w) (mw : Mask w f)
    (varies : ∃ c d, f c≠f d) (v : K) :
    ∃ z : G K, Short S ((Fintype.card K-1)*(2*D+L)) z ∧
      Mask z (fun x => if x=v then 0 else 1) := by
  classical
  let total := ∑ x, f x
  obtain ⟨c,hc⟩ : ∃ c, f c≠total := by
    by_contra! same
    obtain ⟨a,b,diff⟩ := varies
    exact diff ((same a).trans (same b).symm)
  let T := (univ : Finset K).erase 0
  let F (a x : K) := f (a*(x-v)+c)
  have words (a : K) (ha : a∈T) : ∃ z : G K, Short S (2*D+L) z ∧ Mask z (F a) := by
    obtain ⟨h,hcost,lift⟩ := lifts a (ne_of_mem_erase ha) (c-a*v)
    obtain ⟨z,zc,mz⟩ := pullback wc hcost mw lift
    refine ⟨z,zc,fun x i => ?_⟩
    rw [mz]
    dsimp only [F]
    rw [show a*x+(c-a*v)=a*(x-v)+c by ring]
  obtain ⟨z,zc,mz⟩ := finite_sum T F words
  refine ⟨z,by simpa [T] using zc,?_⟩
  intro x i
  rw [mz]
  congr 2
  have sum_all := sum_erase_add (univ : Finset K) (F · x) (mem_univ 0)
  change (∑ a ∈ T, F a x)+F 0 x=∑ a, F a x at sum_all
  have at0 : F 0 x=f c := by simp [F]
  rw [at0] at sum_all
  by_cases eq : x=v
  · subst x
    have full : (∑ a, F a v)=f c := by simp [F,nsmul_eq_mul,odd]
    rw [full] at sum_all
    simpa using sum_all
  · let u : Kˣ := Units.mk0 (x-v) (sub_ne_zero.mpr eq)
    let e := u.mulRight.trans (Equiv.addRight c)
    have full : (∑ a, F a x)=total := Equiv.sum_comp e f
    rw [full] at sum_all
    have nz : (∑ a ∈ T, F a x)≠0 := by
      intro zero
      exact hc (by simpa only [zero,zero_add] using sum_all)
    have binary : ∀ t : ZMod 2, t≠0 → t=1 := by decide
    simpa [eq] using binary _ nz

/-- For any two distinct base points the same word flips exactly their
two fibers. Its length is linear in the size of the base and in the input costs. -/
theorem prescribed_two {S : Set (G K)} {D L : ℕ} (odd : (Fintype.card K : ZMod 2)=1)
    (lifts : ∀ a : K, a≠0 → ∀ b : K, ∃ h : G K, Short S D h ∧ Lift h (fun x => a*x+b))
    {w : G K} {f : K → ZMod 2} (wc : Short S L w) (mw : Mask w f)
    (varies : ∃ c d, f c≠f d) (u v : K) (different : u≠v) :
    ∃ p : G K, Short S (2*((Fintype.card K-1)*(2*D+L))) p ∧
      Mask p (fun x => if x=u ∨ x=v then 1 else 0) := by
  obtain ⟨a,ac,ma⟩ := all_but_one odd lifts wc mw varies u
  obtain ⟨b,bc,mb⟩ := all_but_one odd lifts wc mw varies v
  refine ⟨a*b,by simpa only [two_mul] using short_mul ac bc,?_⟩
  intro x i
  have h := multiply ma mb x i
  have zz : (1+1 : ZMod 2)=0 := by decide
  by_cases xu : x=u
  · subst x
    simpa [different] using h
  · by_cases xv : x=v
    · simpa [xu,xv,different.symm] using h
    · simpa [xu,xv,zz] using h

private def tuple {Y : Type*} (x y : Y) (ne : x≠y) : Fin 2 ↪ Y where
  toFun := ![x,y]
  inj' := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ne eq).elim | exact (ne eq.symm).elim

private theorem splitting_letter {S : Set (G K)} (gen : Subgroup.closure S=⊤) :
    ∃ g ∈ S, ∃ x : K, ((g : Perm (K × ZMod 2)) (x,0)).1≠((g : Perm (K × ZMod 2)) (x,1)).1 := by
  classical
  let t : Perm (K × ZMod 2) := (Equiv.refl K).prodCongr (Equiv.addRight 1)
  have partner {a b : K × ZMod 2} (same : a.1=b.1) (ne : a≠b) : b=t a := by
    obtain ⟨x,i⟩ := a
    obtain ⟨y,j⟩ := b
    change x=y at same
    subst y
    have bits : i≠j := fun e => ne (Prod.ext rfl e)
    have bit : ∀ i j : ZMod 2, i≠j → j=i+1 := by decide
    exact Prod.ext rfl (bit i j bits)
  by_contra! stable
  have comm (s : G K) (hs : s∈S) : Commute (s : Perm _) t := by
    have first (x : K) : (s : Perm _) (x,1)=t ((s : Perm _) (x,0)) :=
      partner (stable s hs x) ((s : Perm (K × ZMod 2)).injective.ne
        (show ((x,0) : K × ZMod 2)≠(x,1) by simp))
    have second (x : K) : (s : Perm _) (x,0)=t ((s : Perm _) (x,1)) :=
      partner (stable s hs x).symm ((s : Perm (K × ZMod 2)).injective.ne
        (show ((x,1) : K × ZMod 2)≠(x,0) by simp))
    apply Equiv.ext
    rintro ⟨x,i⟩
    change (s : Perm _) (x,i+1)=t ((s : Perm _) (x,i))
    fin_cases i
    · exact first x
    · exact second x
  have all (s : G K) : Commute (s : Perm _) t := by
    have mem : s∈Subgroup.closure S := gen ▸ Subgroup.mem_top s
    induction mem using Subgroup.closure_induction with
    | mem s hs => exact comm s hs
    | one => exact Commute.one_left _
    | mul x y _ _ hx hy => exact hx.mul_left hy
    | inv x _ hx => exact hx.inv_left
  let v := tuple ((0,0) : K × ZMod 2) (0,1) (by simp)
  let u := tuple ((0,0) : K × ZMod 2) (1,0) (by simp)
  have card : 2≤Fintype.card K := Fintype.one_lt_card
  obtain ⟨g,hg⟩ := BabaiSeressMatchingAverage.tuple_transporter (by
    simp only [Fintype.card_fin,Fintype.card_prod,ZMod.card]; omega) v u
  have ga : (g : Perm (K × ZMod 2)) (0,0)=(0,0) := DFunLike.congr_fun hg 0
  have gb : (g : Perm (K × ZMod 2)) (0,1)=(1,0) := DFunLike.congr_fun hg 1
  have e := congrArg (fun z : Perm (K × ZMod 2) => z (0,0)) (all g).eq
  change (g : Perm _) (0,1)=t ((g : Perm _) (0,0)) at e
  rw [ga,gb] at e
  exact one_ne_zero (congrArg Prod.fst e)

omit [Field K] in
private theorem mask_support {p : G K} {u v : K}
    (m : Mask p (fun x => if x=u ∨ x=v then 1 else 0)) (y : K × ZMod 2) :
    y∈(p : Perm _).support ↔ y.1=u ∨ y.1=v := by
  obtain ⟨x,i⟩ := y
  rw [Perm.mem_support,m]
  by_cases h : x=u ∨ x=v <;> simp [h]

private theorem intersecting_masks {S : Set (G K)} (gen : Subgroup.closure S=⊤)
    (room : 5≤Fintype.card K) {B : ℕ}
    (masks : ∀ u v : K, u≠v → ∃ p : G K, Short S B p ∧
      Mask p (fun x => if x=u ∨ x=v then 1 else 0)) :
    ∃ (p q : G K) (z : K × ZMod 2), Short S B p ∧ Short S (B+2) q ∧
      (p : Perm _).support ∩ (q : Perm _).support={z} := by
  classical
  obtain ⟨g,gs,a,split⟩ := splitting_letter gen
  let h : Perm (K × ZMod 2) := g
  let z := h (a,0)
  let u := z.1
  let F := (univ : Finset (ZMod 2)).image (fun i => (h.symm (u,i)).1)
  have size (f : ZMod 2 → K) : (univ.image f).card≤2 := by
    simpa only [card_univ,ZMod.card] using (card_image_le (s := univ) (f := f))
  have small : (insert a F).card< (univ : Finset K).card := by
    have := card_insert_le a F
    have sf : F.card≤2 := size _
    rw [card_univ]; omega
  obtain ⟨b,_,free⟩ := exists_mem_notMem_of_card_lt_card small
  have ab : a≠b := fun eq => free (eq ▸ mem_insert_self a F)
  have outside (i : ZMod 2) : (h (b,i)).1≠u := by
    intro first
    apply free
    apply mem_insert_of_mem
    refine mem_image.mpr ⟨(h (b,i)).2,mem_univ _,?_⟩
    rw [← first]
    exact congrArg Prod.fst (h.symm_apply_apply _)
  let Y (c : K) := univ.image (fun i : ZMod 2 => (h (c,i)).1)
  have space : (Y a ∪ Y b).card<(univ : Finset K).card := by
    have both := card_union_le (Y a) (Y b)
    have sa : (Y a).card≤2 := size _
    have sb : (Y b).card≤2 := size _
    rw [card_univ]; omega
  obtain ⟨v,_,skip⟩ := exists_mem_notMem_of_card_lt_card space
  have notv (c : K) (hc : c=a ∨ c=b) (i : ZMod 2) : (h (c,i)).1≠v := by
    intro eq
    have mark : v ∈ Y c := mem_image.mpr ⟨i,mem_univ _,eq⟩
    rcases hc with rfl|rfl
    · exact skip (mem_union_left _ mark)
    · exact skip (mem_union_right _ mark)
  obtain ⟨p,pc,mp⟩ := masks u v (notv a (Or.inl rfl) 0)
  obtain ⟨t,tc,mt⟩ := masks a b ab
  let q := g*t*g⁻¹
  have qc : Short S (B+2) q := short_mono (by omega)
    (short_mul (short_mul (short_generator gs) tc) (short_inv (short_generator gs)))
  refine ⟨p,q,z,pc,qc,?_⟩
  change (p : Perm _).support ∩ (h*(t : Perm _)*h⁻¹).support={z}
  rw [support_conj]
  ext y
  rw [mem_inter,mem_singleton,mask_support mp]
  constructor
  · rintro ⟨first,hy⟩
    obtain ⟨⟨c,i⟩,hc,rfl⟩ := mem_map.mp hy
    have atc := (mask_support mt (c,i)).mp hc
    change c=a ∨ c=b at atc
    change (h (c,i)).1=u ∨ (h (c,i)).1=v at first
    have at_u := first.resolve_right (notv c atc i)
    rcases atc with rfl|rfl
    · fin_cases i
      · rfl
      · exact (split at_u.symm).elim
    · exact (outside i at_u).elim
  · rintro rfl
    exact ⟨Or.inl rfl,mem_map.mpr ⟨(a,0),(mask_support mt _).mpr (Or.inl rfl),rfl⟩⟩

/-- The original generating set can be arbitrary outside the specified
short words. An original letter supplies the crossing of the two matchings. -/
theorem diameter_of_mask {S : Set (G K)} (gen : Subgroup.closure S=⊤)
    (room : 5≤Fintype.card K) {D L : ℕ} (odd : (Fintype.card K : ZMod 2)=1)
    (lifts : ∀ a : K, a≠0 → ∀ b : K, ∃ h : G K, Short S D h ∧ Lift h (fun x => a*x+b))
    {w : G K} {f : K → ZMod 2} (wc : Short S L w) (mw : Mask w f)
    (varies : ∃ c d, f c≠f d) :
    let n := 2*Fintype.card K
    (BabaiSeressConjectures.cayleyGraph S).diam ≤
      n*(8*((Fintype.card K-1)*(2*D+L))+4+2*n^3) := by
  obtain ⟨p,q,z,pc,qc,meet⟩ := intersecting_masks gen room (prescribed_two odd lifts wc mw varies)
  have size : Fintype.card (K × ZMod 2)=2*Fintype.card K := by simp [ZMod.card,Nat.mul_comm]
  have h := diameter_of_single_intersection gen (by rw [size]; omega) pc qc z meet
  rw [size] at h
  convert h using 1
  ring

end BabaiSeressFiberMasks

#print axioms BabaiSeressFiberMasks.prescribed_two
#print axioms BabaiSeressFiberMasks.diameter_of_mask
