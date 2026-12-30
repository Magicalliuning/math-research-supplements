import BabaiSeressMatchingAverage
import BabaiSeressBrayEven

/-!
# 一次短搬运使两个稳定子词的乘积可以区分

设 `U` 中的每个元素都逐点固定同一个 `r` 元组。如果两个元素在多于
`F` 个点上一致，它们的差就是一个有许多不动点的短词。否则每个相异对
至多在 `F^r` 个测试元组上无法区分。找到同时区分各对的测试元组后，
只需一个短词 `h`，就能让所有 `u*h*v` 互异。
-/

namespace BabaiSeressPinnedProduct

open Equiv Equiv.Perm Finset Function BabaiSeressDiameterTransfer BabaiSeressMatchingAverage

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem separator {r F : ℕ} {I : Type*} [Fintype I] (f : I → Perm X)
    (room : (Fintype.card I)^2*F^r < (Fintype.card X).descFactorial r)
    (few : ∀ a b : I, a≠b → Fintype.card {x : X // (f a) x=(f b) x} ≤ F) :
    ∃ y : Fin r ↪ X, ∀ a b : I, (∀ i, (f a) (y i)=(f b) (y i)) → a=b := by
  classical
  let E (p : I × I) := univ.filter (fun y : Fin r ↪ X => p.1≠p.2 ∧
    ∀ i, (f p.1) (y i)=(f p.2) (y i))
  have bound (p : I × I) : (E p).card ≤ F^r := by
    by_cases same : p.1=p.2
    · simp [E,same]
    let A := {x : X // (f p.1) x=(f p.2) x}
    let encode (y : E p) (i : Fin r) : A := ⟨y.val i,(mem_filter.mp y.2).2.2 i⟩
    have inj : Injective encode := by
      intro y z eq
      apply Subtype.ext
      ext i
      exact congrArg Subtype.val (congrFun eq i)
    have h := Fintype.card_le_of_injective encode inj
    rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at h
    exact h.trans (Nat.pow_le_pow_left (few _ _ same) _)
  have total : (univ.biUnion E).card ≤ (Fintype.card I)^2*F^r := calc
    _ ≤ ∑ p : I × I, (E p).card := card_biUnion_le
    _ ≤ ∑ _p : I × I, F^r := sum_le_sum (fun p _ => bound p)
    _ = _ := by simp [sq]
  have tupleCount : (univ : Finset (Fin r ↪ X)).card=(Fintype.card X).descFactorial r := by simp
  obtain ⟨y,_,good⟩ := exists_mem_notMem_of_card_lt_card ((total.trans_lt room).trans_eq tupleCount.symm)
  refine ⟨y,fun a b eq => ?_⟩
  by_contra diff
  exact good (mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_filter.mpr ⟨mem_univ _,diff,eq⟩⟩)

theorem many_fixed_or_injective_product {S : Set (alternatingGroup X)}
    (gen : Subgroup.closure S=⊤) {r F L : ℕ} (U : Finset (alternatingGroup X))
    (cost : ∀ u ∈ U, Short S L u) (p : Fin r ↪ X) (pin : ∀ u ∈ U, ∀ i, (u : Perm X) (p i)=p i)
    (space : r+2 ≤ Fintype.card X) (room : U.card^2*F^r < (Fintype.card X).descFactorial r) :
    (∃ w : alternatingGroup X, w≠1 ∧ Short S (2*L) w ∧ F<Fintype.card {x : X // (w : Perm X) x=x}) ∨
    ∃ h : alternatingGroup X, Short S (Fintype.card X^r) h ∧
      Injective (fun ab : U × U => ab.1.val*h*ab.2.val) ∧
      ∀ ab : U × U, Short S (2*L+Fintype.card X^r) (ab.1.val*h*ab.2.val) := by
  classical
  by_cases large : ∃ w : alternatingGroup X, w≠1 ∧ Short S (2*L) w ∧ F<Fintype.card {x : X // (w : Perm X) x=x}
  · exact Or.inl large
  right
  push Not at large
  have few (a b : U) (ne : a≠b) : Fintype.card {x : X // (a.val : Perm X) x=(b.val : Perm X) x} ≤ F := by
    let w := b.val⁻¹*a.val
    have wn : w≠1 := fun eq => ne (Subtype.ext (inv_mul_eq_one.mp eq).symm)
    have wc : Short S (2*L) w := by simpa [two_mul] using short_mul (short_inv (cost _ b.2)) (cost _ a.2)
    let e : {x : X // (a.val : Perm X) x=(b.val : Perm X) x} ≃ {x : X // (w : Perm X) x=x} :=
      Equiv.subtypeEquivRight (fun _ => (b.val : Perm X).symm_apply_eq.symm)
    exact (Fintype.card_congr e).le.trans (large w wn wc)
  obtain ⟨y,distinguish⟩ := separator (fun u : U => (u.val : Perm X)) (by simpa only [Fintype.card_coe] using room) few
  obtain ⟨g,wit⟩ := tuple_transporter (by simpa using space) p y
  obtain ⟨h,hc,hit⟩ := short_transporter gen p g
  have hp (i) : (h : Perm X) (p i)=y i := DFunLike.congr_fun (hit.trans wit) i
  have len : Short S (Fintype.card X^r) h := by
    apply short_mono _ hc
    rw [Fintype.card_embedding_eq,Fintype.card_fin]
    exact Nat.descFactorial_le_pow ..
  refine ⟨h,len,?_,fun ab => short_mono (by omega) (short_mul (short_mul (cost _ ab.1.2) len) (cost _ ab.2.2))⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  have same : a=c := distinguish a c (fun i => by
    have e := congrArg (fun z : alternatingGroup X => (z : Perm X) (p i)) eq
    change (a.val : Perm X) ((h : Perm X) ((b.val : Perm X) (p i)))=
      (c.val : Perm X) ((h : Perm X) ((d.val : Perm X) (p i))) at e
    simpa only [pin _ b.2,pin _ d.2,hp] using e)
  subst c
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel eq))

/-- Produce a large family with an entire common tuple, starting at the
given involution. The extra pins do not cost any loss in the counting bound. -/
theorem family_with_common_tuple {S : Set (alternatingGroup X)}
    (gen : Subgroup.closure S=⊤) {t : alternatingGroup X} {T F k r : ℕ}
    (tc : Short S T t) (tt : t*t=1) (below : F^2<Fintype.card X) (p : Fin r ↪ X)
    (enough : 2*(k+r)+2<(t : Perm X).support.card) (space : 2*(k+r)+6≤Fintype.card X) :
    let L := (2*T+2*Fintype.card X^(2*(k+r)+4))*Fintype.card X
    (∃ w : alternatingGroup X, w≠1 ∧ Short S L w ∧ F<Fintype.card {x : X // (w : Perm X) x=x}) ∨
    ∃ U : Finset (alternatingGroup X), Fintype.card X^k ≤ U.card*F^k ∧
      ∀ u ∈ U, u≠1 ∧ u*u=1 ∧ Short S L u ∧ Commute t u ∧ ∀ i, (u : Perm X) (p i)=p i := by
  classical
  let n := Fintype.card X
  let L := (2*T+2*n^(2*(k+r)+4))*n
  by_cases large : ∃ w : alternatingGroup X, w≠1 ∧ Short S L w ∧ F<Fintype.card {x : X // (w : Perm X) x=x}
  · exact Or.inl large
  right
  push Not at large
  let U := univ.filter (fun u : alternatingGroup X => u≠1 ∧ u*u=1 ∧ Short S L u ∧ Commute t u ∧
    ∀ i, (u : Perm X) (p i)=p i)
  refine ⟨U,BabaiSeressBrayEven.tuple_cover_bound U ?_ ?_,fun _ hu => (mem_filter.mp hu).2⟩
  · intro u hu
    obtain ⟨ne,_,cost,_,_⟩ := (mem_filter.mp hu).2
    exact large u ne cost
  · intro v
    let A := univ.image v ∪ univ.map p
    have cap : A.card ≤ k+r := by
      have a := card_union_le (univ.image v) (univ.map p)
      have b := card_image_le (s := univ) (f := v)
      simp only [card_map,card_univ,Fintype.card_fin] at a b
      dsimp only [A]
      omega
    have len : (2*T+2*n^(2*A.card+4))*n ≤ L := by
      dsimp [L]; gcongr; omega
    rcases BabaiSeressBrayEven.pin_in_centralizer gen tc tt below A (by omega) (by omega) with
      ⟨w,ne,cost,many⟩|⟨u,ne,sq,cost,cent,fix⟩
    · exact (Nat.not_lt_of_ge (large w ne (short_mono len cost)) many).elim
    · exact ⟨⟨u,mem_filter.mpr ⟨mem_univ _,ne,sq,short_mono len cost,cent,
        fun i => fix _ (mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩))⟩⟩,
        fun i => fix _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))⟩

/-- Every word `a*h*b` in the resulting square-sized family maps the same
input tuple to the same output tuple. -/
theorem preserving_separator {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    {r s F L : ℕ} (U : Finset (alternatingGroup X)) (cost : ∀ u ∈ U, Short S L u)
    (p : Fin (s+r) ↪ X) (pin : ∀ u ∈ U, ∀ i, (u : Perm X) (p i)=p i)
    (space : s+r+2 ≤ Fintype.card X) (room : U.card^2*F^r < (Fintype.card X-s).descFactorial r) :
    (∃ w : alternatingGroup X, w≠1 ∧ Short S (2*L) w ∧ F<Fintype.card {x : X // (w : Perm X) x=x}) ∨
    ∃ (h : alternatingGroup X) (q : Fin s ↪ X), Short S (Fintype.card X^(s+r)) h ∧
      Injective (fun ab : U × U => ab.1.val*h*ab.2.val) ∧
      ∀ (ab : U × U) (i : Fin s), ((ab.1.val*h*ab.2.val : alternatingGroup X) : Perm X) (q i)=q i := by
  classical
  let q : Fin s ↪ X := ⟨fun i => p (Fin.castAdd r i),fun i j eq =>
    Fin.ext (congrArg (fun z : Fin (s+r) => z.val) (p.injective eq))⟩
  let P := univ.map q
  let Y := {x : X // x ∉ P}
  have count : Fintype.card Y=Fintype.card X-s := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ P)]
    rw [Fintype.card_coe]
    simp only [P,card_map,card_univ,Fintype.card_fin]
  have avoids {u : alternatingGroup X} (hu : u ∈ U) (x : X) (hx : x ∉ P) : (u : Perm X) x ∉ P := by
    intro bad
    obtain ⟨j,_,eq⟩ := mem_map.mp bad
    exact hx (mem_map.mpr ⟨j,mem_univ _,(u : Perm X).injective ((pin u hu _).trans eq)⟩)
  let f (u : U) : Perm Y := (u.val : Perm X).subtypePermOfFintype (avoids u.2)
  by_cases large : ∃ w : alternatingGroup X, w≠1 ∧ Short S (2*L) w ∧ F<Fintype.card {x : X // (w : Perm X) x=x}
  · exact Or.inl large
  right
  push Not at large
  have few (a b : U) (diff : a≠b) : Fintype.card {x : Y // f a x=f b x} ≤ F := by
    let w := b.val⁻¹*a.val
    have wn : w≠1 := fun he => diff (Subtype.ext (inv_mul_eq_one.mp he).symm)
    have wc : Short S (2*L) w := by simpa [two_mul] using short_mul (short_inv (cost _ b.2)) (cost _ a.2)
    let code (y : {x : Y // f a x=f b x}) : {x : X // (w : Perm X) x=x} := ⟨y.val.val,by
      apply (b.val : Perm X).symm_apply_eq.mpr
      exact congrArg Subtype.val y.2⟩
    have inj : Injective code := fun _ _ he => Subtype.ext (Subtype.ext
      (congrArg (fun z : {x : X // (w : Perm X) x=x} => z.val) he))
    exact (Fintype.card_le_of_injective code inj).trans (large w wn wc)
  obtain ⟨y,distinguish⟩ := separator f (by simpa only [count,Fintype.card_coe] using room) few
  let src : (Fin s ⊕ Fin r) ↪ X := finSumFinEquiv.toEmbedding.trans p
  let dst : (Fin s ⊕ Fin r) ↪ X := ⟨Sum.elim q (fun i => (y i).val),by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (q.injective eq)
    · exact ((y j).2 (mem_map.mpr ⟨i,mem_univ _,eq⟩)).elim
    · exact ((y i).2 (mem_map.mpr ⟨j,mem_univ _,eq.symm⟩)).elim
    · exact congrArg Sum.inr (y.injective (Subtype.ext eq))⟩
  obtain ⟨g,move⟩ := tuple_transporter (by simpa using space) src dst
  obtain ⟨h,hc,hit⟩ := short_transporter gen src g
  have realize (i) : (h : Perm X) (src i)=dst i := DFunLike.congr_fun (hit.trans move) i
  refine ⟨h,q,short_mono ?_ hc,?_,?_⟩
  · simp only [Fintype.card_embedding_eq,Fintype.card_sum,Fintype.card_fin]
    exact Nat.descFactorial_le_pow ..
  · rintro ⟨a,b⟩ ⟨c,d⟩ eq
    have same : a=c := by
      apply distinguish
      intro i
      apply Subtype.ext
      have e := congrArg (fun z : alternatingGroup X => (z : Perm X) (src (.inr i))) eq
      change (a.val : Perm X) ((h : Perm X) ((b.val : Perm X) (p _)))=
        (c.val : Perm X) ((h : Perm X) ((d.val : Perm X) (p _))) at e
      rw [pin _ b.2,pin _ d.2] at e
      change (a.val : Perm X) ((h : Perm X) (src (.inr i)))=
        (c.val : Perm X) ((h : Perm X) (src (.inr i))) at e
      rw [realize] at e
      exact e
    subst c
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel eq))
  · rintro ⟨a,b⟩ i
    change (a.val : Perm X) ((h : Perm X) ((b.val : Perm X) (p _)))=p _
    rw [pin _ b.2]
    change (a.val : Perm X) ((h : Perm X) (q i))=q i
    rw [show (h : Perm X) (q i)=q i from realize (.inl i)]
    exact pin _ a.2 _

end BabaiSeressPinnedProduct

#print axioms BabaiSeressPinnedProduct.many_fixed_or_injective_product
#print axioms BabaiSeressPinnedProduct.family_with_common_tuple
#print axioms BabaiSeressPinnedProduct.preserving_separator
