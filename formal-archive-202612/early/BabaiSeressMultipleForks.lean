import BabaiSeressForkedEdges

/-! # Tuple transport by two short conjugates with identical action on a marked block -/

namespace BabaiSeressMultipleForks

open Equiv Equiv.Perm Function Finset BabaiSeressIsolatedCycles BabaiSeressDiameterTransfer
open scoped Classical

variable {X P I : Type*} [Fintype X] [DecidableEq X] [Fintype P] [Fintype I]

private def pattern (a : Perm P) : Perm (P ⊕ (I × Fin 3)) :=
  a.sumCongr ((Equiv.refl I).prodCongr (finRotate 3))

private noncomputable def pinsWith (pin : P ↪ X) {T : Type*} (v : T ↪ Rest pin) : P ⊕ T ↪ X :=
  (Embedding.sumMap (Embedding.refl P) v).trans (BabaiSeressExactMarker.splitPins pin).toEmbedding

private def pair {T : Type*} (u v : I ↪ T) (sep : ∀ i j, u i≠v j) : I × Bool ↪ T where
  toFun t := if t.2 then v t.1 else u t.1
  inj' := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    cases b <;> cases c <;> simp only [Bool.false_eq_true,if_false,if_true] at h
    · exact congrArg (fun z => (z,false)) (u.injective h)
    · exact (sep i j h).elim
    · exact (sep j i h.symm).elim
    · exact congrArg (fun z => (z,true)) (v.injective h)

private def edge (t : I × Bool) : I × Fin 3 := (t.1,if t.2 then 1 else 0)

private def edges : I × Bool ↪ I × Fin 3 := ⟨edge,by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have ij := congrArg Prod.fst h
  change i=j at ij; subst j
  cases b <;> cases c <;> simp_all [edge]⟩

/-- A single odd-order word is chosen before the two tuples. Its short conjugates
which agree on every marked point realize every tuple transport by a difference. -/
theorem tuple_differences {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (pin : P ↪ X) (a : Perm P) {m : ℕ} (odd : Odd m) (three : 3∣m) (am : a^m=1)
    (room : Fintype.card P+3*Fintype.card I+2≤Fintype.card X) :
    let n := Fintype.card X
    let k := Fintype.card I
    let l := Fintype.card P
    let B := 2*n^(l+2*k)+m*n^(l+3*k+1)
    ∃ g : alternatingGroup X, Odd (orderOf g) ∧
      (∀ u v : I ↪ Rest pin, (∀ i j, u i≠v j) → ∃ b : alternatingGroup X,
        IsConj g b ∧ Short S B b ∧ (∀ i, b.val (pin i)=pin (a i)) ∧ ∀ i, b.val (u i)=(v i).val) ∧
      ∀ u v : I ↪ Rest pin, ∃ b c : alternatingGroup X,
        IsConj g b ∧ IsConj g c ∧ Short S B b ∧ Short S B c ∧
        (∀ i, b.val (pin i)=pin (a i)) ∧ (∀ i, c.val (pin i)=pin (a i)) ∧
        (∀ i, (c⁻¹*b).val (pin i)=pin i) ∧ ∀ i, (c⁻¹*b).val (u i)=(v i).val := by
  classical
  let n := Fintype.card X
  let l := Fintype.card P
  let k := Fintype.card I
  let B := 2*n^(l+2*k)+m*n^(l+3*k+1)
  have size : Fintype.card (Rest pin)=n-l := by rw [Fintype.card_subtype_compl (fun x => x ∈ univ.map pin),Fintype.card_coe,card_map,card_univ]
  obtain ⟨stars⟩ := Embedding.nonempty_of_card_le (show Fintype.card (I × Fin 3)≤Fintype.card (Rest pin) by rw [size,Fintype.card_prod,Fintype.card_fin]; dsimp [n,l]; omega)
  let all := pinsWith pin stars
  let pat := pattern (I := I) a
  have period : (finRotate 3)^m=1 := by
    obtain ⟨t,eq⟩ := three; rw [eq,pow_mul,show finRotate 3^3=1 by decide,one_pow]
  have full : pat^m=1 := by
    let tick : Perm (I × Fin 3) := (Equiv.refl I).prodCongr (finRotate 3)
    have tk : tick^m=1 := by
      have acts (d : ℕ) (i : I) (z : Fin 3) : (tick^d) (i,z)=(i,(finRotate 3^d) z) := by
        induction d generalizing z with
        | zero => rfl
        | succ d ih => rw [pow_succ,pow_succ (finRotate 3),mul_apply,mul_apply]; exact ih _
      ext1 x; obtain ⟨i,z⟩ := x; rw [acts,period]; rfl
    change ((sumCongrHom _ _) (a,tick))^m=1
    rw [←map_pow,show (a,tick)^m=1 from Prod.ext am tk,map_one]
  have tot : Fintype.card (P ⊕ (I × Fin 3))=l+3*k := by simp [l,k,Nat.mul_comm]
  obtain ⟨g,go,cost,marked⟩ := BabaiSeressForkedEdges.exact_odd_lift gen all pat (odd.of_dvd_nat (orderOf_dvd_of_pow_eq_one full)) (by rw [tot]; exact room)
  have gc : Short S (m*n^(l+3*k+1)) g := by
    rw [tot] at cost
    exact short_mono (Nat.mul_le_mul_right _ (Nat.le_of_dvd (by obtain ⟨t,ht⟩ := odd; omega) (orderOf_dvd_of_pow_eq_one full))) cost
  let source :=  pinsWith pin (edges.trans stars)
  have lift (u v : I ↪ Rest pin) (sep : ∀ i j, u i≠v j) : ∃ b : alternatingGroup X,
      IsConj g b ∧ Short S B b ∧ (∀ i, b.val (pin i)=pin (a i)) ∧ ∀ i, b.val (u i)=(v i).val := by
    let target := pinsWith pin (pair u v sep)
    have sz : Fintype.card (P ⊕ (I × Bool))=l+2*k := by simp [l,k,Nat.mul_comm]
    obtain ⟨t,hh⟩ := BabaiSeressMatchingAverage.tuple_transporter (by rw [sz]; dsimp [l,k]; omega) source target
    obtain ⟨h,hc,agree⟩ := short_transporter gen source t
    have hit (i) : h.val (source i)=target i := DFunLike.congr_fun (agree.trans hh) i
    have cp : Short S (n^(l+2*k)) h := short_mono (by rw [Fintype.card_embedding_eq,sz]; exact Nat.descFactorial_le_pow ..) hc
    let b := h*g*h⁻¹
    have inter (x) : b.val (h.val x)=h.val (g.val x) := by change h.val (g.val (h.val.symm (h.val x)))=_; rw [symm_apply_apply]
    have hp (i : P) : h.val (pin i)=pin i := hit (.inl i)
    have start (i : I) : h.val (all (.inr (i,0)))=(u i).val := hit (.inr (i,false))
    have finish (i : I) : h.val (all (.inr (i,1)))=(v i).val := hit (.inr (i,true))
    refine ⟨b,isConj_iff.mpr ⟨h,rfl⟩,short_mono (show n^(l+2*k)+m*n^(l+3*k+1)+n^(l+2*k)≤B by dsimp [B]; omega) (short_mul (short_mul cp gc) (short_inv cp)),?_,?_⟩
    · intro i; rw [←hp i,inter,show g.val (pin i)=pin (a i) from marked (.inl i),hp]
    · intro i; rw [←start i,inter,show g.val (all (.inr (i,0)))=all (.inr (i,1)) from marked (.inr (i,0)),finish]
  refine ⟨g,go,lift,fun u v => ?_⟩
  let used := univ.map u ∪ univ.map v
  have cap : used.card≤2*k := by simpa only [used,card_map,card_univ,k,two_mul] using card_union_le (univ.map u) (univ.map v)
  obtain ⟨j⟩ := Embedding.nonempty_of_card_le (show Fintype.card I≤Fintype.card (usedᶜ : Finset (Rest pin)) by rw [Fintype.card_coe,Finset.card_compl,size]; dsimp [n,l,k] at *; omega)
  let mid := j.trans (Embedding.subtype _)
  have out (i : I) : mid i∉used := mem_compl.mp (j i).2
  obtain ⟨b,bc,bs,bp,bu⟩ := lift u mid (fun i j e => out j (mem_union_left _ (mem_map.mpr ⟨i,mem_univ _,e⟩)))
  obtain ⟨c,cc,cs,cp,cv⟩ := lift v mid (fun i j e => out j (mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,e⟩)))
  refine ⟨b,c,bc,cc,bs,cs,bp,cp,fun i => c.val.injective ?_,fun i => c.val.injective ?_⟩
  · change c.val (c.val.symm (b.val (pin i)))=_; rw [apply_symm_apply,bp,cp]
  · change c.val (c.val.symm (b.val (u i)))=_; rw [apply_symm_apply,bu,cv]

end BabaiSeressMultipleForks

#print axioms BabaiSeressMultipleForks.tuple_differences
