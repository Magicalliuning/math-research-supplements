import BabaiSeressProjectiveForks

/-! # The entire marked subgroup can have large minimum support -/

namespace BabaiSeressProjectiveLine

open Equiv Equiv.Perm Finset Function

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private theorem fixed_pow_subset (σ : K ≃+* K) (k : ℤ) : fixedPoints σ.toEquiv ⊆ fixedPoints (σ^k).toEquiv := by
  intro x hx
  have eq : σ x=x := (mem_filter.mp hx).2
  have powFix (τ : K ≃+* K) (h : τ x=x) (j : ℕ) : (τ^j) x=x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ']; change τ ((τ^j) x)=x; rw [ih,h]
  apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
  change (σ^k) x=x
  cases k with
  | ofNat j => exact powFix σ eq j
  | negSucc j =>
    have inv : σ⁻¹ x=x := (congrArg σ.symm eq).symm.trans (σ.symm_apply_apply _)
    change (σ^(j+1))⁻¹ x=x
    rw [←inv_pow]
    exact powFix σ⁻¹ inv _

private theorem fixed_field_of_power {σ τ : K ≃+* K} (prime : (orderOf σ).Prime)
    (mem : τ∈Subgroup.zpowers σ) (ne : τ≠1) : fixedPoints τ.toEquiv ⊆ fixedPoints σ.toEquiv := by
  let H := Subgroup.zpowers σ
  let t : H := ⟨τ,mem⟩
  let g : H := ⟨σ,Subgroup.mem_zpowers σ⟩
  let _ : Fact (orderOf σ).Prime := ⟨prime⟩
  have non : t≠1 := fun eq => ne (congrArg Subtype.val eq)
  have all : g∈Subgroup.zpowers t := mem_zpowers_of_prime_card (p := orderOf σ) (Nat.card_zpowers σ) non
  obtain ⟨k,eq⟩ := all
  have back : τ^k=σ := congrArg Subtype.val eq
  exact back ▸ fixed_pow_subset τ k

private theorem extend_odd {X : Type*} [Fintype X] [DecidableEq X] (p : Perm X) {d : ℕ}
    (odd : Odd d) (kill : p^d=1) : p∈alternatingGroup X := by
  apply mem_alternatingGroup.mpr
  rcases Int.units_eq_one_or (sign p) with pos|neg
  · exact pos
  · have bad := congrArg sign kill
    simp only [map_pow,map_one,neg,odd.neg_one_pow] at bad
    exact (by decide : (-1:ℤˣ)≠1) bad |>.elim

private def glue7 : Perm (Fin 7) × Perm (Line K) →* Perm (Fin 7 ⊕ Line K) := sumCongrHom ..

def graph (σ : K ≃+* K) : Subgroup (Perm (Fin 7 ⊕ Line K)) where
  carrier := {p | ∃ (τ : K ≃+* K) (b : Perm (Line K)) (k : ℤ),
    τ=σ^k ∧ Twisted τ b ∧ p=glue7 ((finRotate 7)^k,b)}
  one_mem' := ⟨1,1,0,by simp,twisted_one,by simp [glue7]⟩
  mul_mem' := by
    rintro _ _ ⟨_,b,i,rfl,hb,rfl⟩ ⟨_,c,j,rfl,hc,rfl⟩
    exact ⟨_,b*c,i+j,(zpow_add ..).symm,twisted_mul hb hc,by rw [zpow_add,←map_mul]; rfl⟩
  inv_mem' := by
    rintro _ ⟨_,b,i,rfl,hb,rfl⟩
    exact ⟨_,b⁻¹,-i,(zpow_neg ..).symm,twisted_inv hb,by rw [zpow_neg,←map_inv]; rfl⟩

omit [DecidableEq K] in
/-- The field automorphism and the three images of a projective frame determine
both blocks. This bounds the number of possible models independently of a generating set. -/
theorem graph_card (σ : K ≃+* K) (ord : orderOf σ=7) : Nat.card (graph σ)≤7*(Fintype.card (Line K))^3 := by
  classical
  let H := graph σ
  have parts (p : H) : ∃ (k : ℤ) (b : Perm (Line K)), Twisted (σ^k) b ∧ p.val=glue7 ((finRotate 7)^k,b) := by
    obtain ⟨_,b,k,rfl,t,e⟩ := p.2; exact ⟨k,b,t,e⟩
  choose k b tw rep using parts
  let tag (p : H) : Subgroup.zpowers σ := ⟨σ^(k p),Subgroup.zpow_mem_zpowers ..⟩
  let frame : Fin 3 → Line K := ![none,some 0,some 1]
  let code (p : H) := (tag p,fun i : Fin 3 => b p (frame i))
  have inject : Injective code := by
    intro p q same
    have auto : σ^(k p)=σ^(k q) := congrArg (fun c => (c.1 : Subgroup.zpowers σ).val) same
    have rot : (finRotate 7)^(k p)=(finRotate 7)^(k q) := by
      apply (mul_inv_eq_one.mp ?_)
      rw [←zpow_sub]; apply orderOf_dvd_iff_zpow_eq_one.mp
      have o : orderOf (finRotate 7)=7 := by
        let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
        exact orderOf_eq_prime (by decide : finRotate 7^7=1) (by decide : finRotate 7≠1)
      rw [o,←ord]; apply orderOf_dvd_iff_zpow_eq_one.mpr; rw [zpow_sub,auto,mul_inv_cancel]
    let h := (b q)⁻¹*b p
    have plain : Twisted 1 h := by simpa only [auto,inv_mul_cancel] using twisted_mul (twisted_inv (tw q)) (tw p)
    have fix (i : Fin 3) : h (frame i)=frame i := by
      have images : b p (frame i)=b q (frame i) := congrArg (fun z => z.2 i) same
      change (b q).symm (b p (frame i))=_; rw [images,symm_apply_apply]
    have id := identity_of_three plain (a := (none : Line K)) (b := some 0) (c := some 1)
      (by simp) (by simp) (by simp) (fix 0) (fix 1) (fix 2)
    have rest : b p=b q := (inv_mul_eq_one.mp id).symm
    exact Subtype.ext (by rw [rep p,rep q,rot,rest])
  let _ : Finite (Subgroup.zpowers σ) := Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers,ord]; decide)
  have bound := Nat.card_le_card_of_injective code inject
  rw [Nat.card_prod,Nat.card_zpowers,ord,Nat.card_eq_fintype_card (α := Fin 3 → Line K),Fintype.card_fun,Fintype.card_fin] at bound
  exact bound

omit [Field K] in
private theorem glued_fixed (a : Perm (Fin 7)) (b : Perm (Line K)) :
    (fixedPoints (glue7 (a,b))).card≤7+(fixedPoints b).card := by
  let left : Fin 7 ↪ (Fin 7 ⊕ Line K) := ⟨Sum.inl,Sum.inl_injective⟩
  let right : Line K ↪ (Fin 7 ⊕ Line K) := ⟨Sum.inr,Sum.inr_injective⟩
  have inc : fixedPoints (glue7 (a,b)) ⊆ univ.map left ∪ (fixedPoints b).map right := by
    rintro (i|i) hi
    · exact mem_union_left _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
    · exact mem_union_right _ (mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,Sum.inr.inj ((mem_filter.mp hi).2)⟩,rfl⟩)
  simpa only [card_map,card_univ,Fintype.card_fin] using (card_le_card inc).trans (card_union_le ..)

private theorem dense_graph {σ : K ≃+* K} (order : orderOf σ=7) (q : ℕ) (pq : 1≤q) (few : (fixedPoints σ.toEquiv).card≤q)
    {p : Perm (Fin 7 ⊕ Line K)} (hp : p∈graph σ) (ne : p≠1) : (fixedPoints p).card≤q+8 := by
  obtain ⟨_,b,k,rfl,tw,rfl⟩ := hp
  by_cases exp : σ^k=1
  · have q : orderOf (finRotate 7)=7 := by
      let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
      exact orderOf_eq_prime (by decide : finRotate 7^7=1) (by decide : finRotate 7≠1)
    have left : (finRotate 7)^k=1 := orderOf_dvd_iff_zpow_eq_one.mp (by simpa only [q,←order] using orderOf_dvd_iff_zpow_eq_one.mpr exp)
    have bn : b≠1 := fun trivial => ne (by rw [left,trivial]; exact map_one _)
    have limit := projective_fixed (exp ▸ tw) bn
    have whole := glued_fixed ((finRotate 7)^k) b; omega
  · have prime : (orderOf σ).Prime := order ▸ (by decide : Nat.Prime 7)
    have inc := fixed_field_of_power prime (Subgroup.zpow_mem_zpowers σ k) exp
    have cap := card_le_card inc
    have limit := twisted_fixed tw
    have whole := glued_fixed ((finRotate 7)^k) b; omega

open Polynomial in
private theorem sparse_field_twist (σ : K ≃+* K) {k : ℕ} (large : 1<k) (power : ∀ x, σ x=x^k) :
    (fixedPoints σ.toEquiv).card≤k := by
    let f : K[X] := X^k-X
    have ne : f≠0 := by
      intro zero
      have eq := congrArg Polynomial.natDegree (sub_eq_zero.mp zero)
      simp only [Polynomial.natDegree_X_pow,Polynomial.natDegree_X] at eq
      omega
    have sub : (fixedPoints σ.toEquiv).val ⊆ f.roots := by
      intro x hx
      apply (Polynomial.mem_roots ne).mpr
      change f.eval x=0
      have eq : σ x=x := (mem_filter.mp hx).2
      simp only [f,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,←power,eq,sub_self]
    exact (Polynomial.card_le_degree_of_subset_roots sub).trans ((Polynomial.natDegree_sub_le ..).trans (by simp only [Polynomial.natDegree_X_pow,Polynomial.natDegree_X]; omega))

private theorem frob_data (s : ℕ) (pos : 0<s) :
    let K := GaloisField 2 (7*s)
    ∃ (σ : K ≃+* K), σ^7=1 ∧ (∀ x : K, σ x=x^(2^s)) := by
  let K := GaloisField 2 (7*s)
  let _ : Fintype K := Fintype.ofFinite _
  let σ := iterateFrobeniusEquiv K 2 s
  have iterate (j : ℕ) (x : K) : (σ^j) x=x^(2^(s*j)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ']; change σ ((σ^j) x)=_; rw [ih]; change (x^(2^(s*j)))^(2^s)=_
      rw [←pow_mul,←pow_add,Nat.mul_succ]
  have card : Fintype.card K=2^(7*s) := by rw [←Nat.card_eq_fintype_card]; exact GaloisField.card 2 (7*s) (by omega)
  refine ⟨σ,RingEquiv.ext (fun x => ?_),fun _ => rfl⟩
  rw [iterate,Nat.mul_comm s 7,←card]; exact FiniteField.pow_card x

private theorem marked_family (σ : K ≃+* K) (ord : orderOf σ=7) (q : ℕ) (pq : 1≤q)
    (few : (fixedPoints σ.toEquiv).card≤q) (roots : ∀ a : K, ∃ r, r*r=a) :
    ∃ w : {a : K // a≠0} → alternatingGroup (Fin 7 ⊕ Line K),
      (∀ a, (w a)^21=1 ∧ (∀ i, (w a).val (.inl i)=.inl (finRotate 7 i)) ∧
        (w a).val (.inr none)=.inr (some 0) ∧ (w a).val (.inr (some 0))=.inr (some a.val) ∧
        (w a).val (.inr (some a.val))=.inr none) ∧
      (∀ a b, IsConj (w a) (w b)) ∧
      (∀ a b, a≠b → (fixedPoints ((w a*w b*(w a)⁻¹*(w b)⁻¹).val)).card≤9) ∧
      ∀ g ∈ Subgroup.closure (Set.range w), g≠1 → (fixedPoints g.val).card≤q+8 := by
  classical
  obtain ⟨f,hf,conjs,hc⟩ := projective_triangles σ (ord ▸ pow_orderOf_eq_one σ) roots
  let r := finRotate 7
  have rk : r^21=1 := by rw [show (21:ℕ)=7*3 by decide,pow_mul,show r^7=1 by decide,one_pow]
  have power (a) : (glue7 (r,f a))^21=1 := by
    rw [←map_pow,show (r,f a)^21=(1 : Perm (Fin 7) × Perm (Line K)) from Prod.ext rk (hf a).2.1,map_one]
  let w (a) : alternatingGroup (Fin 7 ⊕ Line K) := ⟨glue7 (r,f a),extend_odd _ (by decide : Odd 21) (power a)⟩
  have acts (a) : (w a)^21=1 ∧ (∀ i, (w a).val (.inl i)=.inl (finRotate 7 i)) ∧
        (w a).val (.inr none)=.inr (some 0) ∧ (w a).val (.inr (some 0))=.inr (some a.val) ∧
        (w a).val (.inr (some a.val))=.inr none :=
    ⟨Subtype.ext (power a),fun _ => rfl,congrArg Sum.inr (hf a).2.2.1,congrArg Sum.inr (hf a).2.2.2.1,congrArg Sum.inr (hf a).2.2.2.2⟩
  have conjugate (a b) : IsConj (w a) (w b) := by
    obtain ⟨t,even,ht⟩ := conjs a b
    let j := glue7 (1,t)
    have eq : j*(w a).val*j⁻¹=(w b).val := by
      change glue7 (1,t)*glue7 (r,f a)*(glue7 (1,t))⁻¹=glue7 (r,f b)
      rw [←map_inv,←map_mul,←map_mul]; apply congrArg glue7; exact Prod.ext (by simp) ht
    have ej : sign j=1 := by change sign ((1 : Perm (Fin 7)).sumCongr t)=1; rw [sign_sumCongr,map_one,even,one_mul]
    exact isConj_iff.mpr ⟨⟨j,mem_alternatingGroup.mpr ej⟩,Subtype.ext eq⟩
  have lies : Subgroup.closure (Set.range w) ≤ (graph σ).comap (alternatingGroup _).subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,rfl⟩
    exact ⟨σ,f a,1,by simp,(hf a).1,by simp [w,r]⟩
  refine ⟨w,acts,conjugate,fun a b ne => ?_,fun g hg gn => dense_graph ord q pq few (lies hg) (fun e => gn (Subtype.ext e))⟩
  let z := f a*f b*(f a)⁻¹*(f b)⁻¹
  have form : (w a*w b*(w a)⁻¹*(w b)⁻¹).val=glue7 (1,z) := by
    change glue7 _ * glue7 _ * (glue7 _)⁻¹ * (glue7 _)⁻¹=_
    rw [←map_inv,←map_inv,←map_mul,←map_mul,←map_mul]
    apply congrArg glue7; exact Prod.ext (by change r*r*r⁻¹*r⁻¹=1; group) rfl
  rw [form]
  have bound := glued_fixed 1 z
  have cap : (fixedPoints z).card≤2 := hc a b ne
  omega

private noncomputable def relabel (Y : Type*) [Fintype Y] [DecidableEq Y] :
    alternatingGroup Y →* alternatingGroup (Fin (Fintype.card Y)) where
  toFun g := ⟨(Fintype.equivFin Y).permCongr g.val,mem_alternatingGroup.mpr (by
    rw [sign_permCongr]; exact mem_alternatingGroup.mp g.2)⟩
  map_one' := Subtype.ext ((Fintype.equivFin Y).permCongrHom.map_one)
  map_mul' a b := Subtype.ext ((Fintype.equivFin Y).permCongrHom.map_mul a.val b.val)

private theorem fixed_relabel {Y : Type*} [Fintype Y] [DecidableEq Y] (g : alternatingGroup Y) :
    (fixedPoints (relabel Y g).val).card=(fixedPoints g.val).card := by
  let e := Fintype.equivFin Y
  have h : fixedPoints (relabel Y g).val=(fixedPoints g.val).map e.toEmbedding := by
    ext x; obtain ⟨y,rfl⟩ := e.surjective x
    change e.toEmbedding y∈_ ↔ e.toEmbedding y∈_
    rw [mem_map']; simp only [fixedPoints,mem_filter,mem_univ,true_and]
    change e.permCongr g.val (e y)=e y ↔ g.val y=y
    simp
  rw [h,card_map]

/-- In degrees `q^7+8` this gives an entire family of the required size and marked
local form. Every nonidentity word in the generated subgroup fixes at most `q+8`
points. The individual commutators fix at most nine. -/
theorem dense_fork_family (s : ℕ) (pos : 0<s) :
    let q := 2^s
    let n := q^7+8
    ∃ (v : Fin 7 ⊕ Fin 3 ↪ Fin n) (w : BabaiSeressIsolatedCycles.Rest v → alternatingGroup (Fin n)),
      Fintype.card (BabaiSeressIsolatedCycles.Rest v)=n-10 ∧
      (∀ t, (w t)^21=1 ∧ (∀ i, (w t).val (v (.inl i))=v (.inl (finRotate 7 i))) ∧
        (w t).val (v (.inr 0))=v (.inr 1) ∧ (w t).val (v (.inr 1))=t.val ∧ (w t).val t.val=v (.inr 0)) ∧
      (∀ t u, IsConj (w t) (w u)) ∧
      (∀ t u, t≠u → (fixedPoints (w t*w u*(w t)⁻¹*(w u)⁻¹).val).card≤9) ∧
      ∀ g ∈ Subgroup.closure (Set.range w), g≠1 → (fixedPoints g.val).card≤q+8 := by
  classical
  let K := GaloisField 2 (7*s)
  let _ : Fintype K := Fintype.ofFinite _
  let q := 2^s
  let Y := Fin 7 ⊕ Line K
  have qbig : 1<q := Nat.one_lt_pow (by omega) (by decide)
  have card : Fintype.card K=q^7 := by
    rw [←Nat.card_eq_fintype_card]; change Nat.card (GaloisField 2 (7*s))=(2^s)^7
    rw [GaloisField.card 2 (7*s) (by omega),←pow_mul,Nat.mul_comm]
  have gap : q<Fintype.card K := by rw [card]; simpa only [pow_one] using Nat.pow_lt_pow_right qbig (by decide : 1<7)
  obtain ⟨σ,kill,formula⟩ := frob_data s pos
  have few := sparse_field_twist (K := K) σ qbig formula
  have moved : ∃ x : K, σ x≠x := by
    by_contra! same
    have all : fixedPoints σ.toEquiv=univ := filter_true_of_mem (fun x _ => same x)
    rw [all,card_univ] at few; omega
  obtain ⟨x,hx⟩ := moved
  have ord : orderOf σ=7 := by
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact orderOf_eq_prime kill (fun eq => hx (eq ▸ rfl))
  have roots (a : K) : ∃ r, r*r=a := by
    obtain ⟨r,eq⟩ := (frobeniusEquiv K 2).surjective a
    exact ⟨r,by simpa only [frobeniusEquiv_def,pow_two] using eq⟩
  obtain ⟨w,acts,conj,comm,words⟩ := marked_family σ ord q qbig.le few roots
  have count : Fintype.card Y=q^7+8 := by simp [Y,Line,card]; omega
  change ∃ (v : Fin 7 ⊕ Fin 3 ↪ Fin (q^7+8)) (w : BabaiSeressIsolatedCycles.Rest v → alternatingGroup (Fin (q^7+8))), _
  rw [←count]
  let e := Fintype.equivFin Y
  let points : Fin 3 → Line K := ![none,some 0,some 1]
  have pts : Injective points := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [points]
  let v : Fin 7 ⊕ Fin 3 ↪ Fin (Fintype.card Y) :=
    (Embedding.sumMap (Embedding.refl (Fin 7)) (⟨points,pts⟩ : Fin 3 ↪ Line K)).trans e.toEmbedding
  let R := BabaiSeressIsolatedCycles.Rest v
  have repr (t : R) : ∃ a : K, a≠0 ∧ t.val=e (.inr (some a)) := by
    obtain ⟨y,yy⟩ := e.surjective t.val
    have miss (i) (eq : v i=t.val) := t.2 (mem_map.mpr ⟨i,mem_univ _,eq⟩)
    rcases y with i|(_|a)
    · exact (miss (.inl i) yy).elim
    · exact (miss (.inr 0) yy).elim
    · exact ⟨a,fun z => miss (.inr 1) (by subst a; exact yy),yy.symm⟩
  choose idx nz index_eq using repr
  let j (t : R) : {a : K // a≠0} := ⟨idx t,nz t⟩
  let f := relabel Y
  let W (t : R) := f (w (j t))
  have step (t : R) (y : Y) : (W t).val (e y)=e ((w (j t)).val y) := by change e.permCongr _ (e y)=_; simp
  have subset : Subgroup.closure (Set.range W) ≤ (Subgroup.closure (Set.range w)).map f := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨t,rfl⟩; exact ⟨_,Subgroup.subset_closure (Set.mem_range_self (j t)),rfl⟩
  have sameClass (t u : R) : IsConj (W t) (W u) := by
    obtain ⟨c,eq⟩ := isConj_iff.mp (conj (j t) (j u))
    exact isConj_iff.mpr ⟨f c,by simpa only [map_mul,map_inv] using congrArg f eq⟩
  refine ⟨v,W,?_,fun t => ⟨?_,?_,?_,?_,?_⟩,sameClass,?_,?_⟩
  · rw [Fintype.card_subtype_compl (fun a => a∈univ.map v),Fintype.card_coe,card_map,card_univ]; simp
  · change (f (w (j t)))^21=1; rw [←map_pow,(acts _).1,map_one]
  · intro i; exact (step t _).trans (congrArg e ((acts _).2.1 i))
  · exact (step t _).trans (congrArg e (acts _).2.2.1)
  · exact (step t _).trans ((congrArg e (acts _).2.2.2.1).trans (index_eq t).symm)
  · rw [index_eq t]; exact (step t _).trans (congrArg e (acts _).2.2.2.2)
  · intro t u ne
    have diff : j t≠j u := fun eq => ne (Subtype.ext ((index_eq t).trans ((congrArg (fun a => e (.inr (some a))) (congrArg Subtype.val eq)).trans (index_eq u).symm)))
    have limit := comm (j t) (j u) diff
    change (fixedPoints (f _*f _*(f _)⁻¹*(f _)⁻¹).val).card≤9
    rw [←map_inv,←map_inv,←map_mul,←map_mul,←map_mul]; exact (fixed_relabel _).le.trans limit
  · intro g hg ne
    obtain ⟨z,mem,rfl⟩ := subset hg
    exact (fixed_relabel z).le.trans (words z mem (fun eq => ne (eq ▸ map_one f)))

end BabaiSeressProjectiveLine

#print axioms BabaiSeressProjectiveLine.dense_fork_family
