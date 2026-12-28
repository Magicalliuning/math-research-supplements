import BabaiSeressPairEscape

/-!
# 两点分块上的近似商作用

短词只记录块标号上的近似置换，可以在每块内任意翻转。若实际短词多于
近似标号，则取一对标号相同的词。对其差估计跳出自身块的点数，再用原生成集
中一个与此差不交换的字母检测小支撑。
-/

namespace BabaiSeressBlockProjection

open Equiv Equiv.Perm Finset Function BabaiSeressDiameterTransfer BabaiSeressPairEscape
open scoped Classical

variable {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]

abbrev Points (K : Type*) := K × ZMod 2

def projectionErrors (u : Perm (Points K)) (a : Perm K) : Finset (Points K) :=
  univ.filter fun x => (u x).1≠a x.1

theorem ambient_other_letter {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (room : 4≤Fintype.card X) (p : Perm X) (ne : p≠1) :
    ∃ r ∈ S, ¬Commute p (r : Perm X) := by
  classical
  by_contra! base
  have all (r : alternatingGroup X) : Commute p (r : Perm X) := by
    have hr : r∈Subgroup.closure S := gen ▸ Subgroup.mem_top r
    induction hr using Subgroup.closure_induction with
    | mem z hz => exact base z hz
    | one => exact Commute.one_right _
    | mul x y _ _ hx hy => exact hx.mul_right hy
    | inv x _ h => exact h.inv_right
  obtain ⟨x,hx⟩ : ∃ x, p x≠x := by
    by_contra! same
    exact ne (Equiv.ext same)
  have small : ({x,p x} : Finset X).card < (univ : Finset X).card := by
    rw [card_pair hx.symm,card_univ]
    omega
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card small
  simp only [mem_insert,mem_singleton,not_or] at hy
  let pair (a b : X) (different : a≠b) : Fin 2 ↪ X := ⟨![a,b],by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | exact (different eq).elim | exact (different eq.symm).elim⟩
  obtain ⟨g,hg⟩ := BabaiSeressMatchingAverage.tuple_transporter (by simpa using room)
    (pair x (p x) hx.symm) (pair x y (Ne.symm hy.1))
  have gx : (g : Perm X) x=x := DFunLike.congr_fun hg 0
  have gpx : (g : Perm X) (p x)=y := DFunLike.congr_fun hg 1
  have co := congrArg (fun u : Perm X => u x) (all g).eq
  change p ((g : Perm X) x)=(g : Perm X) (p x) at co
  exact hy.2 (by simpa only [gx,gpx] using co.symm)

theorem other_letter {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (room : 4≤Fintype.card X) (w : alternatingGroup X) (ne : w≠1) :
    ∃ r ∈ S, ¬Commute w r := by
  obtain ⟨r,rs,esc⟩ := ambient_other_letter gen room (w : Perm X) (fun e => ne (Subtype.ext e))
  exact ⟨r,rs,fun co => esc (congrArg Subtype.val co.eq)⟩

private theorem relative (u v : Perm (Points K)) (a : Perm K) :
    (projectionErrors (u⁻¹*v) 1).card ≤ (projectionErrors u a).card+(projectionErrors v a).card := by
  let w := u⁻¹*v
  let A := projectionErrors u a
  let B := projectionErrors v a
  have inc : projectionErrors w 1 ⊆ A.map w.symm.toEmbedding ∪ B := by
    intro x hx
    by_contra miss
    have l : (u (w x)).1=a (w x).1 := by
      by_contra bad
      exact miss (mem_union_left _ (mem_map.mpr
        ⟨w x,mem_filter.mpr ⟨mem_univ _,bad⟩,w.symm_apply_apply _⟩))
    have r : (v x).1=a x.1 := by
      by_contra bad
      exact miss (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,bad⟩))
    have same : u (w x)=v x := u.apply_symm_apply _
    exact (mem_filter.mp hx).2 (a.injective (l.symm.trans ((congrArg Prod.fst same).trans r)))
  have bound := (card_le_card inc).trans (card_union_le ..)
  simpa only [card_map] using bound

theorem fiber_errors (p : Perm (Points K)) :
    errors p (mate K) ⊆ projectionErrors p 1 := by
  intro x hx
  obtain ⟨n1,n2⟩ := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _,fun first => ?_⟩
  have alternatives : ∀ i j : ZMod 2, i=j ∨ i=j+1 := by decide
  rcases alternatives (p x).2 x.2 with eq|eq
  · exact n1 (Prod.ext first eq)
  · exact n2 (Prod.ext first eq)

theorem generator_defect (p : Perm (Points K)) (a : Perm K) :
    (differs (mate K*p) (p*mate K)).card≤2*(projectionErrors p a).card := by
  let t := mate K
  let A := projectionErrors p a
  have inc : differs (t*p) (p*t) ⊆ A ∪ A.map t.symm.toEmbedding := by
    intro x hx
    by_contra miss
    have first : (p x).1=a x.1 := by
      by_contra bad
      exact miss (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,bad⟩))
    have second : (p (t x)).1=a x.1 := by
      by_contra bad
      exact miss (mem_union_right _ (mem_map.mpr
        ⟨t x,mem_filter.mpr ⟨mem_univ _,bad⟩,t.symm_apply_apply _⟩))
    have eq := first.trans second.symm
    have nd : p x≠p (t x) := p.injective.ne (fun h => (by
      have e := congrArg Prod.snd h
      change x.2=x.2+1 at e
      exact (by decide : ∀ i : ZMod 2, i≠i+1) x.2 e))
    have sb : (p (t x)).2≠(p x).2 := fun h => nd (Prod.ext eq h.symm)
    have bit : ∀ i j : ZMod 2, i≠j → i=j+1 := by decide
    exact (mem_filter.mp hx).2 (Prod.ext eq (bit _ _ sb).symm)
  simpa only [card_map,two_mul] using (card_le_card inc).trans (card_union_le ..)

theorem positive_error {S : Set (alternatingGroup (Points K))} (gen : Subgroup.closure S=⊤)
    (room : 4≤Fintype.card (Points K)) {A : ℕ}
    (letters : ∀ r ∈ S, ∃ a : Perm K, (projectionErrors (r : Perm (Points K)) a).card≤A) :
    0<A := by
  have hcard : 0<Fintype.card (Points K) := by omega
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hcard
  have ne : mate K≠1 := by
    intro eq
    have h := congrArg (fun u : Perm (Points K) => (u x).2) eq
    exact (by decide : ∀ i : ZMod 2, i+1≠i) x.2 h
  obtain ⟨r,rs,esc⟩ := ambient_other_letter gen room _ ne
  obtain ⟨a,ha⟩ := letters r rs
  have defect := generator_defect (r : Perm (Points K)) a
  by_contra! small
  apply esc
  apply Equiv.ext
  intro y
  by_contra bad
  have hy : y∈differs (mate K*(r : Perm (Points K))) ((r : Perm (Points K))*mate K) :=
    mem_filter.mpr ⟨mem_univ _,bad⟩
  have nonempty := card_pos.mpr ⟨y,hy⟩
  omega

/-- A collision is measured only after projection to the base; no approximation
is required for the separate flip choices on the fibers. -/
theorem seed_of_large_family {I : Type*} [Fintype I] {S : Set (alternatingGroup (Points K))}
    (gen : Subgroup.closure S=⊤) (room : 4≤Fintype.card (Points K))
    {L E A : ℕ} (model : I → Perm K) (U : Finset (alternatingGroup (Points K)))
    (large : Fintype.card I<U.card)
    (fit : ∀ w ∈ U, Short S L w ∧ ∃ i, (projectionErrors (w : Perm (Points K)) (model i)).card≤E)
    (letters : ∀ r ∈ S, ∃ a : Perm K, (projectionErrors (r : Perm (Points K)) a).card≤A)
    (small : 32*E+16*A≤Fintype.card (Points K)) :
    ∃ z : alternatingGroup (Points K), z≠1 ∧ Short S (4*L+2) z ∧
      (4*(z : Perm (Points K)).support.card≤Fintype.card (Points K) ∨
       z*z=1 ∧ 16*(z : Perm (Points K)).support.card+Fintype.card (Points K)≤16*Fintype.card (Points K)) := by
  classical
  choose f hf using fun w : U => (fit w.val w.2).2
  obtain ⟨u,v,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using large)
  let w := u.val⁻¹*v.val
  have wc : Short S (2*L) w := by
    simpa only [two_mul] using short_mul (short_inv (fit u.val u.2).1) (fit v.val v.2).1
  have wn : w≠1 := fun e => ne (Subtype.ext (inv_mul_eq_one.mp e))
  obtain ⟨r,rs,esc⟩ := other_letter gen room w wn
  obtain ⟨a,ra⟩ := letters r rs
  have ev := hf v
  rw [← eq] at ev
  have rel := relative (u.val : Perm (Points K)) (v.val : Perm (Points K)) (model (f u))
  have error := (card_le_card (fiber_errors (w : Perm (Points K)))).trans rel
  have gerr := generator_defect (r : Perm (Points K)) a
  have square : mate K*mate K=1 := by
    ext ⟨x,i⟩
    · rfl
    · exact (by decide : ∀ j : ZMod 2, j+1+1=j) i
  rcases quarter_or_dense w r wc (short_generator rs) esc (mate K) square (by
    have eu := hf u
    omega) with ⟨z,nz,zc,supp⟩|⟨nz,zz,fix⟩
  · exact ⟨z,nz,short_mono (by omega) zc,Or.inl supp⟩
  · exact ⟨w,nz,short_mono (by omega) wc,Or.inr ⟨zz,fix⟩⟩

theorem product_bound (u v : Perm (Points K)) (a b : Perm K) :
    (projectionErrors (u*v) (a*b)).card ≤ (projectionErrors u a).card+(projectionErrors v b).card := by
  let A := projectionErrors u a
  let B := projectionErrors v b
  have sub : projectionErrors (u*v) (a*b) ⊆ A.map v.symm.toEmbedding ∪ B := by
    intro x hx
    by_contra miss
    have h1 : (u (v x)).1=a (v x).1 := by
      by_contra bad
      exact miss (mem_union_left _ (mem_map.mpr ⟨v x,mem_filter.mpr ⟨mem_univ _,bad⟩,
        v.symm_apply_apply _⟩))
    have h2 : (v x).1=b x.1 := by
      by_contra bad
      exact miss (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,bad⟩))
    exact (mem_filter.mp hx).2 (h1.trans (congrArg a h2))
  simpa only [card_map] using (card_le_card sub).trans (card_union_le ..)

theorem inverse_bound (u : Perm (Points K)) (a : Perm K) :
    (projectionErrors u⁻¹ a⁻¹).card≤(projectionErrors u a).card := by
  have sub : projectionErrors u⁻¹ a⁻¹ ⊆ (projectionErrors u a).map u.toEmbedding := by
    intro x hx
    refine mem_map.mpr ⟨u.symm x,mem_filter.mpr ⟨mem_univ _,fun e => ?_⟩,u.apply_symm_apply _⟩
    rw [u.apply_symm_apply] at e
    exact (mem_filter.mp hx).2 ((a.eq_symm_apply).mpr e.symm)
  simpa only [card_map] using card_le_card sub

/-- Membership uses signed original letters. Projection errors accumulate
once per letter, regardless of how the representative flips its pairs. -/
theorem word_fit {S : Set (alternatingGroup (Points K))} (M : Subgroup (Perm K)) {A : ℕ}
    (fit : ∀ r ∈ S, ∃ a : M, (projectionErrors (r : Perm (Points K)) a.val).card≤A)
    (l : List (alternatingGroup (Points K))) (signed : ∀ s ∈ l, s∈S ∨ s⁻¹∈S) :
    Short S l.length l.prod ∧ ∃ b : M, (projectionErrors (l.prod : Perm (Points K)) b.val).card≤l.length*A := by
  induction l with
  | nil => exact ⟨fun x => by simp,1,by simp [projectionErrors]⟩
  | cons s l ih =>
    have letter : Short S 1 s ∧ ∃ a : M, (projectionErrors (s : Perm (Points K)) a.val).card≤A := by
      rcases signed s (List.mem_cons_self) with yes|back
      · exact ⟨short_generator yes,fit s yes⟩
      · obtain ⟨a,ha⟩ := fit _ back
        refine ⟨by simpa using short_inv (short_generator back),a⁻¹,?_⟩
        have inv := (inverse_bound ((s⁻¹ : alternatingGroup (Points K)) : Perm (Points K)) a.val).trans ha
        simpa only [Subgroup.coe_inv,inv_inv] using inv
    obtain ⟨sc,a,ac⟩ := letter
    obtain ⟨lc,b,bc⟩ := ih (fun z hz => signed z (List.mem_cons_of_mem _ hz))
    refine ⟨by simpa only [List.length_cons,List.prod_cons,Nat.add_comm] using short_mul sc lc,a*b,?_⟩
    have pb := (product_bound (s : Perm (Points K)) (l.prod : Perm (Points K)) a.val b.val).trans
      (Nat.add_le_add ac bc)
    simpa only [List.length_cons,List.prod_cons,Subgroup.coe_mul,Nat.add_mul,one_mul,Nat.add_comm] using pb

/-- The finite word ball is defined in the same original generators that
are charged in the conclusion. -/
noncomputable def ball {Y : Type*} [Group Y] [Fintype Y] (S : Set Y) (R : ℕ) : Finset Y :=
  univ.filter fun g => ∃ l : List Y, (∀ s ∈ l, s∈S ∨ s⁻¹∈S) ∧ l.prod=g ∧ l.length≤R

theorem seed_of_ball {S : Set (alternatingGroup (Points K))}
    (gen : Subgroup.closure S=⊤) (room : 4≤Fintype.card (Points K))
    (M : Subgroup (Perm K)) {A R : ℕ} (large : Fintype.card M < (ball S R).card)
    (letters : ∀ r ∈ S, ∃ a : M, (projectionErrors (r : Perm (Points K)) a.val).card≤A)
    (budget : (32*R+16)*A≤Fintype.card (Points K)) :
    ∃ z : alternatingGroup (Points K), z≠1 ∧ Short S (4*R+2) z ∧
      (4*(z : Perm (Points K)).support.card≤Fintype.card (Points K) ∨
       z*z=1 ∧ 16*(z : Perm (Points K)).support.card+Fintype.card (Points K)≤16*Fintype.card (Points K)) := by
  apply seed_of_large_family gen room (L := R) (E := R*A) (A := A) Subtype.val (ball S R) large
  · intro w hw
    obtain ⟨l,signed,rfl,le⟩ := (mem_filter.mp hw).2
    obtain ⟨c,b,err⟩ := word_fit M letters l signed
    exact ⟨short_mono le c,b,err.trans (Nat.mul_le_mul_right A le)⟩
  · intro s hs
    obtain ⟨a,ha⟩ := letters s hs
    exact ⟨a.val,ha⟩
  · simpa only [Nat.add_mul,Nat.mul_assoc] using budget

end BabaiSeressBlockProjection

#print axioms BabaiSeressBlockProjection.generator_defect
#print axioms BabaiSeressBlockProjection.seed_of_large_family
#print axioms BabaiSeressBlockProjection.seed_of_ball
