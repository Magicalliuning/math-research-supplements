import BabaiSeressAnchoredLift

/-! # Lifting across noncommuting translations in characteristic three

In coordinates the allowed maps are `x ↦ x + s + B(s,x)`, where `B` is
alternating and its image is central. Sandwiching by the same map on the
left and the right cancels the two cross terms.
-/

namespace BabaiSeressSandwichLift

open Equiv Equiv.Perm Finset Function BabaiSeressDiameterTransfer BabaiSeressConjugacyProfiles
  BabaiSeressDiscrepancySpan BabaiSeressTranslationLift
open scoped Classical

abbrev K := ZMod 3
abbrev Space (d : ℕ) := Fin d → K
abbrev Form (d : ℕ) := Space d →ₗ[K] Space d →ₗ[K] Space d

def translate {d : ℕ} (B : Form d) (s x : Space d) := x+s+B s x

private theorem sandwich {d : ℕ} (B : Form d) (alt : ∀ s, B s s=0)
    (central : ∀ s t x, B s (B t x)=0) (s t x : Space d) :
    translate B s (translate B t (translate B s x))=translate B (s+t+s) x := by
  have h := alt (s+t)
  simp only [map_add,LinearMap.add_apply,alt,zero_add,add_zero] at h
  have skew : B t s= -(B s t) := by abel_nf at h ⊢; linear_combination (norm := abel) h
  simp only [translate,map_add,LinearMap.add_apply,alt,map_neg,central,neg_zero,add_zero,skew]
  abel

private theorem repeat_step {d : ℕ} (B : Form d) (alt : ∀ s, B s s=0)
    (central : ∀ s t x, B s (B t x)=0) (s x : Space d) (j : ℕ) :
    translate B s (translate B ((j:K) • s) x)=translate B (((j+1:ℕ):K) • s) x := by
  simp only [translate,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    central,alt,smul_zero,Nat.cast_succ,add_smul,one_smul,add_zero]
  abel

private theorem add_term {d : ℕ} (B : Form d) (alt : ∀ s, B s s=0)
    (central : ∀ s t x, B s (B t x)=0) (a : K) (s t x : Space d) :
    translate B ((-a) • s) (translate B t (translate B ((-a) • s) x))=translate B (a • s+t) x := by
  rw [sandwich B alt central]
  have zeroThree : (3 : K)=0 := ZMod.natCast_self 3
  have inThree : -a + -a=a := by linear_combination -a * zeroThree
  rw [add_right_comm,←add_smul,inThree]

variable {X : Type*} [Fintype X] [DecidableEq X] {S : Set (Alt X)}

def model {d l : ℕ} (a : Fin l → Alt X) (U : Finset X) (f : X → Space d)
    (B : Form d) (t : Fin l → Space d) :=
  ∀ i, ∀ x∈U, (a i).val x∈U ∧ f ((a i).val x)=translate B (t i) (f x)

/-- All regions and coordinate maps share the same physical word, including
regions on which the individual permutations do not commute. -/
theorem sandwich_product {l L : ℕ} (a : Fin l → Alt X) (c : Fin l → K) (z : Alt X)
    (cost : ∀ i, Short S L (a i)) (same : (∑ i, c i • graph K (a i))=graph K z) :
    ∃ w, Short S (l*(4*L)) w ∧ ∀ (d : ℕ) (U : Finset X) (f : X → Space d)
      (B : Form d) (t : Fin l → Space d), (∀ s, B s s=0) → (∀ s v y, B s (B v y)=0) →
      model a U f B t → ∀ x∈U, w.val x∈U ∧ f (w.val x)=f (z.val x) := by
  classical
  have powers (i : Fin l) (j : ℕ) : Short S (j*L) ((a i)^j) := by
    induction j with
    | zero => intro x; simp
    | succ j ih => simpa only [pow_succ,Nat.succ_mul] using short_mul ih (cost i)
  have build (I : Finset (Fin l)) : ∃ w, Short S (I.card*(4*L)) w ∧
      ∀ (d : ℕ) (U : Finset X) (f : X → Space d) (B : Form d) (t : Fin l → Space d),
        (∀ s, B s s=0) → (∀ s v y, B s (B v y)=0) → model a U f B t →
        ∀ x∈U, w.val x∈U ∧ f (w.val x)=translate B (∑ i∈I, c i • t i) (f x) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨1,fun x => by simp,fun _ U f B t _ _ _ x hx => by simpa [translate] using hx⟩
    | @insert i I hi ih =>
      obtain ⟨w,wc,real⟩ := ih
      let s := (a i)^(-c i).val
      have sl : Short S (2*L) s := short_mono
        (Nat.mul_le_mul_right L (by have := (-c i).val_lt; omega)) (powers i _)
      refine ⟨s*w*s,short_mono ?_ (short_mul (short_mul sl wc) sl),?_⟩
      · rw [card_insert_of_notMem hi,Nat.add_mul,one_mul]; omega
      · intro d U f B t alt central motion x hx
        have advance (j : ℕ) (y : X) (hy : y∈U) : ((a i)^j).val y∈U ∧
            f (((a i)^j).val y)=translate B ((j:K) • t i) (f y) := by
          induction j with
          | zero => simpa [translate] using hy
          | succ j ih =>
            obtain ⟨inside,step⟩ := motion i _ ih.1
            rw [pow_succ',Subgroup.coe_mul,mul_apply]
            exact ⟨inside,step.trans ((congrArg (translate B (t i)) ih.2).trans (repeat_step B alt central ..))⟩
        have follow (y : X) (hy : y∈U) : s.val y∈U ∧ f (s.val y)=translate B ((-c i) • t i) (f y) := by
          simpa only [s,ZMod.natCast_zmod_val] using advance (-c i).val y hy
        obtain ⟨in1,first⟩ := follow x hx
        obtain ⟨in2,middle⟩ := real d U f B t alt central motion _ in1
        obtain ⟨in3,last⟩ := follow _ in2
        refine ⟨in3,?_⟩
        simp only [Subgroup.coe_mul,mul_apply,last,middle,first,add_term B alt central,sum_insert hi]
  obtain ⟨w,wc,work⟩ := build univ
  refine ⟨w,by simpa using wc,?_⟩
  intro d U f B t alt central motion x hx
  obtain ⟨inside,acts⟩ := work d U f B t alt central motion x hx
  have coeff : (∑ i, c i)=1 := by simpa using row_eval a c z same (fun _ => 1) x
  have expected : (∑ i, c i • f ((a i).val x))=f (z.val x) := by
    funext j
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using row_eval a c z same (fun y => f y j) x
  have atX (i : Fin l) := (motion i x hx).2
  simp only [atX,translate,smul_add,sum_add_distrib,←sum_smul,coeff,one_smul] at expected
  refine ⟨inside,acts.trans ?_⟩
  simpa only [translate,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply] using expected

/-- Each other point of the region can use its own coordinate system. -/
def resolvesAt {l : ℕ} (a : Fin l → Alt X) (z : Alt X) (x : X) : Prop :=
  ∃ U : Finset X, x∈U ∧ z.val x∈U ∧ (∀ i, ∀ y∈U, (a i).val y∈U) ∧
    ∀ y∈U, y≠z.val x → ∃ (d : ℕ) (f : X → Space d) (B : Form d) (t : Fin l → Space d),
      (∀ s, B s s=0) ∧ (∀ s v q, B s (B v q)=0) ∧ model a U f B t ∧ f y≠f (z.val x)

theorem resolves_of_translation {l : ℕ} {a : Fin l → Alt X} {z : Alt X} {x : X}
    (test : agreesAt (p := 3) a z x) : resolvesAt a z x := by
  obtain ⟨U,hx,hz,inU,sep⟩ := test
  refine ⟨U,hx,hz,inU,fun y hy diff => ?_⟩
  obtain ⟨f,t,chart,ne⟩ := sep y hy diff
  refine ⟨1,fun q _ => f q,0,fun i _ => t i,by simp,by simp,?_,?_⟩
  · intro i q hq
    exact ⟨inU i q hq,funext (fun j => by simpa [translate] using (chart i q hq).2)⟩
  · exact fun eq => ne (congrFun eq (0 : Fin 1))

theorem agreement_word {l L : ℕ} (a : Fin l → Alt X) (c : Fin l → K) (z : Alt X)
    (cost : ∀ i, Short S L (a i)) (same : (∑ i, c i • graph K (a i))=graph K z) :
    ∃ w, Short S (l*(4*L)) w ∧ ∀ x, resolvesAt a z x → w.val x=z.val x := by
  obtain ⟨w,wc,charts⟩ := sandwich_product a c z cost same
  refine ⟨w,wc,fun x test => ?_⟩
  obtain ⟨U,hx,_,inU,sep⟩ := test
  have trivialChart : model a U (fun _ => (0 : Space 1)) 0 (fun _ => 0) :=
    fun i y hy => ⟨inU i y hy,by simp [translate]⟩
  have inside := (charts 1 U _ _ _ (by simp) (by simp) trivialChart x hx).1
  by_contra ne
  obtain ⟨d,f,B,t,alt,central,chart,diff⟩ := sep _ inside ne
  exact diff (charts d U f B t alt central chart x hx).2

/-- For every generating set the same physical word keeps the whole triple
and fixes all certified points outside it. Only failures outside the triple
enter the numerical diameter criterion. -/
theorem anchored_diameter : ∃ C : ℕ, ∀ n : ℕ, 500≤n →
    ∀ S : Set (Alt (Fin n)), Subgroup.closure S=⊤ → ∀ v : Fin 5 ↪ Fin n,
    ∃ (l : ℕ) (a : Fin l → Alt (Fin n)) (z w : Alt (Fin n)), l≤n^2 ∧
      (∀ i, Short S (7*n^8) (a i)) ∧ z.val.support={v 0,v 1,v 2} ∧
      w≠1 ∧ Short S (n^11) w ∧
      (∀ x∈z.val.support, w.val x=z.val x) ∧
      (∀ x, resolvesAt a z x → w.val x=z.val x) ∧
      w.val.support.card≤3+(univ.filter fun x => x∉z.val.support ∧ ¬resolvesAt a z x).card ∧
      ((BabaiSeressConjectures.cayleyGraph S).diam≤n^C ∨
        n<4*(3+(univ.filter fun x => x∉z.val.support ∧ ¬resolvesAt a z x).card)) := by
  classical
  obtain ⟨C,finish⟩ := BabaiSeressBlockDiameter.uniform_seed_diameter.{0} 11
  refine ⟨C,fun n large S gen v => ?_⟩
  obtain ⟨_,family⟩ := BabaiSeressAnchoredLift.diameter_or_failed_lifts
  obtain ⟨d,u,dc,_,support,l,lc,h,c,hc,pins,mat,_⟩ := family n large S gen v
  let a (i : Fin l) := errorWord d (d^4) (h i)
  let z := errorWord d (d^4) u
  have cost (i : Fin l) : Short S (7*n^8) (a i) := by
    have grow := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 6≤8)
    have dp : Short S ((n^6+n^6)+(n^6+n^6)) (d^4) := by
      rw [show 4=2+2 by decide,pow_add,sq]
      exact short_mul (short_mul dc dc) (short_mul dc dc)
    exact short_mono (by omega) (short_mul (short_inv dp) (short_mul (short_mul (hc i) dc) (short_inv (hc i))))
  obtain ⟨w,wc,works⟩ := agreement_word a c z cost mat
  have size : z.val.support.card=3 := by change (errorWord d (d^4) u).val.support.card=3; rw [support]; simp [v.injective.eq_iff]
  have cube : z.val^3=1 := (card_support_eq_three_iff.mp size).orderOf ▸ pow_orderOf_eq_one z.val
  have triple (x : Fin n) (hx : x∈z.val.support) : w.val x=z.val x :=
    works _ (resolves_of_translation (BabaiSeressAnchoredLift.on_triple a z x cube hx pins))
  have moved : v 0∈z.val.support := by change v 0∈(errorWord d (d^4) u).val.support; simp [support]
  have ne : w≠1 := fun eq => mem_support.mp moved ((triple _ moved).symm.trans (eq ▸ rfl))
  have length : Short S (n^11) w := by
    apply short_mono _ wc
    calc
      _ ≤ n^2*(4*(7*n^8)) := Nat.mul_le_mul_right _ lc
      _ = 28*n^10 := by ring
      _ ≤ n*n^10 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  let bad := univ.filter fun x => x∉z.val.support ∧ ¬resolvesAt a z x
  have sparse : w.val.support.card≤3+bad.card := by
    rw [←size]
    apply (card_le_card ?_).trans (card_union_le z.val.support bad)
    intro x hx
    by_cases hz : x∈z.val.support
    · exact mem_union_left _ hz
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hz,fun ok =>
        mem_support.mp hx ((works x ok).trans (notMem_support.mp hz))⟩)
  refine ⟨l,a,z,w,lc,cost,support,ne,length,triple,works,sparse,?_⟩
  by_cases small : 4*(3+bad.card)≤n
  · left
    simpa using finish (Fin n) S gen (by simp; omega) w ne (by simpa using length)
      (Or.inl (by simpa using (Nat.mul_le_mul_left 4 sparse).trans small))
  · exact Or.inr (Nat.lt_of_not_ge small)

end BabaiSeressSandwichLift

#print axioms BabaiSeressSandwichLift.sandwich_product
#print axioms BabaiSeressSandwichLift.anchored_diameter
