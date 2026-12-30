import BabaiSeressDiscrepancySpan

/-! # Turning short matrix combinations into words on translation regions -/

namespace BabaiSeressTranslationLift

open Equiv Equiv.Perm Finset Function BabaiSeressDiameterTransfer
  BabaiSeressConjugacyProfiles BabaiSeressDiscrepancySpan
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {S : Set (Alt X)}

theorem row_eval {K : Type*} [Field K] {l : ℕ} (a : Fin l → Alt X) (c : Fin l → K)
    (z : Alt X) (same : (∑ i, c i • graph K (a i))=graph K z) (f : X → K) (x : X) :
    (∑ i, c i*f ((a i).val x))=f (z.val x) := by
  let row : ((X × X) → K) →ₗ[K] K :=
    { toFun := fun b => ∑ y, b (x,y)*f y
      map_add' := by intro b d; simp only [Pi.add_apply,add_mul,sum_add_distrib]
      map_smul' := by intro r b; simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum,RingHom.id_apply] }
  have read (q : Alt X) : row (graph K q)=f (q.val x) := by
    change (∑ y, (if q.val x=y then (1:K) else 0)*f y)=_
    simp [ite_mul]
  have eq := congrArg row same
  simpa only [map_sum,map_smul,read,smul_eq_mul] using eq

def actsOn {p l : ℕ} (a : Fin l → Alt X) (B : Finset X) (f : X → ZMod p) (t : Fin l → ZMod p) :=
  ∀ i, ∀ y∈B, (a i).val y∈B ∧ f ((a i).val y)=f y+t i

/-- A single ordered product works on every certified region simultaneously.
On the complement the input permutations may fail to commute. -/
theorem lift_product {p l L : ℕ} [Fact p.Prime] (a : Fin l → Alt X) (c : Fin l → ZMod p)
    (z : Alt X) (cost : ∀ i, Short S L (a i)) (same : (∑ i, c i • graph (ZMod p) (a i))=graph (ZMod p) z) :
    ∃ w, Short S (l*(p*L)) w ∧ ∀ (B : Finset X) (f : X → ZMod p) (t : Fin l → ZMod p),
      actsOn a B f t → ∀ x∈B, w.val x∈B ∧ f (w.val x)=f (z.val x) := by
  classical
  have powers (i : Fin l) (j : ℕ) : Short S (j*L) ((a i)^j) := by
    induction j with
    | zero => intro x; simp
    | succ j ih => simpa only [pow_succ,Nat.succ_mul] using short_mul ih (cost i)
  have product (I : Finset (Fin l)) : ∃ w, Short S (I.card*(p*L)) w ∧
      ∀ (B : Finset X) (f : X → ZMod p) (t : Fin l → ZMod p), actsOn a B f t →
        ∀ x∈B, w.val x∈B ∧ f (w.val x)=f x+∑ i∈I, c i*t i := by
    induction I using Finset.induction_on with
    | empty => exact ⟨1,fun x => by simp,fun B f t _ x hx => by simpa using hx⟩
    | @insert i I hi ih =>
      obtain ⟨w,wc,correct⟩ := ih
      refine ⟨(a i)^(c i).val*w,?_,?_⟩
      · have first := short_mono (Nat.mul_le_mul_right L (c i).val_lt.le) (powers i (c i).val)
        simpa only [card_insert_of_notMem hi,Nat.add_mul,one_mul,Nat.add_comm (I.card*(p*L))]
          using short_mul first wc
      · intro B f t act x hx
        obtain ⟨inside,old⟩ := correct B f t act x hx
        have advance (j : ℕ) : (((a i)^j).val (w.val x))∈B ∧
            f (((a i)^j).val (w.val x))=f (w.val x)+(j : ZMod p)*t i := by
          induction j with
          | zero => simpa using inside
          | succ j ih =>
            obtain ⟨inB,update⟩ := act i _ ih.1
            rw [pow_succ',Subgroup.coe_mul,mul_apply]
            refine ⟨inB,?_⟩
            rw [update,ih.2,Nat.cast_succ,add_mul,one_mul,add_assoc]
        obtain ⟨left,right⟩ := advance (c i).val
        refine ⟨left,?_⟩
        rw [Subgroup.coe_mul,mul_apply,right,old,ZMod.natCast_zmod_val,sum_insert hi]
        abel
  obtain ⟨w,short,localAct⟩ := product univ
  refine ⟨w,by simpa only [card_univ,Fintype.card_fin] using short,?_⟩
  intro B f t act x hx
  obtain ⟨inside,eq⟩ := localAct B f t act x hx
  have coeff : (∑ i, c i)=1 := by simpa using row_eval a c z same (fun _ => 1) x
  have total := row_eval a c z same f x
  have atX (i : Fin l) := (act i x hx).2
  simp only [atX,mul_add,sum_add_distrib,←sum_mul,coeff,one_mul] at total
  exact ⟨inside,eq.trans total⟩

/-- Several coordinates may be required to distinguish points of a region.
Singleton and higher-rank elementary abelian orbits use the same test. -/
def agreesAt {p l : ℕ} (a : Fin l → Alt X) (z : Alt X) (x : X) : Prop :=
  ∃ B : Finset X, x∈B ∧ z.val x∈B ∧ (∀ i, ∀ y∈B, (a i).val y∈B) ∧
    ∀ y∈B, y≠z.val x → ∃ (f : X → ZMod p) (t : Fin l → ZMod p),
      actsOn a B f t ∧ f y≠f (z.val x)

theorem almost_everywhere {p l L : ℕ} [Fact p.Prime] (a : Fin l → Alt X) (c : Fin l → ZMod p)
    (z : Alt X) (cost : ∀ i, Short S L (a i)) (same : (∑ i, c i • graph (ZMod p) (a i))=graph (ZMod p) z) :
    ∃ w, Short S (l*(p*L)) w ∧ (∀ x, agreesAt (p := p) a z x → w.val x=z.val x) ∧
      w.val.support.card≤z.val.support.card+(univ.filter fun x => ¬agreesAt (p := p) a z x).card := by
  classical
  obtain ⟨w,wc,applyCharts⟩ := lift_product a c z cost same
  have agree (x : X) (hx : agreesAt (p := p) a z x) : w.val x=z.val x := by
    obtain ⟨B,inB,_,preserve,sep⟩ := hx
    have inside := (applyCharts B (fun _ => 0) (fun _ => 0)
      (fun i y hy => ⟨preserve i y hy,by simp⟩) x inB).1
    by_contra diff
    obtain ⟨f,t,action,apart⟩ := sep _ inside diff
    exact apart (applyCharts B f t action x inB).2
  refine ⟨w,wc,agree,(card_le_card ?_).trans (card_union_le ..)⟩
  intro x hx
  by_cases good : agreesAt (p := p) a z x
  · exact mem_union_left _ (Perm.mem_support.mpr (fun eq => Perm.mem_support.mp hx ((agree x good).trans eq)))
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,good⟩)

end BabaiSeressTranslationLift

#print axioms BabaiSeressTranslationLift.lift_product
#print axioms BabaiSeressTranslationLift.almost_everywhere
