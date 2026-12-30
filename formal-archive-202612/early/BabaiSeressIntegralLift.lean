import BabaiSeressResidueLift

/-! # Realizing integral matrix coefficients on simultaneous cyclic coordinates -/

namespace BabaiSeressIntegralLift

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressConjugacyProfiles
  BabaiSeressTupleDiscrepancies BabaiSeressResidueLift BabaiSeressTranslationLift
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {S : Set (Alt X)}

private theorem integer_power {G : Type*} [Group G] {T : Set G} {L : ℕ}
    (a : G) (cost : Short T L a) (j : ℤ) : Short T (j.natAbs*L) (a^j) := by
  have natPower (e : ℕ) : Short T (e*L) (a^e) := by
    induction e with
    | zero => intro x; simp
    | succ e ih => simpa only [pow_succ,Nat.succ_mul] using short_mul ih cost
  cases j with
  | ofNat e => simpa [Int.natAbs] using natPower e
  | negSucc e => simpa [Int.natAbs,zpow_negSucc] using short_inv (natPower (e+1))

/-- Coefficient size is measured before reducing into any coordinate ring.
The resulting physical word is independent of the modulus. -/
theorem integral_word {l L : ℕ} (a : Fin l → Alt X) (c : Fin l → ℤ) (z : Alt X)
    (cost : ∀ i, Short S L (a i))
    (mat : (∑ i, c i • tupleGraph ℤ 1 (a i))=tupleGraph ℤ 1 z) :
    ∃ w, Short S ((∑ i, (c i).natAbs)*L) w ∧
      ∀ (p : ℕ) [NeZero p], ∀ x, agreesAt (p := p) a z x → w.val x=z.val x := by
  classical
  have build (I : Finset (Fin l)) : ∃ w, Short S ((∑ i∈I, (c i).natAbs)*L) w ∧
      ∀ (p : ℕ) (B : Finset X) (f : X → ZMod p) (t : Fin l → ZMod p), actsOn a B f t →
        ∀ x∈B, w.val x∈B ∧ f (w.val x)=f x+∑ i∈I, (c i : ZMod p)*t i := by
    induction I using Finset.induction_on with
    | empty => exact ⟨1,fun x => by simp,fun _ _ _ _ _ x hx => by simpa using hx⟩
    | @insert i I hi ih =>
      obtain ⟨w,wc,work⟩ := ih
      refine ⟨(a i)^(c i)*w,?_,?_⟩
      · simpa only [sum_insert hi,Nat.add_mul] using short_mul (integer_power (a i) (cost i) (c i)) wc
      · intro p B f t action x hx
        obtain ⟨inside,old⟩ := work p B f t action x hx
        have advance (g : Alt X) (s : ZMod p)
            (step : ∀ y∈B, g.val y∈B ∧ f (g.val y)=f y+s) (e : ℕ) :
            (g^e).val (w.val x)∈B ∧ f ((g^e).val (w.val x))=f (w.val x)+(e : ZMod p)*s := by
          induction e with
          | zero => simpa using inside
          | succ e ih =>
            obtain ⟨inB,eq⟩ := step _ ih.1
            rw [pow_succ',Subgroup.coe_mul,mul_apply]
            exact ⟨inB,by rw [eq,ih.2,Nat.cast_succ,add_mul,one_mul,add_assoc]⟩
        have inverse (y : X) (hy : y∈B) : ((a i)⁻¹).val y∈B ∧ f (((a i)⁻¹).val y)=f y+ -(t i) := by
          let lift : B → B := fun v => ⟨(a i).val v.val,(action i _ v.property).1⟩
          have inj : Function.Injective lift := fun v q eq =>
            Subtype.ext ((a i).val.injective (congrArg Subtype.val eq))
          obtain ⟨v,hv⟩ := Finite.surjective_of_injective inj (⟨y,hy⟩ : B)
          have eq : (a i).val v.val=y := congrArg Subtype.val hv
          have back : (a i).val.symm y=v.val := (a i).val.symm_apply_eq.mpr eq.symm
          change (a i).val.symm y∈B ∧ f ((a i).val.symm y)=_
          rw [back]
          exact ⟨v.property,by rw [←eq,(action i _ v.property).2]; abel⟩
        have act (j : ℤ) : ((a i)^j).val (w.val x)∈B ∧
            f (((a i)^j).val (w.val x))=f (w.val x)+(j : ZMod p)*t i := by
          cases j with
          | ofNat e => simpa using advance (a i) (t i) (action i) e
          | negSucc e =>
            simpa only [zpow_negSucc,inv_pow,Int.cast_negSucc,Nat.cast_succ,mul_neg,neg_mul]
              using advance (a i)⁻¹ (-(t i)) inverse (e+1)
        obtain ⟨hit,eq⟩ := act (c i)
        exact ⟨hit,by rw [Subgroup.coe_mul,mul_apply,eq,old,sum_insert hi]; abel⟩
  obtain ⟨w,wc,work⟩ := build univ
  refine ⟨w,wc,?_⟩
  intro p inst x test
  have expected (f : X → ZMod p) : (∑ i, (c i : ZMod p)*f ((a i).val x))=f (z.val x) := by
    have eq := congrArg (Int.castRingHom (ZMod p)) (read_row a c z mat (fun y => ((f y).val : ℤ)) x)
    simpa only [map_sum,map_mul,Int.coe_castRingHom,Int.cast_natCast,ZMod.natCast_zmod_val] using eq
  have mass : (∑ i, (c i : ZMod p))=1 := by simpa using expected (fun _ => 1)
  obtain ⟨B,hx,_,preserve,sep⟩ := test
  have inside := (work p B (fun _ => 0) (fun _ => 0) (fun i y hy => ⟨preserve i y hy,by simp⟩) x hx).1
  by_contra diff
  obtain ⟨f,t,chart,apart⟩ := sep _ inside diff
  apply apart
  have atX (i : Fin l) := (chart i x hx).2
  have eq := expected f
  simp only [atX,mul_add,sum_add_distrib,←sum_mul,mass,one_mul] at eq
  exact (work p B f t chart x hx).2.trans eq

end BabaiSeressIntegralLift

#print axioms BabaiSeressIntegralLift.integral_word
