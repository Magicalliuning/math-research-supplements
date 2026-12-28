import BabaiSeressSevenPeriod
import BabaiSeressFixedLetter

/-! # 同一个短词兼有指定越界与非平凡的 255 次幂 -/

namespace BabaiSeressPrimeBlocks

open Equiv Equiv.Perm Finset Function BabaiSeressDiameterTransfer BabaiSeressFixedLetter
  BabaiSeressSevenPeriod BabaiSeressIsolatedCycles BabaiSeressExactMarker
  BabaiSeressUnorientedPower BabaiSeressMatchingAverage BabaiSeressBrokenEdges
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- For any fixed nonidentity letter one word has both certificates. In the
support inequality the comparison permutation `h` is completely independent
of the specified letter. -/
theorem marked_seven_crossing {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (s : alternatingGroup X) (sn : s≠1) (room : 13≤Fintype.card X) :
    ∃ g : alternatingGroup X, Short S (Fintype.card X^12) g ∧ Odd (orderOf g) ∧
      Crossing (g^4).val (s*g*s⁻¹).val ∧ 7∣orderOf g ∧ g^255≠1 ∧
      Short S (255*Fintype.card X^12) (g^255) ∧ ∀ h : Perm X, (g^255).val.support.card ≤
        5*(breaks (g.val^4) (h*g.val*h⁻¹)).card+2*(h^2).support.card := by
  classical
  obtain ⟨v,inside,out⟩ := choose_pins s.val (fun h => sn (Subtype.ext h)) (by omega)
  have card : Fintype.card (Rest v)=Fintype.card X-4 := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ univ.map v),Fintype.card_coe,card_map,card_univ,Fintype.card_fin]
  obtain ⟨j⟩ := Embedding.nonempty_of_card_le (show Fintype.card (Fin 7)≤Fintype.card (Rest v) by simp only [card,Fintype.card_fin]; omega)
  let P := Fin 4 ⊕ Fin 7
  let pin : P ↪ X := (Embedding.sumMap (Embedding.refl (Fin 4)) j).trans (splitPins v).toEmbedding
  let a := BabaiSeressUnorientedPower.rotation.sumCongr (finRotate 7)
  have sz : Fintype.card P=11 := by simp [P]
  obtain ⟨u,hu⟩ := tuple_transporter (by rw [sz]; omega) pin (a.toEmbedding.trans pin)
  obtain ⟨b,bc,eq⟩ := short_transporter gen pin u
  have bc' : Short S (Fintype.card X^11) b := short_mono (by rw [Fintype.card_embedding_eq,sz]; exact Nat.descFactorial_le_pow ..) bc
  have acts (i : P) : b.val (pin i)=pin (a i) := DFunLike.congr_fun (eq.trans hu) i
  have rot7 : orderOf (finRotate 7)=7 := by
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact orderOf_eq_prime (by decide : finRotate 7^7=1) (by decide : finRotate 7≠1)
  let v₇ := j.trans (Embedding.subtype _)
  have seven : 7∣orderOf b := rot7 ▸ BabaiSeressMarkedSquare.order_dvd_of_pins v₇ b (finRotate 7) (fun i => acts (.inr i))
  obtain ⟨e,_,_,three,_,odd,divides,cost⟩ := odd_power_of_short_word bc' (by omega) seven
  have gc : Short S (Fintype.card X^12) (b^e) := by simpa only [show (12:ℕ)=11+1 by decide,pow_succ'] using cost
  let r := BabaiSeressUnorientedPower.rotation
  have pp (k : ℕ) (i : Fin 4) : (b^k).val (v i)=v ((r^k) i) := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      have base : b.val (v i)=v (r i) := acts (.inl i)
      simpa only [pow_succ,Subgroup.coe_mul,mul_apply,base] using ih (r i)
  have pick : ∃ g : alternatingGroup X, Short S (Fintype.card X^12) g ∧ Odd (orderOf g) ∧
      7∣orderOf g ∧ ∀ i, g.val (v i)=v (r i) := by
    have ord : orderOf r=3 := orderOf_eq_prime (by decide : r^3=1) (by decide : r≠1)
    have red : r^e=r^(e%3) := by rw [← ord,pow_mod_orderOf]
    rcases (show e%3=1 ∨ e%3=2 by omega) with h|h
    · exact ⟨b^e,gc,odd,divides,fun i => by simpa only [red,h,pow_one] using pp e i⟩
    · have inv : r^e=r⁻¹ := red.trans (by rw [h]; decide)
      refine ⟨(b^e)⁻¹,short_inv gc,by simpa using odd,by simpa using divides,fun i => (b^e).val.injective ?_⟩
      change (b^e).val ((b^e).val.symm (v i))=_
      rw [apply_symm_apply]
      have hr := pp e (r i)
      rw [inv] at hr
      change (b^e).val (v (r i))=v (r.symm (r i)) at hr
      simpa only [symm_apply_apply] using hr.symm
  obtain ⟨g,short,odd,ord,pins⟩ := pick
  exact ⟨g,short,odd,marked_cross v inside out pins,ord,supported_power short odd ord⟩

end BabaiSeressPrimeBlocks

#print axioms BabaiSeressPrimeBlocks.marked_seven_crossing
