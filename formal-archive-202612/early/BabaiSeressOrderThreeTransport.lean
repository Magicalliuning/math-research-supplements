import BabaiSeressOrderThreeShuffle
import BabaiSeressSquareObstruction
import BabaiSeressFewCycles

/-! # 用三阶共轭元逼近平方的上界与下界 -/

namespace BabaiSeressOrderThreeTransport

set_option exponentiation.threshold 320

open Equiv Equiv.Perm Finset Function BabaiSeressDiameterTransfer BabaiSeressIsolatedCycles
  BabaiSeressMarkedSquare BabaiSeressSquareSurgery BabaiSeressOrderThreeShuffle
  BabaiSeressFewCycles BabaiSeressSquareObstruction
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- With order three imposed on the conjugator, the leading lower error is
one seventh. Increasing k lets the upper estimate approach the same coefficient. -/
theorem order_three_error_window {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (v : Fin 2 ↪ X) (k : ℕ) (seven : 7≤k) (room : k+4≤Fintype.card X) :
    ∃ g j : alternatingGroup X, Short S (Fintype.card X^2+Fintype.card X^(2+3*k)) g ∧
      (∀ i, g.val (v i)=v (swap (0 : Fin 2) 1 i)) ∧ 2 ∣ orderOf g ∧ orderOf j=3 ∧
      7*k*distance (g.val^2) (j.val*g.val*j.val⁻¹)≤(k+36)*Fintype.card X+72*k^2+14*k ∧
      ∀ h : alternatingGroup X, h^3=1 →
        Fintype.card X≤7*distance (g.val^2) (h.val*g.val*h.val⁻¹)+14*k+2 := by
  classical
  let σ : Perm (Fin 2) := swap 0 1
  obtain ⟨g,p,cost,pins,rest,few⟩ := prescribed_few_invariant_sizes gen v σ k (by simp; omega)
  have rc : Fintype.card (Rest v)=Fintype.card X-2 := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ univ.map v),Fintype.card_coe,card_map,card_univ,Fintype.card_fin]
  have count := cycles_of_simultaneous_count p k few
  obtain ⟨a,ao,ae⟩ := exists_exact_order_three p (by rw [rc]; omega)
  obtain ⟨j,jo,err⟩ := lift_square_with_order v g p rest a
  have ord : orderOf σ=2 := IsSwap.orderOf ⟨0,1,by decide,rfl⟩
  refine ⟨g,j,by simpa only [Fintype.card_fin] using cost,pins,ord ▸ order_dvd_of_pins v g σ pins,jo.trans ao,?_,?_⟩
  · have charge := (Nat.mul_le_mul_left 7 ae).trans (sum_cycleBudget_bound p.cycleType)
    have size : p.cycleType.card=p.cycleFactorsFinset.card := by rw [cycleType_def,Multiset.card_map]; rfl
    rw [sum_cycleType,size] at charge
    have capacity := card_le_univ p.support
    rw [rc] at capacity count
    change distance (g.val^2) (j.val*g.val*j.val⁻¹)≤distance (p^2) (a.val*p*a.val⁻¹)+2 at err
    have e : 7*distance (g.val^2) (j.val*g.val*j.val⁻¹)≤Fintype.card X+36*p.cycleFactorsFinset.card+14 := by omega
    have c : k*p.cycleFactorsFinset.card≤Fintype.card X+2*k^2 := by omega
    nlinarith only [Nat.mul_le_mul_left k e,Nat.mul_le_mul_left 36 c]
  · intro h cube
    have periodic := support_of_small_power p (by decide : 0<7) seven few
    have sub : (p^7).support.map (Embedding.subtype _) ⊆ (g.val^7).support := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
      have agrees : (g.val^7) z=((p^7) z).val := by simp only [pow_succ,pow_zero,one_apply,mul_apply,rest]
      exact mem_support.mpr (fun eq => mem_support.mp hz (Subtype.ext (agrees.symm.trans eq)))
    have size := card_le_card sub
    rw [card_map] at size
    rw [rc] at periodic
    have rep := iterated_square_error g.val h.val 3
    change distance (g.val^8) (h.val^3*g.val*(h.val^3)⁻¹)+_≤8*_ at rep
    rw [show h.val^3=1 from congrArg Subtype.val cube,one_mul,inv_one,mul_one] at rep
    have d : distance (g.val^8) g.val=(g.val^7).support.card := by
      unfold distance
      rw [show (g.val^8)⁻¹*g.val=(g.val^7)⁻¹ by group,Perm.support_inv]
    rw [d] at rep
    omega

/-- Fixed numerical parameters give a word of length n²+n²⁹⁰ for any original
generating set and an ambient conjugator of exact order three. -/
theorem short_word_with_order_three_conjugator {S : Set (alternatingGroup X)}
    (gen : Subgroup.closure S=⊤) (large : 20000≤Fintype.card X) (v : Fin 2 ↪ X) :
    ∃ g j : alternatingGroup X, Short S (Fintype.card X^2+Fintype.card X^290) g ∧
      (∀ i, g.val (v i)=v (swap (0 : Fin 2) 1 i)) ∧ 2 ∣ orderOf g ∧ orderOf j=3 ∧
      4*distance (g.val^2) (j.val*g.val*j.val⁻¹)≤Fintype.card X := by
  obtain ⟨g,j,cost,pins,even,order,err,_⟩ := order_three_error_window gen v 96 (by decide) (by omega)
  exact ⟨g,j,cost,pins,even,order,by omega⟩

/-- The only length bound added to the unconditional pair above is that of
its order-three conjugator. A single exponent must work for all generating sets. -/
theorem conjecture_iff_short_order_three_transport :
    (type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating) ↔
    ∃ D : ℕ, ∀ n : ℕ, 20000≤n → ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S=⊤ →
      ∀ v : Fin 2 ↪ Fin n, ∃ g j : alternatingGroup (Fin n), Short S (n^2+n^290) g ∧
        (∀ i, g.val (v i)=v (swap (0 : Fin 2) 1 i)) ∧ 2 ∣ orderOf g ∧ orderOf j=3 ∧
        Short S (n^D) j ∧ 4*distance (g.val^2) (j.val*g.val*j.val⁻¹)≤n := by
  constructor
  · rintro ⟨D,bound⟩
    refine ⟨D,fun n big S gen v => ?_⟩
    obtain ⟨g,j,gc,pins,ev,ord,err⟩ := short_word_with_order_three_conjugator gen
      (by simpa only [Fintype.card_fin] using big) v
    exact ⟨g,j,by simpa only [Fintype.card_fin] using gc,pins,ev,ord,
      BabaiSeressOrderWindow.short_of_global_diameter gen (by exact_mod_cast bound n) j,
      by simpa only [Fintype.card_fin] using err⟩
  · rintro ⟨D,pair⟩
    let E := max 291 D
    apply BabaiSeressSquareTransport.conjecture_of_large_square_words E
    intro n big S gen
    obtain ⟨v⟩ := Embedding.nonempty_of_card_le (show Fintype.card (Fin 2)≤Fintype.card (Fin n) by simp; omega)
    obtain ⟨g,j,gc,_,ev,_,jc,err⟩ := pair n (by omega) S gen v
    have lo : n^2≤n^290 := Nat.pow_le_pow_right (by omega) (by decide)
    have cap : n^2+n^290≤n^291 := calc
      _ ≤ 2*n^290 := by omega
      _ ≤ n*n^290 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := (pow_succ' ..).symm
    exact ⟨g,j,ev,short_mono (cap.trans (Nat.pow_le_pow_right (by omega) (le_max_left 291 D))) gc,
      short_mono (Nat.pow_le_pow_right (by omega) (le_max_right 291 D)) jc,err⟩

end BabaiSeressOrderThreeTransport

#print axioms BabaiSeressOrderThreeTransport.order_three_error_window
#print axioms BabaiSeressOrderThreeTransport.short_word_with_order_three_conjugator

#print axioms BabaiSeressOrderThreeTransport.conjecture_iff_short_order_three_transport
