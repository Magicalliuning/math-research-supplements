import BabaiSeressSevenPeriod

/-! # 任意环境置换作证的七周期判据 -/

namespace BabaiSeressAmbientPeriod

open Equiv Equiv.Perm Finset BabaiSeressBrokenEdges BabaiSeressDiameterTransfer
  BabaiSeressSevenPeriod
open scoped Classical

/-- No word in the generating set is required for the comparison
permutation, and no marked crossing has to be checked. -/
theorem conjecture_iff_ambient_period :
    (type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating) ↔
    ∃ D : ℕ, ∀ n : ℕ, 400≤n → ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S=⊤ →
      ∃ (g : alternatingGroup (Fin n)) (s : Perm (Fin n)), Short S (n^D) g ∧
        Odd (orderOf g) ∧ 7∣orderOf g ∧
        20*(breaks (g.val^4) (s*g.val*s⁻¹)).card+8*(s^2).support.card≤n := by
  constructor
  · rintro ⟨D,diam⟩
    refine ⟨D,fun n hn S gen => ?_⟩
    classical
    obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin 7)≤Fintype.card (Fin n) by simp; omega)
    let r := finRotate 7
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have ro : orderOf r=7 := orderOf_eq_prime (by decide : r^7=1) (by decide : r≠1)
    let a := r.viaFintypeEmbedding v
    let g : alternatingGroup (Fin n) := ⟨a,mem_alternatingGroup.mpr (by
      rw [viaFintypeEmbedding_sign,sign_finRotate]; decide)⟩
    have hit (i) : a (v i)=v (r i) := viaFintypeEmbedding_apply_image r v i
    have far {x} (hx : x∉Set.range v) : a x=x := viaFintypeEmbedding_apply_notMem_range r v hx
    have powers (k : ℕ) (i : Fin 7) : (a^k) (v i)=v ((r^k) i) := by
      induction k generalizing i with
      | zero => rfl
      | succ k ih => simpa only [pow_succ,mul_apply,hit] using ih (r i)
    have period : a^7=1 := by
      apply Equiv.ext
      intro x
      by_cases h : x∈Set.range v
      · obtain ⟨i,rfl⟩ := h
        rw [powers,show r^7=1 by decide,one_apply,one_apply]
      · exact Function.IsFixedPt.perm_pow (show Function.IsFixedPt a x from far h) 7
    have seven : 7∣orderOf g := ro ▸ BabaiSeressMarkedSquare.order_dvd_of_pins v g r hit
    have ord : orderOf g=7 := Nat.dvd_antisymm
      (orderOf_dvd_of_pow_eq_one (show g^7=1 from Subtype.ext period)) seven
    have sub : breaks (g.val^4) (1*g.val*(1:Perm (Fin n))⁻¹) ⊆ univ.map v := by
      intro x hx
      by_contra miss
      have out : x∉Set.range v := by rintro ⟨i,rfl⟩; exact miss (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
      have fixed : a x=x := far out
      have fourth := Function.IsFixedPt.perm_pow (show Function.IsFixedPt a x from fixed) 4
      have eq : a x=(a^4) x := fixed.trans (show (a^4) x=x from fourth).symm
      exact (mem_filter.mp hx).2.1 (by simpa only [one_mul,inv_one,mul_one] using eq)
    have cap := card_le_card sub
    rw [card_map,card_univ,Fintype.card_fin] at cap
    refine ⟨g,1,BabaiSeressOrderWindow.short_of_global_diameter gen (by exact_mod_cast diam n) g,
      by rw [ord]; decide,seven,?_⟩
    simpa only [one_pow,Perm.support_one,card_empty,Nat.mul_zero,Nat.add_zero] using
      (show 20*(breaks (g.val^4) (1*g.val*(1:Perm (Fin n))⁻¹)).card≤n by omega)
  · rintro ⟨D,get⟩
    obtain ⟨C,finish⟩ := diameter_of_ambient_letter.{0} D
    apply BabaiSeressOrderWindow.conjecture_iff_short_order_window.mpr
    refine ⟨C,fun n hn S gen => ?_⟩
    obtain ⟨g,s,cost,odd,ord,fit⟩ := get n (by omega) S gen
    have diam := finish (Fin n) S gen (by simp; omega) g (by simpa using cost) odd ord s (by simpa using fit)
    obtain ⟨t,lo,hi⟩ := BabaiSeressOrderWindow.exists_order_in_window n hn
    exact ⟨t,BabaiSeressOrderWindow.short_of_cayley_diameter gen (by simpa using diam) t,lo,hi⟩

end BabaiSeressAmbientPeriod

#print axioms BabaiSeressAmbientPeriod.conjecture_iff_ambient_period
