import BabaiSeressPowerConjugacy

/-! # 偶阶短词的平方近似共轭判据 -/

namespace BabaiSeressEvenSquare

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressQuarterSupport BabaiSeressOrderWindow

/-- For even order the discrepancy is always nontrivial. Its word length is
bounded by three copies of the original word and two of the conjugator. -/
theorem square_discrepancy {G : Type*} [Group G] [Finite G] {S : Set G}
    {g h : G} {L H : ℕ} (even : 2 ∣ orderOf g) (gc : Short S L g) (hc : Short S H h) :
    (g^2)⁻¹*(h*g*h⁻¹)≠1 ∧ Short S (3*L+2*H) ((g^2)⁻¹*(h*g*h⁻¹)) := by
  constructor
  · intro eq
    have conjugate := (inv_mul_eq_one.mp eq).symm
    have semi : SemiconjBy h g (g^2) := by
      change h*g=g^2*h
      rw [← conjugate]; group
    have ord := semi.orderOf_eq h
    rw [orderOf_pow_of_dvd (by decide : 2≠0) even] at ord
    have positive := orderOf_pos g
    omega
  · have word := short_mul (short_inv (short_mul gc gc)) (short_mul (short_mul hc gc) (short_inv hc))
    exact short_mono (show (L+L)+(H+L+H)≤3*L+2*H by omega) (by simpa only [sq] using word)

theorem conjecture_iff_even_square :
    (type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating) ↔
    ∃ D : ℕ, ∀ n : ℕ, 400≤n → ∀ S : Set (alternatingGroup (Fin n)),
      Subgroup.closure S=⊤ → ∃ g h : alternatingGroup (Fin n),
        2 ∣ orderOf g ∧ Short S (n^D) g ∧ Short S (n^D) h ∧
        4*(((g^2)⁻¹*(h*g*h⁻¹)).val.support.card)≤n := by
  constructor
  · rintro ⟨D,bound⟩
    refine ⟨D,fun n hn S gen => ?_⟩
    let lens : Multiset ℕ := 2 ::ₘ 2 ::ₘ 0
    obtain ⟨p,hp⟩ := (exists_with_cycleType_iff (Fin n) (m := lens)).mpr (by
      constructor
      · simp [lens]; omega
      · simp [lens])
    let g : alternatingGroup (Fin n) := ⟨p,by rw [mem_alternatingGroup,sign_of_cycleType,hp]; decide⟩
    have ord : orderOf g=2 := by
      rw [← orderOf_injective (alternatingGroup (Fin n)).subtype Subtype.val_injective g]
      change orderOf p=2
      rw [← lcm_cycleType,hp]; decide
    have small : g.val.support.card=4 := by change p.support.card=4; rw [← sum_cycleType,hp]; decide
    have square : g^2=1 := ord ▸ pow_orderOf_eq_one g
    have wc (z : alternatingGroup (Fin n)) := short_of_global_diameter gen
      (by exact_mod_cast bound n : BabaiSeressConjectures.groupDiam (alternatingGroup (Fin n))≤n^D) z
    exact ⟨g,1,ord ▸ dvd_refl _,wc g,wc 1,by simp only [square,inv_one,one_mul,mul_one,small]; omega⟩
  · rintro ⟨D,get⟩
    apply conjecture_iff_quarter_support.mpr
    refine ⟨D+1,fun n hn S gen => ?_⟩
    obtain ⟨g,h,ev,gc,hc,small⟩ := get n hn S gen
    obtain ⟨ne,cost⟩ := square_discrepancy ev gc hc
    refine ⟨_,ne,short_mono ?_ cost,small⟩
    rw [pow_succ']
    exact (show 3*n^D+2*n^D=5*n^D by ring).le.trans (Nat.mul_le_mul_right _ (by omega))

end BabaiSeressEvenSquare

#print axioms BabaiSeressEvenSquare.square_discrepancy
#print axioms BabaiSeressEvenSquare.conjecture_iff_even_square
