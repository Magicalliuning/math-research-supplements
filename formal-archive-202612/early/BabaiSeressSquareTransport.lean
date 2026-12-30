import BabaiSeressMarkedSquare
import BabaiSeressEvenSquare
import BabaiSeressSquareSurgery

/-! # 任意生成集中的短偶阶置换与平方共轭元的字长 -/

namespace BabaiSeressSquareTransport

open Equiv Equiv.Perm Finset Function BabaiSeressDiameterTransfer BabaiSeressMarkedSquare
  BabaiSeressEvenSquare BabaiSeressOrderWindow BabaiSeressBlockDiameter

private theorem word_budget {n : ℕ} (big : 648≤n) : n^2+2*n^74≤n^75 := by
  have le : n^2≤n^74 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ ≤ 3*n^74 := by omega
    _ ≤ n*n^74 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (pow_succ' ..).symm

/-- The auxiliary assertion bounds the length needed to reach a conjugator
meeting the same Hamming target. Its exponent is uniform in every input. -/
def ShortSquareTransport : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, 648≤n → ∀ S : Set (alternatingGroup (Fin n)),
    Subgroup.closure S=⊤ → ∀ g : alternatingGroup (Fin n), 2 ∣ orderOf g → Short S (n^75) g →
      (∃ j : alternatingGroup (Fin n), 4*((g^2)⁻¹*(j*g*j⁻¹)).val.support.card≤n) →
      ∃ h : alternatingGroup (Fin n), Short S (n^D) h ∧ 4*((g^2)⁻¹*(h*g*h⁻¹)).val.support.card≤n

/-- It suffices to produce two words with the same uniform length bound at all
large degrees. Even order takes care of nontriviality. -/
theorem conjecture_of_large_square_words (E : ℕ)
    (get : ∀ n : ℕ, 100^5<n → ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S=⊤ →
      ∃ g h : alternatingGroup (Fin n), 2 ∣ orderOf g ∧ Short S (n^E) g ∧ Short S (n^E) h ∧
        4*((g^2)⁻¹*(h*g*h⁻¹)).val.support.card≤n) :
    (type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating) := by
  obtain ⟨C,valid⟩ := uniform_density_diameter.{0} 1 (E+1) (by decide)
  apply conjecture_iff_short_order_window.mpr
  refine ⟨C,fun n big S gen => ?_⟩
  obtain ⟨g,h,even,gE,hE,error⟩ := get n big S gen
  obtain ⟨ne,cost⟩ := square_discrepancy even gE hE
  have cap : 3*n^E+2*n^E≤n^(E+1) := by
    rw [pow_succ']; exact (show 3*n^E+2*n^E=5*n^E by ring).le.trans (Nat.mul_le_mul_right _ (by omega))
  have bound := valid (Fin n) S gen (by simp; omega) _ ne
    (by simpa only [Fintype.card_fin] using short_mono cap cost)
    (Or.inl (by simpa only [Fintype.card_fin] using error))
  obtain ⟨a,al,ar⟩ := exists_order_in_window n big
  exact ⟨a,short_of_cayley_diameter gen (by simpa only [Fintype.card_fin] using bound) a,al,ar⟩

private theorem criterion_of_witness
    (witness : ∀ n : ℕ, 648≤n → ∀ S : Set (alternatingGroup (Fin n)),
      Subgroup.closure S=⊤ → ∃ g j : alternatingGroup (Fin n),
        Short S (n^2+2*n^74) g ∧ 2 ∣ orderOf g ∧ 4*((g^2)⁻¹*(j*g*j⁻¹)).val.support.card≤n) :
    (type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating) ↔ ShortSquareTransport := by
  constructor
  · rintro ⟨D,bound⟩
    refine ⟨D,fun n _ S gen g _ _ ⟨j,error⟩ => ⟨j,?_,error⟩⟩
    exact short_of_global_diameter gen (by exact_mod_cast bound n) j
  · rintro ⟨D,shorten⟩
    let E := max 75 D
    apply conjecture_of_large_square_words E
    intro n big S gen
    have hn : 648≤n := by omega
    obtain ⟨g,j,gc,even,je⟩ := witness n hn S gen
    have g75 := short_mono (word_budget hn) gc
    obtain ⟨h,hc,error⟩ := shorten n hn S gen g even g75 ⟨j,je⟩
    have gE := short_mono (Nat.pow_le_pow_right (by omega : 0<n) (le_max_left 75 D)) g75
    have hE := short_mono (Nat.pow_le_pow_right (by omega : 0<n) (le_max_right 75 D)) hc
    exact ⟨g,h,even,gE,hE,error⟩

theorem factor_surgery {X : Type*} [Fintype X] [DecidableEq X] (p : Perm X) :
    ∃ j : Perm X, ((p^2)⁻¹*(j*p*j⁻¹)).support.card≤
      2*(p.cycleFactorsFinset.filter (fun c => Even c.support.card)).card := by
  classical
  obtain ⟨j,cap⟩ := BabaiSeressSquareSurgery.exists_conjugator p
  refine ⟨j,?_⟩
  have same : BabaiSeressSquareSurgery.evenCycles p =
      (p.cycleFactorsFinset.filter (fun c => Even c.support.card)).card := by
    unfold BabaiSeressSquareSurgery.evenCycles
    rw [cycleType_def,Multiset.filter_map,Multiset.card_map]
    rfl
  simpa only [BabaiSeressSquareSurgery.distance,same] using cap

/-- Any two specified points can be interchanged by a short even-order word for
which an even ambient conjugator already achieves the quarter-support target. -/
theorem short_even_square_with_ambient {X : Type*} [Fintype X] [DecidableEq X]
    {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤) (large : 648≤Fintype.card X)
    (v : Fin 2 ↪ X) :
    ∃ g j : alternatingGroup X, Short S (Fintype.card X^2+2*Fintype.card X^74) g ∧
      (∀ i, g.val (v i)=v (swap (0 : Fin 2) 1 i)) ∧ 2 ∣ orderOf g ∧
      4*((g^2)⁻¹*(j*g*j⁻¹)).val.support.card≤Fintype.card X := by
  exact marked_square_from_surgery gen large v factor_surgery

theorem conjecture_iff_short_square_transport :
    (type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating) ↔ ShortSquareTransport := by
  apply criterion_of_witness
  intro n hn S gen
  obtain ⟨v⟩ := Embedding.nonempty_of_card_le (show Fintype.card (Fin 2)≤Fintype.card (Fin n) by simp; omega)
  obtain ⟨g,j,cost,_,ev,error⟩ := short_even_square_with_ambient gen (by simpa only [Fintype.card_fin] using hn) v
  exact ⟨g,j,by simpa only [Fintype.card_fin] using cost,ev,by simpa only [Fintype.card_fin] using error⟩

end BabaiSeressSquareTransport

#print axioms BabaiSeressSquareTransport.short_even_square_with_ambient
#print axioms BabaiSeressSquareTransport.conjecture_iff_short_square_transport
