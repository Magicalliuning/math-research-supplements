import BabaiSeressDiscrepancySpan

/-! # Word spans over finite modules and sparse generating subsets -/

namespace BabaiSeressFiniteModuleSpan

open Submodule Finset BabaiSeressDiameterTransfer
open scoped Classical

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Finite V]

private theorem doubles {A B : Submodule R V} (strict : A<B) : 2*Nat.card A≤Nat.card B := by
  have lt : Nat.card A<Nat.card B :=
    Set.ncard_lt_ncard (show (A : Set V) ⊂ (B : Set V) from strict)
  obtain ⟨d,hd⟩ := AddSubgroup.card_dvd_of_le (show A.toAddSubgroup≤B.toAddSubgroup from strict.le)
  change Nat.card B=Nat.card A*d at hd
  have two : 2≤d := by
    by_contra! low
    interval_cases d <;> simp_all
  rw [hd,Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ two

theorem finite_word_span {G : Type*} [Group G] {S : Set G} (gen : Subgroup.closure S=⊤)
    (v : G → V) (shift : G → V →ₗ[R] V) (right : ∀ h g, shift h (v g)=v (g*h))
    {D : ℕ} (cap : Nat.card V<2^(D+1)) (u : G) :
    v u∈span R {b | ∃ g, Short S D g ∧ v g=b} := by
  classical
  let W (j : ℕ) := span R {b | ∃ g, Short S j g ∧ v g=b}
  have inc {i j : ℕ} (ij : i≤j) : W i≤W j := by
    apply span_mono
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨g,short_mono ij hg,rfl⟩
  obtain ⟨d,dc,stationary⟩ : ∃ d≤D, W d=W (d+1) := by
    by_contra! grows
    have lower (j : ℕ) (hj : j≤D+1) : 2^j≤Nat.card (W j) := by
      induction j with
      | zero => exact Nat.card_pos
      | succ j ih =>
        have double := doubles (lt_of_le_of_ne (inc (Nat.le_succ j)) (grows j (by omega)))
        rw [pow_succ']
        exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans double
    exact cap.not_ge ((lower _ le_rfl).trans (Nat.card_le_card_of_injective _ (W (D+1)).subtype_injective))
  have step {h : G} (hc : Short S 1 h) : W d≤(W d).comap (shift h) := by
    apply span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    change shift h (v g)∈W d
    rw [right,stationary]
    exact subset_span ⟨g*h,short_mul hg hc,rfl⟩
  have invariant (h : G) (hg : h∈Subgroup.closure S) : ∀ g, v g∈W d ↔ v (g*h)∈W d := by
    induction hg using Subgroup.closure_induction with
    | mem h hh =>
      intro g
      constructor
      · intro hm; simpa only [right] using (show shift h (v g)∈W d from step (short_generator hh) hm)
      · intro hm
        simpa only [right,mul_inv_cancel_right] using
          (show shift h⁻¹ (v (g*h))∈W d from step (short_inv (short_generator hh)) hm)
    | one => simp
    | mul a b _ _ ha hb => intro g; simpa only [mul_assoc] using (ha g).trans (hb (g*a))
    | inv a _ ha => intro g; simpa using (ha (g*a⁻¹)).symm
  have first : v 1∈W d := subset_span ⟨1,(by intro x; simp : Short S d 1),rfl⟩
  exact inc dc (by simpa using (invariant u (gen ▸ Subgroup.mem_top _) 1).mp first)

theorem sparse_span (T : Set V) {D : ℕ} (cap : Nat.card V<2^(D+1)) :
    ∃ I : Finset V, I.card≤D ∧ (↑I : Set V)⊆T ∧ span R (↑I : Set V)=span R T := by
  classical
  by_contra none
  have grow (j : ℕ) (hj : j≤D+1) : ∃ I : Finset V, I.card=j ∧
      (↑I : Set V)⊆T ∧ 2^j≤Nat.card (span R (↑I : Set V)) := by
    induction j with
    | zero => exact ⟨∅,rfl,by simp, Nat.card_pos⟩
    | succ j ih =>
      obtain ⟨I,ic,sub,big⟩ := ih (by omega)
      have more : ∃ x∈T, x∉span R (↑I : Set V) := by
        by_contra! inside
        exact none ⟨I,by omega,sub,le_antisymm (span_mono sub) (span_le.mpr inside)⟩
      obtain ⟨x,xt,out⟩ := more
      have xi : x∉I := fun h => out (subset_span h)
      have larger : span R (↑I : Set V)<span R (↑(insert x I) : Set V) := by
        apply lt_of_le_of_ne (span_mono (by simp))
        intro eq
        exact out (eq ▸ subset_span (show x∈(↑(insert x I) : Set V) by simp))
      refine ⟨insert x I,by simp [xi,ic],?_,?_⟩
      · simpa only [coe_insert,Set.insert_subset_iff] using And.intro xt sub
      · rw [pow_succ']; exact (Nat.mul_le_mul_left 2 big).trans (doubles larger)
  obtain ⟨I,_,_,large⟩ := grow _ le_rfl
  exact cap.not_ge (large.trans (Nat.card_le_card_of_injective _ (span R (↑I : Set V)).subtype_injective))

end BabaiSeressFiniteModuleSpan

#print axioms BabaiSeressFiniteModuleSpan.finite_word_span
#print axioms BabaiSeressFiniteModuleSpan.sparse_span
