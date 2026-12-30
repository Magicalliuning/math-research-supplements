import Top
noncomputable section
namespace DelacorteSparse
open Finset
open scoped Classical
open OMA.R_oeis_a261177_R1_H1_R1_H4_R2

variable {P R : Type} [Fintype P] [Fintype R]
variable (A : P → Prop) [DecidablePred A] (w : P → R → ℤ)

theorem active_prices (e : P ≃ R) (z : FreeZeros A w) :
    ∃ (u : Subtype A → ℤ) (v : R → ℤ) (f : P ≃ R),
      (∀ i j, activeW A w i j ≤ u i + v j) ∧ (∀ j, 0 ≤ v j) ∧
      (∑ i, u i) + (∑ j, v j) ≤ ∑ i, w i (f i) := by
  obtain ⟨a,b,f,cov,eq⟩ := prices e w
  have shift : ∃ s : ℤ, (∀ j, s ≤ b j) ∧ (∀ i, ¬A i → 0 ≤ a i + s) := by
    cases isEmpty_or_nonempty R with
    | inl h =>
      let _ := h
      exact ⟨0,fun j => isEmptyElim j,fun i => isEmptyElim (f i)⟩
    | inr h =>
      obtain ⟨j,_,low⟩ := exists_min_image (univ : Finset R) b univ_nonempty
      refine ⟨b j,fun k => low k (mem_univ _),fun i hi => ?_⟩
      simpa only [z i hi j] using cov i j
  obtain ⟨s,low,nonneg⟩ := shift
  refine ⟨fun i => a i.val + s,fun j => b j - s,f,?_,fun j => sub_nonneg.mpr (low j),?_⟩
  · intro i j;unfold activeW; linarith [cov i.val j]
  have all : (∑ i, (a i + s)) = (∑ i : Subtype A, (a i.val + s)) +
      ∑ i : {i // ¬A i}, (a i.val + s) := by
    rw [← Equiv.sum_comp (Equiv.sumCompl A) (fun i => a i + s),Fintype.sum_sum_type];rfl
  have h : (∑ i : Subtype A, (a i.val + s)) ≤ ∑ i, (a i + s) := by
    rw [all]
    exact le_add_of_nonneg_right (sum_nonneg (fun i _ => nonneg _ i.property))
  refine (add_le_add_left h _).trans ?_
  rw [← eq,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,card_univ,Fintype.card_congr e]
  exact le_of_eq (by abel)

def ShortCover {U V : Type} [Fintype U] [Fintype V] (v : U → V → ℤ)
    (S : U → Finset V) (t : ℚ) :=
  ∃ (a : U → ℤ) (b : V → ℤ), (∀ i, ∀ j ∈ S i, v i j ≤ a i + b j) ∧
      (∀ j, 0 ≤ b j) ∧ (↑((∑ i, a i)+(∑ j, b j)) : ℚ) ≤ t

theorem short_pay {S : P → Finset R} {t : ℚ}
    (pr : ShortCover w S t) (g : P → R) (inj : Function.Injective g) (ok : ∀ i, g i ∈ S i) :
    (↑(∑ i, w i (g i)) : ℚ) ≤ t := by
  obtain ⟨a,b,cov,bn,tot⟩ := pr
  have h : ∑ i, b (g i) ≤ ∑ j, b j := by
    rw [← sum_image (f:=b) (g:=g) inj.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => bn j)
  have q : ∑ i, w i (g i) ≤ (∑ i, a i) + (∑ j, b j) := by
    refine (sum_le_sum (s:=univ) (fun i _ => cov i (g i) (ok i))).trans ?_
    rw [sum_add_distrib]
    exact add_le_add_right h _
  exact (show (↑(∑ i, w i (g i)) : ℚ) ≤ ↑((∑ i, a i)+(∑ j, b j)) by exact_mod_cast q).trans tot

theorem shorter (e : P ≃ R) (z : FreeZeros A w)
    {S : Subtype A → Finset R} (top : Top (activeW A w) S) (t : ℚ) :
    (∀ f : P ≃ R, (↑(∑ i, w i (f i)) : ℚ) ≤ t) ↔ ShortCover (activeW A w) S t := by
  constructor
  · intro bound
    obtain ⟨a,b,f,cov,bn,le⟩ := active_prices A w e z
    exact ⟨a,b,fun i j _ => cov i j,bn,(Int.cast_le.mpr le).trans (bound f)⟩
  intro c f
  by_contra! h
  obtain ⟨g,hg,hit,gt⟩ := (trimmed A w e z top t).mp ⟨f,h⟩
  exact gt.not_ge (short_pay _ c g hg hit)

end DelacorteSparse
#print axioms DelacorteSparse.active_prices
#print axioms DelacorteSparse.short_pay
#print axioms DelacorteSparse.shorter
