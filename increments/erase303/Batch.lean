import Ten
import Budget
/-!
# Joint finite certificates for multiple targets
Liuning Peng (Magicalliuning), with OpenAI Codex.
-/

namespace WindowBudget
/-- A common exchange argument for injective selectors. At a designated
opportunity the selected object must land in a target or a finite competitor
pool, unless some target was seen already. No recurrence is presumed. -/
theorem multiple {X : Type*} [DecidableEq X] {f : ℕ → X} (inj : Function.Injective f)
    {T : X → Prop} {C : Finset ℕ} {R : Finset X} {N : ℕ}
    (localStep : ∀ k ∈ C, k < N ∧
      ((∃ j ≤ k, T (f j)) ∨ f k ∈ R))
    (cost : R.card < C.card) : ∃ j < N, T (f j) := by
  by_contra! miss
  have sub : C.image f ⊆ R := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨lt,h⟩ := localStep k hk
    rcases h with ⟨j,hj,e⟩|e
    · exact False.elim (miss j (by omega) e)
    · exact e
  have q := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at q
  exact cost.not_ge q
end WindowBudget

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

/-- Each cut may select a different target. The pool R may omit values
used by B and all targets. It must cover every remaining smaller option.
Only the starting stock and the actual digit windows are needed. -/
def Batch (T : ℕ → Prop) (B N : ℕ) (C R : Finset ℕ) : Prop :=
  R.card < C.card ∧ ∀ k ∈ C, B ≤ k ∧ k < N ∧
    ∃ m, T m ∧ 0 < m ∧ Chance m k ∧
      ∀ x ∈ blockers m (phase k), x ∈ stock B ∨ T x ∨ x ∈ R

theorem batch_hit {T : ℕ → Prop} {B N : ℕ} {C R : Finset ℕ} (batch : Batch T B N C R) :
    ∃ j < N, T (a (j+1)) := by
  refine WindowBudget.multiple distinct_picks (T:=T) ?_ batch.1
  intro k hk
  obtain ⟨lo,hi,m,tm,pos,ch,cover⟩ := batch.2 k hk
  refine ⟨hi,?_⟩
  by_cases earlier : m ∈ stock k
  · obtain ⟨i,lt,e⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp earlier)
    have l := lt
    rw [terms_length] at l
    have g := terms_getD_eq_a (n:=i+1) (N:=k) (by omega) (by omega)
    rw [Nat.add_sub_cancel,List.getD_eq_getElem _ _ lt,e] at g
    exact .inl ⟨i,by omega,by rwa [←g]⟩
  rcases miss_spends pos ch earlier with eq|e
  · exact .inl ⟨k,le_rfl,by rwa [eq]⟩
  rcases cover _ e with used|goal|r
  · exact False.elim (fresh_stock k (stock_mono lo used))
  · exact .inl ⟨k,le_rfl,goal⟩
  · exact .inr r

def SmallerForest (b u x : ℕ) : Prop :=
  ∃ y < u, ∃ ds : List (Fin 10), ds ≠ [] ∧ x = node b y ds

/-- One finite overload can use opportunities from different depths,
different branches, and different lower starters. The block width cutoff
may depend on u. -/
theorem finite_test_suffices
    (test : ∀ u : ℕ, 0 < u → ∃ H, ∀ b : ℕ, u < b → 10 ∣ b →
      H < (word b).length →
      (∀ ds : List (Fin 10), ds ≠ [] → InImage (node b u ds)) →
      ∃ B N C R, Batch (SmallerForest b u) B N C R) :
    OMA.S_oeis_a303462.Target := by
  apply OMA.R_oeis_a303462_R1.main OMA.solution
  by_contra h
  unfold OMA.R_oeis_a303462_R1.H2 at h
  push Not at h
  obtain ⟨m,hm,miss⟩ := h
  obtain ⟨u,hu,_,wideTree⟩ := ten_obstruction hm miss
  obtain ⟨H,go⟩ := test u hu
  obtain ⟨b,hb,ten,big,tree⟩ := wideTree H
  obtain ⟨B,N,C,R,charge⟩ := go b hb ten big (fun ds ne => (tree ds ne).1)
  obtain ⟨j,_,y,hy,ds,ne,e⟩ := batch_hit charge
  exact hy.not_ge ((tree ds ne).2 (show InImage (node b y ds) from ⟨j,e⟩))

end
end Suffix303
#print axioms Suffix303.batch_hit
#print axioms Suffix303.finite_test_suffices
