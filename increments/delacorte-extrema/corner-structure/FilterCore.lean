import RestrictedCover
noncomputable section
namespace DelacorteFilter
open Finset
open scoped Classical
variable {P R I : Type} [Fintype P]
variable (G : I → Test P R)

/-- A different assignment may witness support for each test and edge. -/
def step (A : Finset (P × R)) := A.filter fun x => ∀ k, supports (G k) A x
theorem mem_step {A : Finset (P × R)} {x : P × R} :
    x ∈ step G A ↔ x ∈ A ∧ ∀ k, supports (G k) A x := mem_filter

def iterate : ℕ → Finset (P × R) → Finset (P × R)
  | 0, A => A
  | n+1, A => iterate n (step G A)

theorem step_subset (A : Finset (P × R)) : step G A ⊆ A := filter_subset _ _

theorem step_mono {A B : Finset (P × R)} (h : A ⊆ B) : step G A ⊆ step G B := by
  intro x hx
  obtain ⟨inA,r⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨h inA,fun k => ?_⟩
  obtain ⟨q,fit,hit,score⟩ := r k
  exact ⟨q,fun i => h (fit i),hit,score⟩

theorem deletion [Fintype R] (e : P ≃ R) {A : Finset (P × R)} {x : P × R} (hx : x ∈ A) :
    x ∉ step G A ↔ ∃ k, (G k).refutes (uses A x) := by
  simp only [step,mem_filter,hx,true_and,not_forall,no_support e]

theorem iterate_subset (n : ℕ) (A : Finset (P × R)) : iterate G n A ⊆ A := by
  induction n generalizing A with
  | zero => exact Subset.rfl
  | succ n ih => exact (ih _).trans (step_subset _ _)

theorem stationary (n : ℕ) {A : Finset (P × R)} (h : step G A = A) :
    iterate G n A = A := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate,h,ih]

theorem stable (n : ℕ) (A : Finset (P × R)) (h : A.card ≤ n) :
    step G (iterate G n A) = iterate G n A := by
  induction n generalizing A with
  | zero =>
    have z : A = ∅ := card_eq_zero.mp (by omega)
    rw [z,iterate]
    exact subset_empty.mp (step_subset _ _)
  | succ n ih =>
    by_cases e : step G A = A
    · rw [stationary G (n+1) e,e]
    have lt := card_lt_card (show step G A ⊂ A from
      ⟨step_subset G A,fun same => e (Subset.antisymm (step_subset G A) same)⟩)
    rw [iterate]
    exact ih _ (by omega)

def core (A : Finset (P × R)) := iterate G A.card A

theorem greatest (A : Finset (P × R)) :
    core G A ⊆ A ∧ step G (core G A) = core G A ∧
    ∀ B, B ⊆ A → step G B = B → B ⊆ core G A := by
  refine ⟨iterate_subset _ _ _,stable _ _ _ le_rfl,?_⟩
  intro B sub fixed
  suffices ∀ n, ∀ C, B ⊆ C → B ⊆ iterate G n C from this _ A sub
  intro n
  induction n with
  | zero => exact fun _ v => v
  | succ n ih =>
    intro C bc
    rw [iterate]
    apply ih
    exact (show B ⊆ step G B from fixed.ge).trans (step_mono G bc)

theorem kept {A : Finset (P × R)} (q : P ≃ R)
    (fit : fits A q) (ok : ∀ k, (G k).accepts q) : fits (core G A) q := by
  have one {B : Finset (P × R)} (h : fits B q) : fits (step G B) q := by
    intro i
    exact mem_filter.mpr ⟨h i,fun k => ⟨q,h,rfl,ok k⟩⟩
  suffices ∀ n, ∀ B, fits B q → fits (iterate G n B) q from this _ A fit
  intro n
  induction n with
  | zero => exact fun _ h => h
  | succ n ih => exact fun _ h => ih _ (one h)

/-- No further support can be lost by a second pass for one fixed test. -/
theorem one_pass (g : Test P R) (A : Finset (P × R)) :
    step (fun _ : Unit => g) (step (fun _ : Unit => g) A) =
      step (fun _ : Unit => g) A := by
  refine Subset.antisymm (step_subset _ _) ?_
  intro x h
  obtain ⟨q,hq,atX,a⟩ := ((mem_step _).mp h).2 ()
  have hq' : fits (step (fun _ : Unit => g) A) q :=
    fun i => (mem_step _).mpr ⟨hq i,fun _ => ⟨q,hq,rfl,a⟩⟩
  exact (mem_step _).mpr ⟨h, fun _ => ⟨q,hq',atX,a⟩⟩
end DelacorteFilter
#print axioms DelacorteFilter.deletion
#print axioms DelacorteFilter.greatest
#print axioms DelacorteFilter.kept
#print axioms DelacorteFilter.one_pass
