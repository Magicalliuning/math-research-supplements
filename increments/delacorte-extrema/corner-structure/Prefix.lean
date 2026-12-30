import OMAStatements.S_oeis_a261177

/- Exact verification of a chain of nested penalties. A state records
   the sum reached so far. We can charge multiple divisor classes at
   different times in the same chain. -/
noncomputable section
namespace PrefixPrices
open Finset
variable {A : Type} [Fintype A] [Nonempty A]

structure Stage (A : Type) where
  add : ℕ → A → ℕ
  fee : ℕ → A → ℤ
  charge : ℕ → ℕ → ℤ

variable (s : Stage A)

/-- At step j, choose a, add its increment and pay the charge on the new sum. -/
def run : ℕ → ℕ → ℕ → (ℕ → A) → ℤ
  | 0, _, _, _ => 0
  | k+1, j, z, c =>
    s.fee j (c 0) - s.charge (j+1) (z+s.add j (c 0)) +
    run k (j+1) (z+s.add j (c 0)) (fun l => c (l+1))

def best : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | k+1, j, z =>
    univ.sup' univ_nonempty (fun a => s.fee j a - s.charge (j+1) (z+s.add j a) +
      best k (j+1) (z+s.add j a))

theorem hits (k j z : ℕ) : ∃ c : ℕ → A, best s k j z = run s k j z c := by
  induction k generalizing j z with
  | zero => exact ⟨fun _ => Classical.arbitrary A,rfl⟩
  | succ k ih =>
    let value (a : A) := s.fee j a - s.charge (j+1) (z+s.add j a) +
      best s k (j+1) (z+s.add j a)
    obtain ⟨a,_,top⟩ := exists_mem_eq_sup' (univ_nonempty : (univ : Finset A).Nonempty) value
    obtain ⟨c,hc⟩ := ih (j+1) (z+s.add j a)
    let seq : ℕ → A := Nat.rec a (fun l _ => c l)
    exact ⟨seq,top.trans (congrArg (s.fee j a - s.charge (j+1) (z+s.add j a) + ·) hc)⟩

/-- It suffices to check the finitely many states up to the running bound. -/
def feasible (k M : ℕ) (U : ℤ) (V : ℕ → ℕ → ℕ → ℤ) : Prop :=
  V k 0 0 ≤ U ∧
  (∀ z ≤ k*M, 0 ≤ V 0 k z) ∧
  ∀ l j, j+l+1=k → ∀ z ≤ j*M, ∀ a,
    s.fee j a - s.charge (j+1) (z+s.add j a) +
      V l (j+1) (z+s.add j a) ≤ V (l+1) j z

omit [Fintype A] [Nonempty A] in
theorem sound (k M : ℕ) (step : ∀ j < k, ∀ a, s.add j a ≤ M)
    (U : ℤ) (V : ℕ → ℕ → ℕ → ℤ) (h : feasible s k M U V) :
    ∀ c, run s k 0 0 c ≤ U := by
  have inv (l j z : ℕ) (c : ℕ → A) (e : j+l=k) (le : z ≤ j*M) :
      run s l j z c ≤ V l j z := by
    induction l generalizing j z c with
    | zero =>
      rw [Nat.add_zero] at e;subst j
      exact h.2.1 z le
    | succ l ih =>
      let a := c 0
      have n : z + s.add j a ≤ (j+1)*M := by
        rw [add_mul,one_mul]
        exact Nat.add_le_add le (step j (by omega) a)
      have v := ih (j+1) _ (fun l => c (l+1)) (by omega) n
      rw [run]
      exact (add_le_add_right v _).trans (h.2.2 l j (by omega) z le a)
  intro c
  exact (inv k 0 0 c (by omega) (Nat.zero_le _)).trans h.1

theorem complete (k M : ℕ) (U : ℤ) (h : ∀ c, run s k 0 0 c ≤ U) :
    feasible s k M U (best s) := by
  refine ⟨?_,fun _ _ => le_rfl,?_⟩
  · obtain ⟨c,eq⟩ := hits s k 0 0
    exact eq.le.trans (h c)
  intro l j _ z _ a
  rw [best]
  exact Finset.le_sup' (fun v : A => s.fee j v - s.charge (j+1) (z+s.add j v) + best s l (j+1) (z+s.add j v)) (mem_univ a)

theorem criterion (k M : ℕ) (step : ∀ j < k, ∀ a, s.add j a ≤ M) (U : ℤ) :
    (∀ c, run s k 0 0 c ≤ U) ↔ ∃ V, feasible s k M U V :=
  ⟨fun p => ⟨_,complete s k M U p⟩,fun ⟨V,h⟩ => sound s k M step U V h⟩

end PrefixPrices
#print axioms PrefixPrices.hits
#print axioms PrefixPrices.sound
#print axioms PrefixPrices.complete
#print axioms PrefixPrices.criterion
