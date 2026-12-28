import Public

/- A straight-line operation count. A table lookup, reindexing, constants
and an input wire are free. Each scalar operation, equality test or Boolean
gate costs one. Reductions start from 0 or True. Both signs are evaluated. -/
noncomputable section
namespace Paired.Cost
open Finset
variable {I J A B : Type}
abbrev Work (A : Type) := A × ℕ
def useVal (a : A) : Work A := (a,0)
def gate (f : A → A → B) (a b : Work A) : Work B := (f a.1 b.1,a.2 + b.2 + 1)
def share (x : Work A) (f : A → Work B) : Work B :=
  let y := f x.1
  (y.1, x.2 + y.2)
def tabulate [Fintype I] (x : I → Work A) : Work (I → A) :=
  (fun i => (x i).1, ∑ i, (x i).2)
def total [Fintype I] (x : I → ℝ) : Work ℝ := (∑ i, x i,Fintype.card I)
def all [Fintype I] (x : I → Work Prop) : Work Prop :=
  (∀ i, (x i).1, ∑ i, ((x i).2 + 1))
def mask (i j : I) (x : Work ℝ) : Work ℝ := by
  classical
  exact (if i = j then 0 else x.1,x.2 + 1)

variable [Fintype I] [Fintype J]
def prepare (T : Tab I) : Work ((I → ℝ) × (I × I → ℝ)) :=
  share (tabulate (fun i => total (T i))) fun rows =>
  share (gate (· / ·) (total rows) (useVal (sz I))) fun av =>
  share (gate (· / ·) (useVal av) (gate (· - ·) (useVal (sz I)) (useVal 1))) fun mean =>
  share (gate (· - ·) (useVal (sz I)) (useVal 2)) fun den =>
  share (tabulate (fun i => gate (· / ·) (gate (· - ·) (useVal (rows i)) (useVal av))
      (useVal den))) fun u =>
  share (tabulate (fun i => gate (· + ·) (useVal (u i))
      (gate (· / ·) (useVal mean) (useVal 2)))) fun w =>
  share (tabulate (fun ij : I × I => mask ij.1 ij.2
      (gate (· - ·) (useVal (T ij.1 ij.2))
        (gate (· + ·) (useVal (w ij.1)) (useVal (w ij.2)))))) fun R =>
  useVal (u,R)

theorem prepared (T : Tab I) : (prepare T).1 = (eff T,flat (res T)) := rfl
theorem prep_cost (T : Tab I) : (prepare T).2 =
    4 * Fintype.card I ^ 2 + 5 * Fintype.card I + 4 := by
  simp only [prepare,share,gate,total,useVal,tabulate,mask,sum_const,card_univ,
    smul_eq_mul,Fintype.card_prod]
  ring

def zeroes (u : I → ℝ) := all (fun i => gate Eq (useVal (u i)) (useVal (0:ℝ)))
def signed (u : I → ℝ) (g : Equiv.Perm I) (t : ℝ) :=
  all (fun i => gate Eq (useVal (u (g i))) (gate (· * ·) (useVal t) (useVal (u i))))
def checkSigns (u : I → ℝ) (v : J → ℝ) (g : Equiv.Perm I) (h : Equiv.Perm J) :=
  gate Or (zeroes u) (gate Or (zeroes v)
    (gate Or (gate And (signed u g 1) (signed v h 1))
      (gate And (signed u g (-1)) (signed v h (-1)))))

theorem signed_spec (u : I → ℝ) (v : J → ℝ) (g : Equiv.Perm I) (h : Equiv.Perm J) :
    (checkSigns u v g h).1 ↔ Signs u v g h := by
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro (p|p)
    · exact ⟨1,.inl rfl,p⟩
    · exact ⟨-1,.inr rfl,p⟩
  · rintro ⟨t,(rfl|rfl),p⟩
    · exact Or.inl p
    · exact Or.inr p

theorem sign_cost (u : I → ℝ) (v : J → ℝ) (g : Equiv.Perm I) (h : Equiv.Perm J) :
    (checkSigns u v g h).2 = 8 * (Fintype.card I + Fintype.card J) + 5 := by
  simp only [checkSigns,zeroes,signed,all,gate,useVal,sum_const,card_univ,smul_eq_mul]
  ring

def test (T : Tab I) (U : Tab J) (g : Equiv.Perm I) (h : Equiv.Perm J) :=
  share (prepare T) fun a => share (prepare U) fun b =>
    gate And (checkSigns a.1 b.1 g h) (checkSigns a.2 b.2 (both g) (both h))

theorem cost (e : I ≃ J) (T : Tab I) (U : Tab J) (g : Equiv.Perm I) (h : Equiv.Perm J) :
    (test T U g h).2 = 24 * Fintype.card I ^ 2 + 26 * Fintype.card I + 19 := by
  simp only [test,share,gate,prep_cost,sign_cost,Fintype.card_prod,← Fintype.card_congr e]
  ring

theorem quadratic [LinearOrder I] (n : 4 ≤ Fintype.card I) (e : I ≃ J)
    {T : Tab I} {U : Tab J} (a : Good T) (b : Good U) (g : Equiv.Perm I) (h : Equiv.Perm J) :
    ((test T U g h).1 ↔ Preserves T U g h) ∧ (test T U g h).2 ≤ 32 * Fintype.card I ^ 2 := by
  constructor
  · simp only [test,share,gate,prepared,signed_spec,theorem1 n e a b]
  · rw [cost e]
    nlinarith
end Paired.Cost
#check @Paired.Cost.quadratic
#print axioms Paired.Cost.quadratic
#print axioms Paired.Cost.cost
