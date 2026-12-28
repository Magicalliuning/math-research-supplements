import Rank

noncomputable section
namespace Paired
open Module

theorem euclidean {N : ℕ} {f : ℕ → ℝ} {J E : Type} [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : N = 5 ∨ 7 ≤ N) (e : Fin N ≃ J) (d : Distinct N f) (ex : Extreme N f)
    {x : J → E} (inj : Function.Injective x) (big : finrank ℝ E + 2 < N)
    (g : Equiv.Perm (Fin N)) (h : Equiv.Perm J) :
    Preserves (gcdTable N f) (dist2 x) g h ↔ FixGcd g ∧ Fix (dist2 x) h := by
  apply theorem3 n e d ex (distGood x) _ g h
  apply nonadditive inj
  rwa [← Fintype.card_congr e,Fintype.card_fin]

end Paired
namespace GridR1
open Paired Module
/- Definitions copied from the original Delacorte R1Defs, 8b02b56.
Only the namespace is changed. No previous symmetry theorem is imported. -/
abbrev Label (n : ℕ) := Fin (n * n)
abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Layout (n : ℕ) := Label n ≃ Cell n

variable {n : ℕ}

def weight (i j : Label n) : ℤ := Nat.gcd (i.val + 1) (j.val + 1)

def X (a : Cell n) : ℤ := a.1.val
def Y (a : Cell n) : ℤ := a.2.val

def distSq (a b : Cell n) : ℤ :=
  (X a - X b)^2 + (Y a - Y b)^2

def score (p : Layout n) : ℤ :=
  ∑ i, ∑ j, if i < j then weight i j * distSq (p i) (p j) else 0

def Paired (g : Equiv.Perm (Label n)) (h : Equiv.Perm (Cell n)) : Prop :=
  ∀ p : Layout n, score ((g.symm.trans p).trans h) = score p

def PreservesGCD (g : Equiv.Perm (Label n)) : Prop :=
  ∀ i j : Label n, i ≠ j → Nat.gcd ((g i).val + 1) ((g j).val + 1) =
    Nat.gcd (i.val + 1) (j.val + 1)

def PreservesDistance (h : Equiv.Perm (Cell n)) : Prop :=
  ∀ a b : Cell n, distSq (h a) (h b) = distSq a b

/-- The precise target, also stated directly by the final theorem. -/
def AllOrders : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (g : Equiv.Perm (Label n)) (h : Equiv.Perm (Cell n)),
    Paired g h ↔ PreservesGCD g ∧ PreservesDistance h

def pt (c : Cell n) : EuclideanSpace ℝ (Fin 2) := !₂[(c.1.val : ℝ),(c.2.val : ℝ)]

theorem pt_inj : Function.Injective (pt (n:=n)) := by
  intro x y eq
  have p : (x.1.val : ℝ) = y.1.val := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) eq
  have q : (x.2.val : ℝ) = y.2.val := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) eq
  exact Prod.ext (Fin.ext (Nat.cast_injective p)) (Fin.ext (Nat.cast_injective q))

theorem distance (i j : Cell n) : dist2 pt i j = (distSq i j : ℝ) := by
  rw [dist2,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
  change ((i.1.val : ℝ) - j.1.val)^2 + ((i.2.val : ℝ) - j.2.val)^2 = _
  simp [distSq,X,Y]

theorem score_cast (p : Layout n) :
    Q (gcdTable (n*n) (fun i => i)) (dist2 pt) p = (score p : ℝ) := by
  unfold Q score
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases ij : i < j
  · simp [ij,gcdTable,ij.ne,distance,weight,gcdL,num]
  · simp [ij]

theorem via_gcd (n : ℕ) (hn : 3 ≤ n)
    (g : Equiv.Perm (Label n)) (h : Equiv.Perm (Cell n)) :
    Paired g h ↔ PreservesGCD g ∧ PreservesDistance h := by
  have r := euclidean (N:=n*n) (f := fun i => i) (Or.inr (by nlinarith))
    finProdFinEquiv.symm (fun _ _ _ _ eq => Nat.cast_injective eq)
    (Or.inl (fun _ hk _ => by simpa using (Nat.cast_lt (α:=ℝ)).mpr hk))
    pt_inj (by rw [finrank_euclideanSpace_fin]; nlinarith) g h
  unfold Preserves Fix at r
  simp only [score_cast,distance,Int.cast_inj] at r
  exact r

theorem allOrders : AllOrders := via_gcd
end GridR1
#check @Paired.euclidean
#check @GridR1.via_gcd
#print axioms Paired.euclidean
#print axioms GridR1.allOrders
#print axioms Paired.pair_bound
