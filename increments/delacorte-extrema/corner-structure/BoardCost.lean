import OrbitCertificate

/- Exact bridge from the Delacorte natural score to the assignment
   objective, for all boards. The baseline is counted by ordered pairs. -/
noncomputable section
namespace PrimeExchange
open Finset DelacorteRadialBound DelacorteSparse
open OMA.R_oeis_a261177_R1_H1_R1_H4_R2
open scoped Classical

variable {n : ℕ}
abbrev Board (n : ℕ) := Label n ≃ Cell n

def weighted (a : ℕ → ℕ → ℤ) (b : Board n) : ℤ :=
  ∑ i, ∑ j, a (i.val+1) (j.val+1) * dst (b i) (b j)


def raw (b : Board n) := weighted (fun i j => ↑(Nat.gcd i j)) b

theorem twice (b : Board n) : 2 * (siteScore b : ℤ) = raw b := by
  let a (i j : Label n) := (Nat.gcd (i.val+1) (j.val+1) : ℤ) * dst (b i) (b j)
  let u (i j : Label n) := if i < j then a i j else 0
  have spl (i j : Label n) : a i j = u i j + u j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [u,h,not_lt.mpr h.le]
    · subst j; simp [u,a,dst]
    simp only [u,if_neg (not_lt.mpr h.le),if_pos h,zero_add]
    unfold a dst; rw [Nat.gcd_comm]; ring
  have even : raw b = 2 * (∑ i, ∑ j, u i j) := by
    have flip : (∑ i, ∑ j, u j i) = ∑ i, ∑ j, u i j := sum_comm
    change (∑ i, ∑ j, a i j) = _
    simp only [spl,sum_add_distrib,flip,two_mul]
  have pos : 0 ≤ raw b := by
    unfold raw weighted
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold dst; positivity
  rw [as_nat]
  change 2 * (((raw b).toNat / 2 : ℕ) : ℤ) = raw b
  omega

theorem decomposition (q : Board n) : 2*(siteScore q : ℤ) =
    fixedPart (restrict q) + 2 * ∑ i, profit (restrict q) i (matched q i) := by
  have ds (s t : Cells n) : D s t = D t s := by unfold D;ring
  have ind (i j : Fin (n*n)) (a : ¬composite i) (b : ¬composite j) (ij : i ≠ j) :
      W i j = 1 := by
    rcases not_not.mp a with a|a
    · simp [W,a]
    rcases not_not.mp b with b|b
    · simp [W,b]
    have ne : i.val+1 ≠ j.val+1 := fun u => ij (Fin.ext (Nat.succ.inj u))
    have w : Nat.gcd (i.val+1) (j.val+1) = 1 := (Nat.coprime_primes a b).mpr ne
    simp [W,w]
  have eq := expandPairs composite W D q (fun i j => by unfold W; rw [Nat.gcd_comm])
    ds (fun s => by simp [D]) ind
  change (∑ i, ∑ j, W i j * D (q i) (q j)) =
    fixedPart (restrict q) + 2 * ∑ i, profit (restrict q) i (matched q i) at eq
  exact (twice q).trans eq


end PrimeExchange
#print axioms PrimeExchange.twice
#print axioms PrimeExchange.decomposition
