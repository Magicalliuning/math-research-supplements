import ScreenInteger
import Arbitrary

/-!
A finite table of quadratic comparisons bounds every compatible height
by induction up a rooted map. The same table works for any tree.
-/
open V13.Orbit
namespace V13.Barrier

def edgeCheck (c a b : ℤ) : Bool :=
  decide (b^2+4*c < 0 ∨ (b ≤ 2*a ∧ c ≤ a*(a-b)))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def boundTest (C : ι → ι → ℤ) (A : ι → ℤ) :=
  decide (∀ i, 0 ≤ A i ∧ ∀ j, i ≠ j → edgeCheck (C i j) (A i) (A j) = true)

def cannotLeave (C : ι → ι → ℤ) (A : ι → ℤ) (i : ι) :=
  decide (∀ j, i ≠ j → (A j)^2+4*C i j < 0)

noncomputable section

def steps {ι : Type} (C : ι → ι → ℤ) (t : ι → ℝ) (r : ι) (p : ι → ι) :=
  ∀ i, i ≠ r → t i * (t i-t (p i)) ≤ C i (p i)

theorem transfer {a b c : ℤ} {x y : ℝ} (check : edgeCheck c a b = true)
    (non : 0 ≤ a) (le : y ≤ (b:ℝ)) (step : x*(x-y) ≤ c) : x ≤ (a:ℝ) := by
  by_contra! gt
  have p : 0 < x := lt_of_le_of_lt (by exact_mod_cast non) gt
  have h : x*(x-(b:ℝ)) ≤ c :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left le x) p.le).trans step
  unfold edgeCheck at check
  rcases of_decide_eq_true check with neg|⟨small,cap⟩
  · have e : (b:ℝ)^2+4*c < 0 := by exact_mod_cast neg
    linarith only [h,e,sq_nonneg (2*x-b)]
  have e : (b:ℝ) ≤ 2*a := by exact_mod_cast small
  have f : (c:ℝ) ≤ a*((a:ℝ)-b) := by exact_mod_cast cap
  have z : 0 < x+a-b := by linarith only [gt,e]
  linarith only [mul_pos (sub_pos.mpr gt) z,h,f]

variable {C : ι → ι → ℤ} {t : ι → ℝ} {r : ι} {p : ι → ι} {A : ι → ℤ}

theorem upper (tree : rooted r p) (s : steps C t r p)
    (test : boundTest C A = true) (seed : t r ≤ A r) (i : ι) : t i ≤ A i := by
  have ok := of_decide_eq_true test
  obtain ⟨rank,down⟩ := tree
  induction i using (measure rank).wf.induction with
  | h i ih =>
    by_cases e : i=r
    · rw [e];exact seed
    have l := down i e
    have n : i ≠ p i := by intro eq;rw [← eq] at l;exact lt_irrefl _ l
    exact transfer ((ok i).2 _ n) (ok i).1 (ih _ l) (s i e)

theorem negative (tree : rooted r p) (s : steps C t r p)
    (test : boundTest C A = true) (seed : 0 ≤ t r) (i : ι) : -t i ≤ A i := by
  have z : steps C (fun j => -t j) r p := by
    intro j n
    dsimp only
    linarith only [s j n]
  have p : 0 ≤ (A r:ℝ) := by exact_mod_cast (of_decide_eq_true test r).1
  exact upper tree z test ((neg_nonpos.mpr seed).trans p) i

theorem absolute (tree : rooted r p) (s : steps C t r p)
    (test : boundTest C A = true) (seed : |t r| ≤ A r) (i : ι) : |t i| ≤ A i := by
  have z : steps C (fun j => |t j|) r p := by
    intro j n
    dsimp only
    rw [mul_sub,← sq,sq_abs,← abs_mul]
    linarith only [s j n,le_abs_self (t j*t (p j))]
  exact upper tree z test seed i

theorem blocked (tree : rooted r p) (s : steps C t r p) (test : boundTest C A = true)
    (seed : |t r| ≤ A r) {i : ι} (n : i ≠ r) (bad : cannotLeave C A i = true) : False := by
  obtain ⟨rank,down⟩ := tree
  have ne : i ≠ p i := by
    have l := down i n
    intro eq;rw [← eq] at l;exact lt_irrefl _ l
  have ub := absolute ⟨rank,down⟩ s test seed (p i)
  have sqr := pow_le_pow_left₀ (abs_nonneg _) ub 2
  rw [sq_abs] at sqr
  have small : (A (p i):ℝ)^2+4*C i (p i) < 0 := by
    exact_mod_cast of_decide_eq_true bad (p i) ne
  linarith only [s i n,sqr,small,sq_nonneg (2*t i-t (p i))]

end
end V13.Barrier
#print axioms V13.Barrier.transfer
#print axioms V13.Barrier.negative
#print axioms V13.Barrier.absolute
#print axioms V13.Barrier.blocked
