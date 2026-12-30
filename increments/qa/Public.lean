import Threshold

noncomputable section
namespace Paired
variable {I J : Type} [Fintype I] [LinearOrder I] {A : Tab I} {B : Tab J}
def Q (A : Tab I) (B : Tab J) (p : I ≃ J) := ∑ i, ∑ j, if i < j then A i j * B (p i) (p j) else 0
def Preserves (A : Tab I) (B : Tab J) (g : Equiv.Perm I) (h : Equiv.Perm J) :=
  ∀ p : I ≃ J, Q A B ((g.symm.trans p).trans h) = Q A B p

theorem twice (a : Good A) (b : Good B) (p : I ≃ J) : value A B p = 2 * Q A B p := by
  let f (i j : I) := if i < j then A i j * B (p i) (p j) else 0
  have split (i j : I) : A i j * B (p i) (p j) = f i j + f j i := by
    rcases lt_trichotomy i j with lt|eq|gt
    · simp [f, lt, not_lt.mpr lt.le]
    · subst j; simp [f,a.diag]
    · simp only [f, if_neg (not_lt.mpr gt.le), if_pos gt, zero_add]
      rw [a.sym i j,b.sym (p i) (p j)]
  have flip : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  unfold value form
  simp only [split,Finset.sum_add_distrib,flip,two_mul]
  rfl

theorem original (a : Good A) (b : Good B) (g : Equiv.Perm I) (h : Equiv.Perm J) :
    Preserves A B g h ↔ Hold A B g h := by
  simp only [Preserves,Hold,twice a b,mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)]

variable [Fintype J]
theorem theorem1 (n : 4 ≤ Fintype.card I) (e : I ≃ J) (a : Good A) (b : Good B)
    (g : Equiv.Perm I) (h : Equiv.Perm J) :
    Preserves A B g h ↔ Signs (eff A) (eff B) g h ∧
      Signs (flat (res A)) (flat (res B)) (both g) (both h) :=
  (original a b g h).trans (criterion n e a b g h)

theorem theorem2 (n : 4 ≤ Fintype.card I) (e : I ≃ J) {u v : I} (a : Anchored A u v)
    (b : Good B) (nb : ¬AddTable B) (c : Largest A) (g : Equiv.Perm I) (h : Equiv.Perm J) :
    Preserves A B g h ↔ Fix A g ∧ Fix B h :=
  (original a.toGood b g h).trans (largest_class n e a b nb c)

theorem theorem3 {N : ℕ} {f : ℕ → ℝ} (n : N = 5 ∨ 7 ≤ N) (e : Fin N ≃ J)
    (d : Distinct N f) (ex : Extreme N f) (b : Good B) (nb : ¬AddTable B)
    (g : Equiv.Perm (Fin N)) (h : Equiv.Perm J) :
    Preserves (gcdTable N f) B g h ↔ FixGcd g ∧ Fix B h :=
  (original (gcdGood N f) b g h).trans (threshold n e d ex b nb g h)
end Paired
