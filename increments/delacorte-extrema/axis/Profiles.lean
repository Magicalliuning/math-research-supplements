import Frame9

/- Work with printed labels one through N. All off-diagonal gcd values
are at most N/2. A divisor through this bound has at least two multiples. -/
noncomputable section
namespace Paired
variable {N : ℕ}

def Profile (i j : Fin N) :=
  ∀ d : ℕ, 0 < d → d ≤ N / 2 → (d ∣ num i ↔ d ∣ num j)

theorem small_preserved {g : Equiv.Perm (Fin N)} (h : FixGcd g)
    (i : Fin N) (d : ℕ) (p : 0 < d) (b : d ≤ N / 2) (u : d ∣ num i) : d ∣ num (g i) := by
  have exists_other : ∃ j : Fin N, i ≠ j ∧ d ∣ num j := by
    by_cases hi : num i = d
    · obtain ⟨k,e⟩ := exists_num (N:=N) (k:=2*d) (by omega) (by omega)
      refine ⟨k,fun x => ?_,by rw [e]; exact dvd_mul_left _ _⟩
      rw [x,e] at hi;omega
    obtain ⟨k,e⟩ := exists_num p (show d ≤ N by omega)
    exact ⟨k,fun x => hi ((congrArg num x).trans e),by rw [e]⟩
  obtain ⟨j,ne,v⟩ := exists_other
  have dv : d ∣ gcdL i j := Nat.dvd_gcd u v
  rw [← h i j ne] at dv
  exact dv.trans (gcdL_left _ _)

theorem profile_iff (g : Equiv.Perm (Fin N)) :
    FixGcd g ↔ ∀ i, Profile i (g i) := by
  constructor
  · intro h i d p b
    have inv : FixGcd g.symm := by
      intro i j ne
      have q := h _ _ (g.symm.injective.ne ne)
      simpa only [Equiv.apply_symm_apply] using q.symm
    exact ⟨small_preserved h i d p b,fun u => by
      simpa only [Equiv.symm_apply_apply] using small_preserved inv (g i) d p b u⟩
  intro h i j ne
  have v := gcdL_le (g.injective.ne ne)
  have w := gcdL_le ne
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd ((h i _ (gcdL_pos _ _) v).mpr (gcdL_left _ _))
      ((h j _ (gcdL_pos _ _) v).mpr (gcdL_right _ _)))
    (Nat.dvd_gcd ((h i _ (gcdL_pos _ _) w).mp (gcdL_left _ _))
      ((h j _ (gcdL_pos _ _) w).mp (gcdL_right _ _)))

theorem fix_swap {i j : Fin N} (h : Profile i j) : FixGcd (Equiv.swap i j) := by
  apply (profile_iff _).mpr
  intro k
  by_cases a : k = i
  · rw [a,Equiv.swap_apply_left];exact h
  by_cases b : k = j
  · rw [b,Equiv.swap_apply_right];exact fun d p u => (h d p u).symm
  rw [Equiv.swap_apply_of_ne_of_ne a b]
  exact fun _ _ _ => Iff.rfl

end Paired

namespace DelacorteRadialBound
open Paired
variable {n : ℕ}

theorem profile_classification (hn : 3 ≤ n) (g : Equiv.Perm (Label n))
    (h : Equiv.Perm (Cell n)) :
    GridR1.Paired g h ↔ (∀ i, Profile i (g i)) ∧ GridR1.PreservesDistance h := by
  rw [GridR1.allOrders n hn,← profile_iff]
  rfl

theorem replace_equal (hn : 3 ≤ n) {i j : Label n} (p : Profile i j)
    (q : Label n ≃ Cell n) : siteScore ((Equiv.swap i j).trans q) = siteScore q := by
  have e := move_exact hn (Equiv.swap i j) (Equiv.refl _) (fix_swap p) (fun _ _ => rfl) q
  rw [Equiv.symm_swap] at e
  exact e

end DelacorteRadialBound
#print axioms Paired.profile_iff
#print axioms DelacorteRadialBound.profile_classification
#print axioms DelacorteRadialBound.replace_equal
