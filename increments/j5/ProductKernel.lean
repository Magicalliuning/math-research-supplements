import SegreSection

/-! Bipartite product kernel bound, following the projective dimension
argument of K. R. Parthasarathy, quant-ph/0405077. The proof works over
any algebraically closed field. -/
noncomputable section
open MvPolynomial Set
namespace Qutrit.Segre
variable {K : Type} [Field K] {m n : ℕ}

def linear (v : Slots m n → K) : entries K m n := ∑ p, C (v p) * X p

theorem form_zero (v : Slots m n → K) :
    toCone K m n (linear v) ∈ vertex K m n := by
  rw [linear,map_sum]
  apply Ideal.sum_mem
  rintro ⟨i,j⟩ _
  rw [map_mul]
  apply Ideal.mul_mem_left
  apply (in_prime_iff i j _).mpr
  right
  simp only [time]
  have hi := i.isLt
  omega

theorem product_kernel [IsAlgClosed K] {L : Type} [Fintype L]
    (hm : 0 < m) (hn : 0 < n) (hc : Fintype.card L < m+n-1)
    (v : L → Slots m n → K) :
    ∃ (a : Fin m → K) (b : Fin n → K), a ≠ 0 ∧ b ≠ 0 ∧
      ∀ l, ∑ p : Slots m n, v l p * (a p.1 * b p.2) = 0 := by
  let g : L → CoordRing K m n := fun l => toCone K m n (linear (v l))
  obtain ⟨z,hz,hg⟩ := section_nonzero hm hn hc g (fun i => form_zero (v i))
  obtain ⟨a,b,ha,hb,he⟩ := factored hz hg
  refine ⟨a,b,ha,hb,fun l => ?_⟩
  have hh := hg (linear (v l))
    (show g l ∈ Ideal.span (range g) from Ideal.subset_span (mem_range_self l))
  simp only [linear,map_sum,map_mul,aeval_C,aeval_X] at hh
  apply Eq.trans _ hh
  exact Finset.sum_congr rfl fun p _ => by rw [← he p.1 p.2]; rfl

#check product_kernel
#print axioms product_kernel
end Qutrit.Segre
