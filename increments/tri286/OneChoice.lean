import Gate

/-! A width-one positive window in parity coordinates. The location m+1
cannot be discarded even when m is known to be free. -/
namespace Tri286.Gate
open OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1

theorem one_choice {r : ℕ → ℕ} {v n m d : ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (hd : 0 < d) (shape : n=m+2*d+1)
    (usedY : ∀ y < m, ∃ i < n, 2*r i-i=y)
    (usedP : ∀ p : ℕ, 0<p → p<d → ∃ i<n, r i+p=i)
    (freeP : ∀ i < n, r i+d≠i) :
    (r n < n ↔
      (∀ i < n, r i ≠ n-d) ∧ (∀ i < n, 2*r i-i ≠ m+1) ∧
      v ≤ a ((n-d)*(n-d)+n)) ∧ (r n < n → r n=n-d) := by
  have hn := (hr n).1
  have only (h : r n < n) : r n=n-d := by
    have h₁ : m ≤ 2*r n-n := by
      by_contra! bad
      obtain ⟨i,hi,he⟩ := usedY _ bad
      have := (hr i).1
      exact hi.ne (projection_inj_Y r hr i n (Or.inr (by omega)))
    have h₂ : d ≤ n-r n := by
      by_contra! bad
      obtain ⟨i,hi,he⟩ := usedP (n-r n) (by omega) bad
      exact hi.ne (projection_inj_Y r hr i n (Or.inl (by omega)))
    omega
  refine ⟨⟨?_,?_⟩,only⟩
  · intro h
    have eq := only h
    refine ⟨fun i hi e => hi.ne (row_inj_Y r hr (e.trans eq.symm)),?_,?_⟩
    · intro i hi e
      have := (hr i).1
      exact hi.ne (projection_inj_Y r hr i n (Or.inr (by omega)))
    rw [← eq,(hr n).2]
  rintro ⟨row,far,low⟩
  by_contra! miss
  obtain ⟨i,hi,h⟩ := earlier_Y r hr (n-d) n (by omega) (by omega) low
  have h₁ : i < n := by omega
  have := row i h₁
  have := far i h₁
  have := freeP i h₁
  omega

end Tri286.Gate
