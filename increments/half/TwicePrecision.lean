import TwoFailures

/-! The original number of test copies supports twice as many low
digits. Two failed tests, or a factorial factor at the edge threshold,
give the improvement. -/
namespace OMA.S_half_connected_spanning_subgraphs.Tests
open SimpleGraph Finset Stars Colors Multi Bags
open scoped Classical
variable {n b K k r : ℕ} {c : Fin n → Fin 3} {f : Fin 3 → Fin n}

lemma four_tests (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (p : Partition n) (hn : p ≠ Setoid.ker c) (he : internal (graph c) p+1 < b) :
    4 ∣ testProduct c f p := by
  have hx := two_failures h hf (show Odd 3 from ⟨1,rfl⟩) (by decide) p hn he
  obtain ⟨x,_,i,hi⟩ := hx o
  obtain ⟨y,hy,j,hj⟩ := hx x
  let g := fun z : Fin n × Bool => weight p (probe c f z.1 z.2)
  have hv : (y,j) ∈ (univ : Finset (Fin n × Bool)).erase (x,i) :=
    mem_erase.mpr ⟨fun e => hy (Prod.mk.inj e).1,mem_univ _⟩
  change 2*2 ∣ ∏ z, g z
  rw [← Finset.mul_prod_erase univ g (mem_univ (x,i))]
  exact mul_dvd_mul hi (hj.trans (dvd_prod_of_mem g hv))

theorem full_cost (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2*K ≤ b) (p : Partition n) (hn : p ≠ Setoid.ker c) :
    (2:ℤ)^(2*K) ∣ coeff K c f p := by
  unfold coeff
  by_cases he : 2*K ≤ internal (graph c) p
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ he) _) _
  by_cases hc : internal (graph c) p+1 < b
  · apply dvd_mul_of_dvd_right
    rw [pow_mul]
    have hv : (2:ℤ)^2 ∣ (testProduct c f p:ℤ) := by
      rw [show (2:ℤ)^2=4 by decide]
      exact_mod_cast four_tests o h hf p hn hc
    exact pow_dvd_pow_of_dvd hv K
  have ht : 3 < blocks p := by
    by_contra! ht
    exact hn (rigid h (by omega) ht)
  have hv : (2:ℤ) ∣ ((blocks p-1).factorial:ℤ) := by
    exact_mod_cast Nat.dvd_factorial (by decide : 0 < 2) (show 2 ≤ blocks p-1 by omega)
  apply dvd_mul_of_dvd_left
  rw [show 2*K=internal (graph c) p+1 by omega,pow_succ']
  exact mul_dvd_mul (dvd_mul_of_dvd_right hv _) (dvd_refl _)

theorem twice_precision (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2*K ≤ b) (S : Fans n k) :
    connectingCount (Stars.attach (graph c) (batch K c f S)) ≡
      2*(testProduct c f (Setoid.ker c)^K * mass c S) [MOD 2^(2*K)] := by
  apply Int.natCast_modEq_iff.mp
  push_cast
  rw [formula o,← add_sum_erase univ _ (mem_univ (Setoid.ker c))]
  have hp : term (graph c) (batch K c f S) (Setoid.ker c) =
      2*((testProduct c f (Setoid.ker c):ℤ)^K * (mass c S:ℤ)) := by
    rw [term_batch,primary K hf,mul_assoc]
    unfold monomial mass W
    rw [Nat.cast_prod,aggregate_prod S (fun t => (weight (Setoid.ker c) t:ℤ))]
  rw [hp,Int.add_modEq_left_iff]
  apply dvd_sum
  intro p he
  rw [term_batch]
  exact dvd_mul_of_dvd_left (full_cost o h hf hb p (mem_erase.mp he).1) _

#print axioms four_tests
#print axioms full_cost
#print axioms twice_precision
end OMA.S_half_connected_spanning_subgraphs.Tests
