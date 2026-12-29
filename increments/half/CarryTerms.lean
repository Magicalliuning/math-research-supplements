import BagReduction

/-! Retain the signed integer correction from every other partition.
The division is exact term by term under the test hypotheses. -/
namespace OMA.S_half_connected_spanning_subgraphs.Bags
open SimpleGraph Stars Tests Colors Multi Finset
open scoped Classical
variable {n b d k r K : ℕ} {c : Fin n → Fin 3} {f : Fin 3 → Fin n}

noncomputable def monomial (p : Partition n) (u : Bag n) : ℤ :=
  ∏ S, (weight p S:ℤ) ^ u S

noncomputable def coeff (K : ℕ) (c : Fin n → Fin 3) (f : Fin 3 → Fin n)
    (p : Partition n) : ℤ :=
  (-1:ℤ)^(blocks p-1) * (blocks p-1).factorial * 2^internal (graph c) p *
    (testProduct c f p:ℤ)^K

noncomputable def residual (K : ℕ) (c : Fin n → Fin 3) (f : Fin 3 → Fin n)
    (u : Bag n) : ℤ :=
  ∑ p ∈ univ.erase (Setoid.ker c), (coeff K c f p / 2^K) * monomial p u

noncomputable def value (K : ℕ) (c : Fin n → Fin 3) (f : Fin 3 → Fin n) (u : Bag n) : ℤ :=
  2 * (testProduct c f (Setoid.ker c):ℤ)^K * monomial (Setoid.ker c) u +
    2^K * residual K c f u

lemma term_batch (K : ℕ) (c : Fin n → Fin 3) (f : Fin 3 → Fin n)
    (T : Fans n k) (p : Partition n) :
    term (graph c) (batch K c f T) p = coeff K c f p * monomial p (freq T) := by
  unfold term coeff monomial testProduct
  rw [batch_prod K c f _ (fun S => (weight p S:ℤ)),Nat.cast_prod,
    aggregate_prod T (fun S => (weight p S:ℤ))]
  simp only [mul_assoc]

theorem exact_division (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2*K ≤ b) (p : Partition n) (hn : p ≠ Setoid.ker c) :
    (2:ℤ)^K ∣ coeff K c f p := by
  let T : Fans n 0 := fun _ => ∅
  have hh := other_term h hf hb p hn T
  rw [term_batch] at hh
  have hm : monomial p (freq T) = 1 := by simp [monomial,freq]
  rwa [hm,mul_one] at hh

lemma primary (K : ℕ) (hf : Function.RightInverse f c) :
    coeff K c f (Setoid.ker c) = 2*(testProduct c f (Setoid.ker c):ℤ)^K := by
  unfold coeff
  rw [ker_size hf.surjective,ker_edges,pow_zero,mul_one]
  rw [show (-1:ℤ)^(3-1)*(↑(3-1 : ℕ).factorial:ℤ) = 2 by decide]

theorem evaluate (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2*K ≤ b) (T : Fans n r) (U : Fans n k) :
    (connectingCount (assembled K c f T U):ℤ) = value K c f (freq T+freq U) := by
  unfold assembled value residual
  rw [formula o,← add_sum_erase univ _ (mem_univ (Setoid.ker c))]
  rw [term_batch,primary K hf,freq_stack,mul_sum]
  apply congrArg (2 * (testProduct c f (Setoid.ker c):ℤ)^K * monomial (Setoid.ker c) (freq T+freq U) + ·)
  apply sum_congr rfl
  intro p hp
  rw [term_batch,freq_stack,← mul_assoc,Int.mul_ediv_cancel'
    (exact_division h hf hb p (mem_erase.mp hp).1)]

def testEdges (K : ℕ) (c : Fin n → Fin 3) (f : Fin 3 → Fin n) :=
  K * ∑ z : Fin n × Bool, (probe c f z.1 z.2).card

theorem assembled_size (K : ℕ) (c : Fin n → Fin 3) (f : Fin 3 → Fin n)
    (T : Fans n r) (U : Fans n k) :
    (assembled K c f T U).edgeSet.ncard =
      (graph c).edgeSet.ncard + (testEdges K c f + edges (freq T+freq U)) := by
  apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
  dsimp only [assembled]
  unfold testEdges
  rw [total,batch_prod K c f _ (fun S => (2:ℕ)^S.card),prod_pow_eq_pow_sum,
      prod_pow_eq_pow_sum,aggregate (stack T U) Finset.card,freq_stack,
      ← pow_mul,mul_comm _ K,← pow_add,← pow_add]
  rfl

#print axioms exact_division
#print axioms evaluate
#print axioms assembled_size
end OMA.S_half_connected_spanning_subgraphs.Bags
