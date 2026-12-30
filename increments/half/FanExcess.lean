import FanCoverage
import IntegerArray

/-! A constraint on every individual solution of the integer equation from
R2.H2. It holds uniformly over the base edges and all multiplicities. -/
namespace OMA.S_half_connected_spanning_subgraphs.Reserve
open SimpleGraph Finset Stars FairStates Tune Arrays Bags
open scoped Classical
variable {n k t : ℕ} {U : Fans n k} {G : SimpleGraph (Fin n)}

lemma budget_le {a b : ℕ} (h : a≤b) : budget a a≤budget b b :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) h)

lemma fail_small {h : ℕ} (he : k+n≤2^(2*h)) :
    (k+n:ℝ)*step (3*h) ≤ step h := by
  have hs : (k+n:ℝ)≤2^(2*h) := by exact_mod_cast he
  refine (mul_le_mul_of_nonneg_right hs (step_pos _).le).trans_eq ?_
  unfold step
  rw [show 3*h=2*h+h by omega,pow_add,one_div_pow,one_div_pow]
  field_simp

lemma never_exceptional (U : Fans n k) (t : ℕ) (i : Fin k) : tip n k i∉exceptional U t := by
  intro he
  obtain ⟨x,_,hx⟩ := mem_map.mp he
  exact Stars.apart x i hx

theorem excess (hk : threshold t≤k) (hu : ∀ i, k < (U i).card)
    (hg : IsHalfConnected (Stars.attach G U)) : k+t+1<n := by
  by_contra! hn
  obtain ⟨h,hb,h1,h2,h3⟩ := tail_size hk hn
  have h4 : 2≤k := by omega
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  have hab : tip n k a ≠ tip n k b :=
    (tip n k).injective.ne (by simp [a,b])
  have hl := separation hg (never_exceptional U t a) (never_exceptional U t b) hab
  have hc : (exceptional U t).card ≤ t := by
    rw [exceptional,card_map]
    exact thin_card hn hu
  have hs := (step_mono (budget_le hc)).trans hl
  have hm := (risk G hn hu h1 h2 a).trans (fail_small h3)
  have hh : step h < step (budget t t) := by
    apply lt_of_le_of_lt (step_mono (Nat.succ_le_of_lt hb))
    rw [step_succ]
    linarith [step_pos (budget t t)]
  exact hh.not_ge (hs.trans hm)

theorem array_floor (hk : threshold t ≤ k) (E : Pairs n) (u : Bag n)
    (hn : 0<n) (he : loopless E) (hc : count u=k) (hu : ∀ S, u S ≠ 0 → k<S.card)
    (hit : 2*test E u=(n.factorial:ℤ)*2^(E.card+edges u)) : k+t+1<n := by
  obtain ⟨T,rfl⟩ := realize u hc
  have ht : ∀ i, k<(T i).card := (allowed_freq T (fun S => k<S.card)).mp hu
  let H := oldGraph E
  have hE : H.edgeSet=(E:Set (Sym2 (Fin n))) := actual he
  have hsize : (Stars.attach H T).edgeSet.ncard = E.card + edges (freq T) := by
    rw [size_value,hE,Set.ncard_coe_finset]
  rw [test_eq H E hE,← count_value ⟨0,hn⟩,← hsize,mul_left_comm] at hit
  have hf : (n.factorial:ℤ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hh := mul_left_cancel₀ hf hit
  exact excess (G:=H) hk ht (by unfold IsHalfConnected;exact_mod_cast hh)

#print axioms excess
#print axioms array_floor
end OMA.S_half_connected_spanning_subgraphs.Reserve
