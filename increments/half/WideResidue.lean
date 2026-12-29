import Multipartite

/-! A whole window of bits in the connected count. In a sufficiently
wide complete multipartite core only its natural partition contributes
in the window, whatever the additional independent vertices do. -/
namespace OMA.S_half_connected_spanning_subgraphs.Multi
open SimpleGraph Finset Colors Stars
open scoped Classical
variable {n a b s k : ℕ} {c : Fin n → Fin a}

lemma next_cost (ha : a=2^s) : cost a = a-1 := by
  have hp := Nat.two_pow_pos s
  have h : a-1+1=2^s := by omega
  have hw := cost_peak h
  have he : cost (a-1+1) = s+cost (a-1) := by
    unfold cost
    rw [Nat.factorial_succ,Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
      Finsupp.add_apply,h,Nat.factorization_pow_self Nat.prime_two]
  rwa [show a-1+1=a by omega,add_comm,← hw] at he

theorem others (r : Fin n) (h : Wide c b) (ha : a=2^s) (hs : 0<s) (hb : 2*s ≤ b)
    (p : Partition n) (hn : p ≠ Setoid.ker c) :
    a-1 ≤ cost (blocks p-1) + internal (graph c) p := by
  have hp := pos_blocks p r
  have ha0 := Nat.two_pow_pos s
  by_cases ht : blocks p ≤ a
  · have hm : 1 ≤ misses c p := Nat.pos_of_ne_zero (fun he => hn (unique c p ht he))
    have hw := blocks_bound c p
    have hv := hit_bound h p
    have hu : s*misses c p ≤ internal (graph c) p := by
      have he := (Nat.mul_le_mul_right (misses c p) hb).trans hv
      rw [mul_assoc] at he
      omega
    have hd : s+misses c p ≤ internal (graph c) p+1 := by
      have h1 := Nat.le_mul_of_pos_right s hm
      have h₀ := Nat.mul_le_mul_right (misses c p-1) (show 1 ≤ s from hs)
      rw [one_mul,Nat.mul_sub,Nat.mul_one] at h₀
      omega
    have hh := cost_height (s:=s) (t:=blocks p-1) (by omega)
    by_cases he : blocks p=a
    · have h1 := cost_peak (k:=a-1) (s:=s) (by omega)
      rw [he]
      omega
    omega
  have hh := cost_mono (show a ≤ blocks p-1 by omega)
  rw [next_cost ha] at hh
  omega

theorem core_residue (r : Fin n) (h : Wide c b) (ha : a=2^s) (hs : 0<s) (hb : 2*s ≤ b)
    (S : Fans n k) :
    (connectingCount (Stars.attach (graph c) S):ℤ) ≡
      (-1:ℤ)^(a-1) * (a-1).factorial * (∏ i, (weight (Setoid.ker c) (S i):ℤ))
      [ZMOD (2:ℤ)^(a-1)] := by
  have hh := ker_size (many_labels h (by omega))
  have hu : term (graph c) S (Setoid.ker c) =
      (-1:ℤ)^(a-1) * (a-1).factorial * (∏ i, (weight (Setoid.ker c) (S i):ℤ)) := by
    unfold term
    rw [ker_edges,pow_zero,mul_one,hh]
  rw [formula r,← hu,← Finset.add_sum_erase univ _ (mem_univ (Setoid.ker c))]
  rw [Int.add_modEq_left_iff]
  apply Finset.dvd_sum
  intro p hp
  exact (pow_dvd_pow _ (others r h ha hs hb p (mem_erase.mp hp).1)).trans
    (term_cost _ _ _)

#print axioms next_cost
#print axioms others
#print axioms core_residue
end OMA.S_half_connected_spanning_subgraphs.Multi
