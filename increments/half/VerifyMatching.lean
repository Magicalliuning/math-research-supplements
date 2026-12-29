import Alternating

namespace OMA.S_half_connected_spanning_subgraphs.Matching
open SimpleGraph Finset Equiv Equiv.Perm
open scoped Classical
variable {k n : ℕ} {H : SimpleGraph (Fin n)} {A : Labels k → Fin n} {B : Fin k → Fin n}

theorem centered (hk : 0 < k) (h : Ports H A B) (z : ℤ) :
    (∑ π : Order k, ε π * ((connectingCount (close H A B π) : ℤ) - z)) =
      index H A B * ((-1:ℤ)^k * k.factorial) := by
  have hn : (∑ π : Order k, ε π * z) = 0 :=
    right_cancel (fun _ => z) (Fin.succ_ne_zero (⟨0,hk⟩ : Fin k)) (fun _ => rfl)
  simp_rw [mul_sub]
  rw [sum_sub_distrib,hn,sub_zero]
  exact alternating_formula hk h

example (π : Order k) : IsHalfConnected (close H A B π) ↔
    2*{G : SimpleGraph (Fin n) | G ≤ close H A B π ∧ G.Connected}.ncard =
      2^(close H A B π).edgeSet.ncard := Iff.rfl

theorem half_test (hk : 0 < k) (h : Ports H A B) (π : Order k) :
    IsHalfConnected (close H A B π) ↔
    connectingCount (close H A B π) = 2^(k-1)*2^H.edgeSet.ncard := by
  unfold IsHalfConnected
  rw [same_size h π,show 2^k=2*2^(k-1) by rw [← pow_succ',Nat.sub_add_cancel hk],mul_assoc]
  exact Nat.mul_left_cancel_iff (by decide : 0<2)

#check alternating_formula
#check centered
#check half_test
#print axioms alternating_formula
#print axioms centered
#print axioms half_test
end OMA.S_half_connected_spanning_subgraphs.Matching
