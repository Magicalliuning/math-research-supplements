import LocalComplement

namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {G H : SimpleGraph (Fin n)}

lemma vanishes (G : SimpleGraph (Fin n)) :
    normCount G ≡ 0 [ZMOD 3] ↔ 3 ∣ connectingCount G := by
  rw [Int.modEq_zero_iff_dvd,normCount]
  refine ⟨fun h => ?_,fun h => dvd_mul_of_dvd_right (by exact_mod_cast h) _⟩
  have hh := dvd_mul_of_dvd_right h ((-1:ℤ)^G.edgeSet.ncard)
  rw [← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul] at hh
  exact_mod_cast hh

lemma half_nonzero (h : IsHalfConnected G) : ¬3∣connectingCount G := by
  intro he
  have ht := (half_mod G h).symm.trans ((vanishes G).mpr he)
  exact (by decide : ¬(-1:ℤ) ≡ 0 [ZMOD 3]) ht

lemma transport_zero (hn : 2≤n) (h : 3∣connectingCount G) (x : Fin n) :
    3∣connectingCount (localAt G x) := by
  rw [← vanishes]
  refine (local_mod _ hn x).trans ?_
  rw [← vanishes] at h
  simpa only [mul_zero] using h.mul_left ((-1:ℤ)^(G.degree x+1))

theorem local_iff (hn : 2≤n) (G : SimpleGraph (Fin n)) (x : Fin n) :
    3∣connectingCount (localAt G x) ↔ 3∣connectingCount G := by
  refine ⟨fun h => ?_,fun h => transport_zero hn h x⟩
  simpa only [local_twice] using transport_zero hn h x

noncomputable def sequence (G : SimpleGraph (Fin n)) : List (Fin n) → SimpleGraph (Fin n)
  | [] => G
  | x::t => sequence (localAt G x) t

theorem sequence_iff (hn : 2≤n) (G : SimpleGraph (Fin n)) (s : List (Fin n)) :
    3 ∣ connectingCount (sequence G s) ↔ 3 ∣ connectingCount G := by
  induction s generalizing G with
  | nil => rw [sequence]
  | cons x s ih => rw [sequence,ih,local_iff hn]

theorem class_excluded (hn : 2≤n) (G : SimpleGraph (Fin n)) (s : List (Fin n))
    (h : 3 ∣ connectingCount (sequence G s)) : ¬IsHalfConnected G :=
  fun hh => half_nonzero hh ((sequence_iff hn G s).mp h)

#print axioms local_iff
#print axioms sequence_iff
#print axioms class_excluded
end OMA.S_half_connected_spanning_subgraphs.Phase
