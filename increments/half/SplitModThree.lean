import RectangularSplit

/-! The normalized connected count at a graph split factors modulo three
through the two graphs with a marker vertex. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin k)}
variable {A : Finset (Fin n)} {B : Finset (Fin k)}

theorem split_integer (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin k))
    (A : Finset (Fin n)) (B : Finset (Fin k)) :
    12 * total (rectangle G H A B) =
      total G * (3*total H + 3*total (spoke H B)) +
        total (spoke G A) * (3*total H-total (spoke H B)) := by
  rw [rectangle_total,show total G=∑ c,weight G c from rfl,spoke_total G A,mul_sum,sum_mul,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [mul_left_comm (12:ℤ),boundary_average]
  ring

theorem split_score (a : Fin n) (b : Fin k) (G : SimpleGraph (Fin n))
    (H : SimpleGraph (Fin k)) (A : Finset (Fin n)) (B : Finset (Fin k)) :
    4*score (rectangle G H A B)+score (spoke G A)*score (spoke H B) =
      3*(score G * score H + score G * score (spoke H B) +
        score (spoke G A) * score H) := by
  have h := split_integer G H A B
  rw [three_score (Stars.old n k a),three_score a,three_score b,
    three_score (0:Fin (k+1)),three_score (0:Fin (n+1))] at h
  linarith

theorem split_mod (a : Fin n) (b : Fin k) (G : SimpleGraph (Fin n))
    (H : SimpleGraph (Fin k)) (A : Finset (Fin n)) (B : Finset (Fin k)) :
    normCount (rectangle G H A B) ≡ -(normCount (spoke G A)*normCount (spoke H B)) [ZMOD 3] := by
  refine (score_mod (Stars.old n k a) _).symm.trans (Int.ModEq.trans ?_
    ((score_mod 0 _).mul (score_mod 0 _)).neg)
  rw [Int.modEq_iff_dvd]
  refine ⟨score (rectangle G H A B) -
    (score G*score H+score G*score (spoke H B)+score (spoke G A)*score H),?_⟩
  linarith only [split_score a b G H A B]

theorem half_split_test (a : Fin n) (b : Fin k) (h : IsHalfConnected (rectangle G H A B)) :
    normCount (spoke G A)*normCount (spoke H B) ≡ 1 [ZMOD 3] := by
  have hh := (split_mod a b G H A B).symm.trans (half_mod _ h)
  simpa only [neg_neg] using hh.neg

theorem reject_marker (a : Fin n) (b : Fin k) (hz : 3 ∣ connectingCount (spoke G A)) :
    ¬IsHalfConnected (rectangle G H A B) := by
  intro hh
  have he : normCount (spoke G A) ≡ 0 [ZMOD 3] := by
    rw [Int.modEq_zero_iff_dvd,normCount]
    apply dvd_mul_of_dvd_right
    exact_mod_cast hz
  have ht := (he.mul_right (normCount (spoke H B))).symm.trans (half_split_test a b hh)
  rw [zero_mul] at ht
  exact (by decide : ¬(0:ℤ) ≡ 1 [ZMOD 3]) ht

#print axioms split_integer
#print axioms split_score
#print axioms split_mod
#print axioms half_split_test
#print axioms reject_marker
end OMA.S_half_connected_spanning_subgraphs.Phase
