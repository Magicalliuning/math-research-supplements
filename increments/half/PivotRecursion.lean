import Spoke

/-! Edge pivot in the unswapped convention of Arratia, Bollobás and
Sorkin. In this encoding the pivot vertices have labels 0 and 1. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}

def pair (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :=
  spoke (spoke G B) (insert 0 (push A))

def pivotBase (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :=
  toggle G (across A B)

def pivotPair (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :=
  pair (pivotBase G A B) A B

lemma pushed_color (A : Finset (Fin n)) (c : Fin n → Fin 3) (j : Fin 3) :
    color (extend j c) (insert 0 (push A))=bit j + color c A := by
  unfold color
  rw [sum_insert (push_zero A),extend_zero]
  exact congrArg _ (color_push A j c)

lemma two_total (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    total (pair G A B)=∑ c, weight G c * two (color c A) (color c B) := by
  rw [pair,spoke_total,sum_extend]
  apply sum_congr rfl
  intro c _
  simp only [spoke_weight,pushed_color,two,one,mul_sum,mul_assoc]

lemma pivot_weight (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) (c : Fin n → Fin 3) :
    weight (pivotBase G A B) c=weight G c*sign (color c A) (color c B) := by
  rw [pivotBase,weight_toggle,weight_across]

theorem delete_exact (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    total (pair G A B)+total (spoke G B)+total (spoke (pivotBase G A B) A) =
      3*total (pivotBase G A B) := by
  rw [two_total,spoke_total,spoke_total,total,← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro c _
  rw [pivot_weight]
  linarith only [congrArg (fun x : ℤ => weight G c*x)
    (local_elimination (color c A) (color c B))]

theorem pivot_exact (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    total (pair G A B) - total (pivotPair G A B) =
      -3*(total G-total (pivotBase G A B)) := by
  rw [pivotPair,two_total,two_total,total,total,← sum_sub_distrib,
    ← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro c _
  rw [pivot_weight]
  linarith only [congrArg (fun x : ℤ => weight G c*x)
    (local_pivot (color c A) (color c B))]

theorem delete_mod (a : Fin n) (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    normCount (pair G A B) + normCount (spoke G B) + normCount (spoke (pivotBase G A B) A)
      ≡ 0 [ZMOD 3] := by
  have hh := delete_exact G A B
  rw [three_score (0:Fin (n+2)),three_score (0:Fin (n+1)),three_score (0:Fin (n+1)),
    three_score a] at hh
  refine (((score_mod 0 _).symm.add (score_mod 0 _).symm).add
    (score_mod 0 _).symm).trans ?_
  rw [Int.modEq_zero_iff_dvd]
  exact ⟨score (pivotBase G A B),by linarith⟩

theorem pivot_mod (a : Fin n) (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    normCount (pair G A B) ≡ normCount (pivotPair G A B) [ZMOD 3] := by
  have hh := pivot_exact G A B
  rw [three_score (0:Fin (n+2)),three_score (0:Fin (n+2)),three_score a,three_score a] at hh
  refine (score_mod 0 _).symm.trans (Int.ModEq.trans ?_ (score_mod 0 _))
  rw [Int.modEq_iff_dvd]
  exact ⟨score G-score (pivotBase G A B),by linarith⟩

lemma half_mod (G : SimpleGraph (Fin n)) (h : IsHalfConnected G) :
    normCount G ≡ -1 [ZMOD 3] := by
  have he : 2*(connectingCount G:ℤ)=2^G.edgeSet.ncard := by
    unfold IsHalfConnected at h;exact_mod_cast h
  have hh : (-2:ℤ)^G.edgeSet.ncard ≡ 1 [ZMOD 3] := by
    simpa only [one_pow] using (show (-2:ℤ) ≡ 1 [ZMOD 3] by decide).pow G.edgeSet.ncard
  have ht : 2*normCount G ≡ 1 [ZMOD 3] := by
    rw [normCount,mul_left_comm,he,← mul_pow]
    exact hh
  rw [Int.ModEq] at ht ⊢
  omega

theorem half_deletion (a : Fin n) (h : IsHalfConnected (pair G A B)) :
    normCount (spoke G B)+normCount (spoke (pivotBase G A B) A) ≡ 1 [ZMOD 3] := by
  have hh := delete_mod a G A B
  have he := half_mod _ h
  rw [Int.ModEq] at hh he ⊢
  omega

#print axioms delete_exact
#print axioms pivot_exact
#print axioms delete_mod
#print axioms pivot_mod
#print axioms half_mod
#print axioms half_deletion
end OMA.S_half_connected_spanning_subgraphs.Phase
