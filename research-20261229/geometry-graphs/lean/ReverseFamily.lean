import ReverseTangent

/-! A family of subcubes, of full-open rank fixed across that family.
No disjointness between the subcubes is assumed. -/
noncomputable section
open Finset FairCube
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n : ℕ} {F R : Edges n} {k : ℕ} {ι : Type*}

def copies (T : Finset ι) (P : ι → Edges n) (X : Edges n) :=
  ∑ i ∈ T, inside (P i) X

def yieldAt (k : ℕ) (j : ℕ) (X : Edges n) :=
  (reverseBase j)^(regions X).card / (reverseBase j)^k

lemma one_inside (s : Fin n) (h : R ⊆ F) (hr : (regions R).card = k) (j : ℕ)
    (x : ℝ) (hx : 0 ≤ x) :
    ((j:ℝ)+1)*x^j*avg F ∅ (inside R) ≤
      avg F ∅ (fun X => inside R X*yieldAt k j X) +
      (j:ℝ)*x^(j+1)*avg F ∅ (fun X => inside R X*level components k X) := by
  have hq : 0 < reverseBase j := by linarith only [reverse_ge j]
  have ht : components (∅ ∪ R) ≤ k := by simp [components,hr]
  have hh := reverse_moment s R ∅ j k ht
  rw [empty_union,hr] at hh
  have hm : 1 ≤ (avg R ∅ (level components k))^j * avg R ∅ (yieldAt k j) := by
    have he : avg R ∅ (yieldAt k j) =
        avg R ∅ (fun X => (reverseBase j)^(regions X).card) / (reverseBase j)^k := by
      simp only [avg,yieldAt,div_eq_mul_inv,← sum_mul]
      ring
    rw [he,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact hh
  have ha := inv_tangent (lower fun _ _ => level_nn _ _ _) hx hm
  rw [restrict_avg h,restrict_avg h]
  linarith only [mul_le_mul_of_nonneg_right ha (inside_pos F R).le]

lemma avg_many {E : Type*} [DecidableEq E] (F : Finset E) (T : Finset ι)
    (a : ι → Finset E → ℝ) :
    avg F ∅ (fun X => ∑ i ∈ T, a i X) = ∑ i ∈ T, avg F ∅ (a i) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

lemma copies_id (F : Edges n) (T : Finset ι) (P : ι → Edges n) (a : Edges n → ℝ) :
    avg F ∅ (fun X => copies T P X * a X) =
      ∑ i ∈ T, avg F ∅ (fun X => inside (P i) X * a X) := by
  simp only [copies,sum_mul]
  exact avg_many F T fun i X => inside (P i) X * a X

lemma hits_pos (s : Fin n) (T : Finset ι) (P : ι → Edges n) (ht : T.Nonempty)
    (hf : ∀ i ∈ T, P i ⊆ F) (hr : ∀ i ∈ T, (regions (P i)).card = k) :
    0 < avg F ∅ (fun X => copies T P X * level components k X) := by
  rw [copies_id]
  apply sum_pos _ ht
  intro i hi
  rw [restrict_avg (hf i hi)]
  apply mul_pos (inside_pos _ _)
  have hm := reverse_moment s (P i) ∅ 1 k (by simp [components,hr i hi])
  apply lt_of_le_of_ne (lower fun _ _ => level_nn _ _ _)
  intro he
  have hq : 0 < reverseBase 1 := by norm_num [reverseBase]
  rw [← he,pow_one,zero_mul] at hm
  exact not_lt_of_ge hm (by positivity)

theorem family_power (s : Fin n) (T : Finset ι) (P : ι → Edges n)
    (hf : ∀ i ∈ T, P i ⊆ F) (hr : ∀ i ∈ T, (regions (P i)).card = k) (j : ℕ) :
    (avg F ∅ (copies T P))^(j+1) ≤
      (avg F ∅ (fun X => copies T P X * level components k X))^j *
      avg F ∅ (fun X => copies T P X * yieldAt k j X) := by
  rcases T.eq_empty_or_nonempty with h|h
  · subst T
    unfold copies
    simp
  apply dual_pow _ (hits_pos s T P h hf hr)
  · intro x hx
    have hp := sum_le_sum (s := T) (fun i hi => one_inside s (hf i hi) (hr i hi) j x hx)
    rw [← mul_sum,sum_add_distrib,← mul_sum,← copies_id,← copies_id] at hp
    have he : avg F ∅ (copies T P) = ∑ i ∈ T, avg F ∅ (inside (P i)) :=
      avg_many F T fun i => inside (P i)
    rwa [he]
  exact lower fun _ _ => sum_nonneg fun _ _ => by unfold inside mark; split <;> norm_num

#print axioms one_inside
#print axioms family_power
end OMA.S_half_connected_spanning_subgraphs.CutFlower
