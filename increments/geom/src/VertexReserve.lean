import FullContact

/- Pick k unit masses out of d+k units on at most d+1 vertices.
At each step the largest remaining weight is at least one. -/

noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace Wang
variable {d : ℕ} {K : Set (V d)} {A : Finset (V d)}

lemma peel_vertices (hk : Convex ℝ K) (hd : 0 < d) (z : Fin (d+1) → V d)
    (hz : ∀ i, z i ∈ K) (k : ℕ) (a : Fin (d+1) → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = (k:ℝ) + d) :
    ∃ p : Fin k → V d, (∀ i, p i ∈ range z) ∧
      ∃ y ∈ K, (∑ i, p i) + (d:ℝ) • y = ∑ i, a i • z i := by
  induction k generalizing a with
  | zero =>
    have hd' : (0:ℝ) < d := by positivity
    let u (i) := a i / d
    have he : ∑ i, u i = 1 := by
      simp only [u,← Finset.sum_div,hs,Nat.cast_zero,zero_add,div_self hd'.ne']
    refine ⟨Fin.elim0,fun i => i.elim0, ∑ i, u i • z i,
      hk.sum_mem (fun i _ => div_nonneg (ha i) hd'.le) he (fun i _ => hz i),?_⟩
    simp only [Finset.univ_eq_empty,Finset.sum_empty,zero_add,Finset.smul_sum,
      smul_smul,u,mul_div_cancel₀ _ hd'.ne']
  | succ k ih =>
    have hle : ∑ _ : Fin (d+1), (1:ℝ) ≤ ∑ i, a i := by
      rw [hs]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_one,Nat.cast_add,Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨j,_,hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle
    let w := fun i => a i - if i = j then 1 else 0
    have hw (i) : 0 ≤ w i := by
      by_cases h : i = j
      · subst i; exact sub_nonneg.mpr (by simpa using hj)
      · simp [w,h,ha i]
    have hw' : (∑ i, w i) = (k:ℝ) + d := by
      simp [w,Finset.sum_sub_distrib,hs]
      ring
    obtain ⟨p,hp,y,hy,he⟩ := ih w hw hw'
    have hz' : ∑ i, w i • z i = (∑ i, a i • z i) - z j := by
      simp [w,sub_smul,Finset.sum_sub_distrib,ite_smul]
    refine ⟨Fin.cons (z j) p,?_,y,hy,?_⟩
    · intro i
      refine Fin.cases ?_ (fun l => ?_) i
      · simp
      · simpa only [Fin.cons_succ] using hp l
    · rw [Fin.sum_univ_succ,Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [add_assoc,he,hz']
      abel

theorem reserve (hk : IsConvexBody K) (hd : 0 < d) (hA : ContactSet K A) (k : ℕ) :
    ∃ p : Fin k → V d, (∀ i, p i ∈ A) ∧ ∃ y ∈ K,
      (∑ i, p i) + (d:ℝ) • y = ((k:ℝ) + d) • center K := by
  have hne : (A : Set (V d)).Nonempty := by
    by_contra! he
    have h := hA.span
    rw [he,convexHull_empty] at h
    exact h
  obtain ⟨z,w,hz,hw,he⟩ := finite_hull
    (m := d+1) (by rw [finrank_euclideanSpace_fin]) hne hA.span
  let a := fun i => ((k:ℝ)+d) * w i
  have ha : ∑ i, a i = (k:ℝ) + d := by
    simp only [a,← Finset.mul_sum,hw.2,mul_one]
  obtain ⟨p,hp,y,hy,he'⟩ := peel_vertices hk.2.1 hd z (fun i => hA.inside (hz i))
    k a (fun i => mul_nonneg (by positivity) (hw.1 i)) ha
  refine ⟨p,?_,y,hy,?_⟩
  · intro i
    obtain ⟨j,hj⟩ := hp i
    rw [← hj]
    exact hz j
  · rw [he',← he,Finset.smul_sum]
    simp only [a,smul_smul]

end Wang
