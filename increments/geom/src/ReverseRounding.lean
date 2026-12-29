import DifferenceBound

/-!
Start with k+r units of vertex mass. If peeling k unit entries stops
one step early, round every leftover weight UP and use the reflected
barycentre of their deficits. This supplies an alternative prefix of
length k+d with positive residual mass d(d-r).
-/

noncomputable section
open MeasureTheory Set
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

variable {d k : ℕ} {K : Set (V d)} {A : Finset (V d)} {r : ℝ}

def PrefixAt (K : Set (V d)) (A : Finset (V d)) (k : ℕ) (r : ℝ) : Prop :=
  ∃ p : Fin k → V d, (∀ i, p i ∈ A) ∧ ∃ y ∈ K,
    (∑ i, p i) + r • y = ((k:ℝ)+r) • center K

lemma bary_mass (hk : Convex ℝ K) (z : Fin (d+1) → V d) (hz : ∀ i, z i ∈ K)
    (a : Fin (d+1) → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = r) (hr : 0 < r) :
    ∃ y ∈ K, r • y = ∑ i, a i • z i := by
  let w := fun i => a i / r
  have he : ∑ i, w i = 1 := by
    simp only [w,← Finset.sum_div,hs,div_self hr.ne']
  refine ⟨∑ i, w i • z i,hk.sum_mem (fun i _ => div_nonneg (ha i) hr.le)
    he (fun i _ => hz i),?_⟩
  simp only [Finset.smul_sum,smul_smul,w,mul_div_cancel₀ _ hr.ne']

lemma forward_or_reverse (hk : Convex ℝ K) (z : Fin (d+1) → V d) (hz : ∀ i, z i ∈ K)
    (hr : 0 < r) (hr' : r < d) (hb : (d:ℝ) < r+1)
    (k : ℕ) (a : Fin (d+1) → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = (k:ℝ) + r) :
    (∃ p : Fin k → V d, (∀ i, p i ∈ range z) ∧
      ∃ y ∈ K, (∑ i, p i) + r • y = ∑ i, a i • z i) ∨
    (∃ p : Fin (k+d) → V d, (∀ i, p i ∈ range z) ∧
      ∃ y ∈ K, (∑ i, p i) = (∑ i, a i • z i) + ((d:ℝ)-r) • y) := by
  induction k generalizing a with
  | zero =>
    obtain ⟨y,hy,he⟩ := bary_mass hk z hz a ha (by simpa using hs) hr
    exact Or.inl ⟨Fin.elim0,fun i => i.elim0,y,hy,by simpa using he⟩
  | succ k ih =>
    by_cases hex : ∃ j, 1 ≤ a j
    · obtain ⟨j,hj⟩ := hex
      let w := fun i => a i - if i = j then 1 else 0
      have hw (i) : 0 ≤ w i := by
        by_cases h : i = j
        · subst i; exact sub_nonneg.mpr (by simpa using hj)
        · simp [w,h,ha i]
      have hw' : (∑ i, w i) = (k:ℝ) + r := by
        simp [w,Finset.sum_sub_distrib,hs]
        ring
      have hz' : ∑ i, w i • z i = (∑ i, a i • z i) - z j := by
        simp [w,sub_smul,Finset.sum_sub_distrib,ite_smul]
      rcases ih w hw hw' with ⟨p,hp,y,hy,he⟩ | ⟨p,hp,y,hy,he⟩
      · left
        refine ⟨Fin.cons (z j) p,?_,y,hy,?_⟩
        · intro i
          refine Fin.cases ?_ (fun l => ?_) i
          · simp
          · simpa only [Fin.cons_succ] using hp l
        · rw [Fin.sum_univ_succ,Fin.cons_zero]
          simp only [Fin.cons_succ]
          rw [add_assoc,he,hz']
          abel
      · right
        rw [Nat.succ_add]
        refine ⟨Fin.cons (z j) p,?_,y,hy,?_⟩
        · intro i
          refine Fin.cases ?_ (fun l => ?_) i
          · simp
          · simpa only [Fin.cons_succ] using hp l
        · rw [Fin.sum_univ_succ,Fin.cons_zero]
          simp only [Fin.cons_succ]
          rw [he,hz']
          abel
    · push Not at hex
      have hl := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hex i)
      rw [hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
        Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one] at hl
      have hk0 : k = 0 := by
        by_contra hn
        have hp : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        linarith
      subst k
      right
      rw [Nat.succ_add,Nat.zero_add]
      let w := fun i => 1-a i
      have hw : ∑ i, w i = (d:ℝ) - r := by
        simp only [w,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul,mul_one,hs,Nat.cast_add,Nat.cast_one]
        ring
      obtain ⟨y,hy,he⟩ := bary_mass hk z hz w (fun i => sub_nonneg.mpr (hex i).le)
        hw (sub_pos.mpr hr')
      refine ⟨z,fun i => mem_range_self i,y,hy,?_⟩
      rw [he]
      simp only [w,sub_smul,one_smul,Finset.sum_sub_distrib,add_sub_cancel]

theorem alternate_prefix (hk : IsConvexBody K) (hd : 0 < d) (hA : ContactSet K A)
    (hr : 0 < r) (hr' : r < d) (hb : (d:ℝ) < r+1) (k : ℕ) :
    PrefixAt K A k r ∨ PrefixAt K A (k+d) ((d:ℝ)*(d-r)) := by
  have hne : (A : Set (V d)).Nonempty := by
    by_contra! he
    have h := hA.span
    rw [he,convexHull_empty] at h
    exact h
  obtain ⟨z,w,hz,hw,he⟩ := finite_hull
    (m := d+1) (by rw [finrank_euclideanSpace_fin]) hne hA.span
  have hsub : range z ⊆ (A : Set (V d)) := by
    rintro _ ⟨i,rfl⟩
    exact hz i
  let a := fun i => ((k:ℝ)+r) * w i
  have ha : ∑ i, a i = (k:ℝ) + r := by
    simp only [a,← Finset.mul_sum,hw.2,mul_one]
  have hz' : (∑ i, a i • z i) = ((k:ℝ)+r) • center K := by
    rw [← he,Finset.smul_sum]
    simp only [a,smul_smul]
  rcases forward_or_reverse hk.2.1 z (fun i => hA.inside (hz i)) hr hr' hb k a
    (fun i => mul_nonneg (by positivity) (hw.1 i)) ha with ⟨p,hp,y,hy,hs⟩|⟨p,hp,y,hy,hs⟩
  · exact Or.inl ⟨p,fun i => hsub (hp i),y,hy,hs.trans hz'⟩
  · right
    refine ⟨p,fun i => hsub (hp i),_,centroid_reflection hk hd hy,?_⟩
    have hd' : (d:ℝ) ≠ 0 := by positivity
    rw [hs,hz',smul_add,smul_smul,show (d:ℝ)*(d-r)*(d:ℝ)⁻¹ = (d:ℝ)-r by
      rw [mul_comm (d:ℝ),mul_assoc,mul_inv_cancel₀ hd',mul_one],smul_sub,Nat.cast_add]
    module

theorem PrefixAt.drop (h : PrefixAt K A (k+1) r) (hk : IsConvexBody K)
    (ha : (A : Set (V d)) ⊆ K) (hr : 0 ≤ r) : PrefixAt K A k (r+1) := by
  obtain ⟨p,hp,y,hy,hs⟩ := h
  let z := (1/(r+1)) • p 0 + (r/(r+1)) • y
  have hh : 0 < r+1 := by positivity
  have hz : z ∈ K := hk.2.1 (ha (hp 0)) hy (by positivity) (by positivity)
    (by rw [← add_div,add_comm 1,div_self hh.ne'])
  have he : (r+1) • z = p 0 + r • y := by
    unfold z
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ hh.ne',one_smul]
  refine ⟨fun i => p i.succ,fun i => hp _,z,hz,?_⟩
  rw [Fin.sum_univ_succ,Nat.cast_add,Nat.cast_one,add_comm (p 0)] at hs
  rw [he,← add_assoc,hs]
  congr 1
  ring

end Wang
