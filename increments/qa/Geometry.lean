import Center
noncomputable section
namespace Paired
open Module Finset Submodule
open scoped RealInnerProductSpace Classical
variable {I J : Type} [Fintype I] [Fintype J] {A : Tab I}
  {g : Equiv.Perm I} {h : Equiv.Perm J}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {x : J → E}

theorem res_positive (n : 2 * finrank ℝ E + 3 ≤ Fintype.card J)
    (inj : Function.Injective x) {t : ℝ} (ht : Sign t)
    (r : ∀ i j, res (dist2 x) (h i) (h j) = t * res (dist2 x) i j) : t = 1 := by
  rcases ht with e|e
  · exact e
  let c := fun i => z (dist2 x) (h i) + z (dist2 x) i
  have p (i j) (ij : i ≠ j) : dist2 (x ∘ h) i j + 1 * dist2 x i j = c i + c j := by
    have q := r i j
    rw [entry _ (h.injective.ne ij), entry _ ij, e] at q
    change dist2 x (h i) (h j) + _ = _
    unfold c
    linarith
  have u (i j) (a : c i = 0) (b : c j = 0) : i = j := by
    by_contra ij
    linarith [p i j ij,distPos inj ij,distPos (inj.comp h.injective) ij]
  have := pair_bound (x ∘ h) x 1 c p u
  omega

theorem comp_change (n : 2 * finrank ℝ E + 3 ≤ Fintype.card J)
    (e : I ≃ J) (a : Good A) (na : ¬AddTable A) (ua : Uneven A)
    (inj : Function.Injective x) (v : varied x)
    (p : Hold A (dist2 x) g h) (bad : ¬(Fix A g ∧ Fix (dist2 x) h)) :
    ∀ i j, i ≠ j → dist2 (x ∘ h) i j - dist2 x i j =
      -2 * eff (dist2 x) i + -2 * eff (dist2 x) j := by
  have m : 4 ≤ Fintype.card J := by
    obtain ⟨i,j,d⟩ := v
    have pos : 0 < finrank ℝ E := by
      have : Nontrivial E := ⟨x i,x j,fun q => d (by simp [radius,q])⟩
      exact finrank_pos
    omega
  have k := m
  rw [← Fintype.card_congr e] at k
  have b := distGood x
  obtain ⟨t,ht,r,s⟩ := res_sign k e a b p na (nonadditive inj (by omega))
  have et := res_positive n inj ht s
  subst t
  have f : Fix (res A) g := fun i j => (r i j).trans (one_mul _)
  have f' : Fix (res (dist2 x)) h := fun i j => (s i j).trans (one_mul _)
  obtain ⟨i,hi⟩ := ua.nonzero k
  obtain ⟨j,hj⟩ := ((uneven_dist m x).mpr v).nonzero m
  have sign := ((criterion k e a b g h).mp p).1
  rcases sign with u|u|⟨t,ht,u,w⟩
  · exact (hi (u i)).elim
  · exact (hj (u j)).elim
  rcases ht with rfl|rfl
  · exact (bad ⟨restore a f (fun i => (u i).trans (one_mul _)),
      restore b f' (fun i => (w i).trans (one_mul _))⟩).elim
  intro i j ij
  have q := f' i j
  rw [entry _ (h.injective.ne ij), entry _ ij,z,z,z,z,w,w] at q
  change dist2 x (h i) (h j) - _ = _
  linarith

def Restriction (x : J → E) :=
  Fintype.card J - 2 * finrank ℝ E ≤ numMid x ∧
  ∀ k, middle x k → Fintype.card J - numMid x ≤ 2 * (finrank ℝ E - affineDim x (middle x) k)

theorem restrict_of_change (n : 2 * finrank ℝ E + 3 ≤ Fintype.card J)
    (m : 4 ≤ Fintype.card J)
    (p : ∀ i j, i ≠ j → dist2 (x ∘ h) i j - dist2 x i j =
      -2 * eff (dist2 x) i + -2 * eff (dist2 x) j) : Restriction x := by
  let c := fun i => -2 * eff (dist2 x) i
  have pc (i) : middle x i ↔ c i = 0 := by simp [c,middle_iff m]
  have mid : ∃ i, middle x i := by
    by_contra! u
    have b := pair_bound (x ∘ h) x (-1) c
      (fun i j ij => by rw [neg_one_mul,← sub_eq_add_neg]; exact p i j ij)
      (fun i _ hi _ => (u i ((pc i).mpr hi)).elim)
    omega
  have q (k) (hk : middle x k) :
      Fintype.card J - numMid x + 2 * affineDim x (middle x) k ≤ 2 * finrank ℝ E :=
    gram_bound x (x ∘ h) c (middle x) pc p k hk
  obtain ⟨k,hk⟩ := mid
  constructor
  · have := q k hk; omega
  · intro i hi; have := q i hi; omega

variable [LinearOrder I]
theorem theorem4 (n : 2 * finrank ℝ E + 3 ≤ Fintype.card J)
    (e : I ≃ J) (a : Good A) (na : ¬AddTable A) (ua : Uneven A)
    (inj : Function.Injective x) (v : varied x)
    (p : Preserves A (dist2 x) g h) (bad : ¬(Fix A g ∧ Fix (dist2 x) h)) : Restriction x := by
  have m : 4 ≤ Fintype.card J := by
    obtain ⟨i,j,d⟩ := v
    have : Nontrivial E := ⟨x i,x j,fun q => d (by simp [radius,q])⟩
    have pos : 0 < finrank ℝ E := finrank_pos
    omega
  exact restrict_of_change n m (comp_change n e a na ua inj v ((original a (distGood x) g h).mp p) bad)
end Paired
