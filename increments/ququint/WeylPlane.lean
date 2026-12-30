import WeylCertificates

/-!
# One exact exterior formula on a commuting plane
Liuning Peng (@Magicalliuning), with OpenAI Codex. The exterior contains the
identity. All data on the right of the expression for purity can be read there.
-/

open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
namespace QuquintMask
noncomputable section

def probe (ψ : F2 → ℂ) (A : Finset P4) (a : P4) : ℝ :=
  ∑ b ∈ univ \ A, cosine a b * weylPow ψ b

def exteriorMass (ψ : F2 → ℂ) (A : Finset P4) : ℝ :=
  25 - ∑ b ∈ univ \ A, weylPow ψ b

lemma exteriorMass_eq (ψ : F2 → ℂ) (hn : IsNormalized ψ) (A : Finset P4) :
    exteriorMass ψ A = ∑ a ∈ A, weylPow ψ a := by
  have h := sum_sdiff (subset_univ A) (f := weylPow ψ)
  rw [sum_weylPow_all ψ hn] at h
  unfold exteriorMass
  linarith only [h]

theorem probe_eq (ψ : F2 → ℂ) (hn : IsNormalized ψ) (A : Finset P4)
    (h : ∀ a ∈ A, ∀ b ∈ A, symp a b = 0) {a : P4} (ha : a ∈ A) :
    probe ψ A a = 25 * weylPow ψ a - exteriorMass ψ A := by
  have he : (∑ b ∈ A, cosine a b * weylPow ψ b) = ∑ b ∈ A, weylPow ψ b := by
    exact sum_congr rfl fun b hb => by rw [cosine, h a ha b hb, chi_zero_sg, Complex.one_re, one_mul]
  unfold probe
  rw [sum_sdiff_eq_sub (subset_univ A), he, real_dual, exteriorMass_eq ψ hn]

theorem plane_score (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (A : Finset P4) (hc : A.card = 24) (h : ∀ a ∈ A, ∀ b ∈ A, symp a b = 0) :
    15625 * purity ψ = 625 * (∑ b ∈ univ \ A, weylPow ψ b ^ 2) +
      (∑ a ∈ A, probe ψ A a ^ 2) + 26 * (exteriorMass ψ A) ^ 2 := by
  let q := exteriorMass ψ A
  have hq : (∑ a ∈ A, weylPow ψ a) = q := (exteriorMass_eq ψ hn A).symm
  have he (a : P4) (ha : a ∈ A) : probe ψ A a ^ 2 =
      625 * weylPow ψ a ^ 2 - (50*q) * weylPow ψ a + q ^ 2 := by
    rw [probe_eq ψ hn A h ha]
    unfold q
    ring
  have ht := sum_sdiff (subset_univ A) (f := fun a => weylPow ψ a ^ 2)
  rw [← purity_eq_weylPow] at ht
  rw [sum_congr rfl he, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    hq, sum_const, hc, nsmul_eq_mul]
  change _ = _ + 26 * q ^ 2
  push_cast
  linarith only [ht]

theorem plane_iff (ψ : F2 → ℂ) (hn : IsNormalized ψ) (Z : Finset P4)
    (hz : 0 ∈ Z) (hc : Z.card = 25) (h : ∀ a ∈ Z, ∀ b ∈ Z, symp a b = 0) :
    49 / 625 ≤ purity ψ ↔
      50 * exteriorMass ψ (Z.erase 0) ≤ 625 * (∑ b ∈ univ \ Z, (weylPow ψ b - 1/25) ^ 2) +
        (∑ a ∈ Z.erase 0, probe ψ (Z.erase 0) a ^ 2) + 26 * (exteriorMass ψ (Z.erase 0)) ^ 2 := by
  let A := Z.erase 0
  have hcard : A.card = 24 := by unfold A; rw [card_erase_of_mem hz, hc]
  have hC : ∀ a ∈ A, ∀ b ∈ A, symp a b = 0 :=
    fun a ha b hb => h a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
  have hT := plane_score ψ hn A hcard hC
  have ht : univ \ A = insert 0 (univ \ Z) := by
    ext x
    by_cases hx : x = 0 <;> simp [A,hx]
  have h0 : (0 : P4) ∉ univ \ Z := by simp [hz]
  have hq : exteriorMass ψ A = 24 - ∑ b ∈ univ \ Z, weylPow ψ b := by
    unfold exteriorMass
    rw [ht, sum_insert h0, weylPow_zero_eq_one ψ hn]
    ring
  rw [ht, sum_insert h0, weylPow_zero_eq_one ψ hn] at hT
  have hB : (univ \ Z).card = 600 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_P4,hc]
  have hV (b : P4) : (weylPow ψ b - 1/25) ^ 2 =
      weylPow ψ b ^ 2 - (2/25) * weylPow ψ b + 1/625 := by ring
  change 49 / 625 ≤ purity ψ ↔ 50 * exteriorMass ψ A ≤
    625 * (∑ b ∈ univ \ Z, (weylPow ψ b - 1/25) ^ 2) +
        (∑ a ∈ A, probe ψ A a ^ 2) + 26 * (exteriorMass ψ A) ^ 2
  simp_rw [hV, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, hB, nsmul_eq_mul]
  push_cast
  constructor <;> intro hle <;> linarith only [hT,hq,hle]

/-- An explicit maximizing vector computable from the exterior only. -/
def planeTest (ψ : F2 → ℂ) (A : Finset P4) (i : ↥A) : ℝ :=
  (probe ψ A i.val + 26 * exteriorMass ψ A) / 625

theorem optimal_plane_test (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (A : Finset P4) (hc : A.card = 24) (h : ∀ a ∈ A, ∀ b ∈ A, symp a b = 0) :
    score A (weylPow ψ) (planeTest ψ A) = 25 * purity ψ := by
  have he (i : ↥A) : planeTest ψ A i = (weylPow ψ i.val + exteriorMass ψ A) / 25 := by
    unfold planeTest
    rw [probe_eq ψ hn A h i.property]
    ring
  have ht (i : ↥A) : transfer A (planeTest ψ A) i = weylPow ψ i.val := by
    change 25 * planeTest ψ A i - (∑ j : ↥A, cosine i.val j.val * planeTest ψ A j) = _
    have hu (j : ↥A) : cosine i.val j.val = 1 := by
      rw [cosine,h i.val i.property j.val j.property,chi_zero_sg,Complex.one_re]
    simp_rw [hu, one_mul, he]
    rw [← sum_div, sum_add_distrib, sum_coe_sort A (weylPow ψ),
      sum_const, card_univ, Fintype.card_coe, hc, nsmul_eq_mul, ← exteriorMass_eq ψ hn]
    push_cast
    ring
  have hs := score_identity ψ A (planeTest ψ A)
  simp only [ht, sub_self, zero_pow (by decide : 2 ≠ 0), sum_const_zero, add_zero] at hs
  exact hs.symm

end
end QuquintMask
#print axioms QuquintMask.probe_eq
#print axioms QuquintMask.plane_score
#print axioms QuquintMask.plane_iff
#print axioms QuquintMask.optimal_plane_test
