import WeylCertificates

/-!
# When 600 nonidentity Weyl powers attain the common maximum
Liuning Peng (@Magicalliuning), with OpenAI Codex. No stationarity assumption.
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
namespace QuquintMask
noncomputable section

def nz : Finset P4 := univ.erase 0

def shortfall (ψ : F2 → ℂ) (b : ℝ) (x : P4) := b - weylPow ψ x

lemma total_shortfall (ψ : F2 → ℂ) (hn : IsNormalized ψ) (b : ℝ) :
    ∑ x ∈ nz, shortfall ψ b x = 24 * (26*b-1) := by
  unfold nz shortfall
  rw [sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ _), card_univ, card_P4,
    nsmul_eq_mul, sum_erase_eq_sub (mem_univ _), sum_weylPow_all ψ hn, weylPow_zero_eq_one ψ hn]
  norm_num
  ring

/-- The shortfalls from a common cap obey a nonnegative weighted commutation law. -/
theorem shortfall_balance (ψ : F2 → ℂ) (hn : IsNormalized ψ) (b : ℝ)
    (a : P4) (ha : a ≠ 0) :
    (∑ x ∈ nz, ker a x * shortfall ψ b x) = 25 * (26*b-1-shortfall ψ b a) := by
  have h0 : cosine a 0 = 1 := by simp [cosine,symp,dot,chi_zero_sg]
  have hcos : ∑ x ∈ nz, cosine a x = -1 := by
    unfold nz
    rw [sum_erase_eq_sub (mem_univ _), h0]
    have e := congrArg Complex.re (total a)
    rw [if_neg ha, Complex.zero_re, Complex.re_sum] at e
    change (∑ x, cosine a x) - 1 = -1
    unfold cosine
    rw [e,zero_sub]
  have hmul : (∑ x ∈ nz, cosine a x * weylPow ψ x) = 25 * weylPow ψ a - 1 := by
    unfold nz
    rw [sum_erase_eq_sub (mem_univ _), real_dual, h0, weylPow_zero_eq_one ψ hn, one_mul]
  have he (x : P4) : ker a x * shortfall ψ b x =
      shortfall ψ b x - b * cosine a x + cosine a x * weylPow ψ x := by
    unfold ker shortfall cosine
    ring
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hcos, hmul, total_shortfall ψ hn]
  unfold shortfall
  ring

theorem min_max (ψ : F2 → ℂ) (hn : IsNormalized ψ) (b : ℝ)
    (hb : ∀ x ≠ (0 : P4), weylPow ψ x ≤ b)
    (a : P4) (ha : a ≠ 0) :
    1 ≤ weylPow ψ a + 25 * b := by
  have h : 0 ≤ ∑ x ∈ nz, ker a x * shortfall ψ b x :=
    sum_nonneg fun x hx => mul_nonneg (ker_nonneg _ _) (sub_nonneg.mpr (hb x (mem_erase.mp hx).1))
  rw [shortfall_balance ψ hn b a ha, shortfall] at h
  linarith only [h]

theorem plateau (ψ : F2 → ℂ) (hn : IsNormalized ψ) (b : ℝ)
    (hb : ∀ x ≠ (0 : P4), weylPow ψ x ≤ b)
    (Z : Finset P4) (hz : 0 ∈ Z) (hc : Z.card = 25)
    (hout : ∀ x ∉ Z, weylPow ψ x = b) :
    (b = 1/26 ∧ ∀ x ≠ (0 : P4), weylPow ψ x = b) ∨
    (1/26 < b ∧ selfPolar Z ∧ ∀ x ∈ Z.erase 0, weylPow ψ x = 1-25*b) := by
  let A := Z.erase 0
  have hs : A ⊆ nz := fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ _⟩
  have hA : A.card = 24 := by unfold A; rw [card_erase_of_mem hz,hc]
  have he : ∑ x ∈ A, shortfall ψ b x = 24 * (26*b-1) := by
    rw [← total_shortfall ψ hn b]
    refine sum_subset hs fun x hx hnx => ?_
    have hnot : x ∉ Z := fun hxZ => hnx (mem_erase.mpr ⟨(mem_erase.mp hx).1,hxZ⟩)
    rw [shortfall,hout x hnot,sub_self]
  have hbound (x : P4) (hx : x ∈ A) : 0 ≤ 26*b-1-shortfall ψ b x := by
    have h := min_max ψ hn b hb x (mem_erase.mp hx).1
    unfold shortfall
    linarith only [h]
  have ht : ∑ x ∈ A, (26*b-1-shortfall ψ b x) = 0 := by
    rw [sum_sub_distrib,he,sum_const,hA,nsmul_eq_mul]
    push_cast; ring
  have eq := (sum_eq_zero_iff_of_nonneg hbound).mp ht
  have hi (x : P4) (hx : x ∈ A) : weylPow ψ x = 1-25*b := by
    have h := eq x hx
    unfold shortfall at h
    linarith only [h]
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by rw [hA]; norm_num)
  have hlow : 1/26 ≤ b := by
    linarith only [hb a (mem_erase.mp ha).1, hi a ha]
  rcases hlow.eq_or_lt with hflat|hstrict
  · refine Or.inl ⟨hflat.symm,fun x hx => ?_⟩
    by_cases hxZ : x ∈ Z
    · linarith only [hi x (mem_erase.mpr ⟨hx,hxZ⟩),hflat]
    · exact hout x hxZ
  refine Or.inr ⟨hstrict,selfPolar_of_commutes Z hc ?_,hi⟩
  intro x hx y hy
  by_cases hx0 : x = 0
  · simp [hx0,symp,dot]
  by_cases hy0 : y = 0
  · simp [hy0,symp,dot]
  have hsum := shortfall_balance ψ hn b x hx0
  rw [eq x (mem_erase.mpr ⟨hx0,hx⟩),mul_zero] at hsum
  have ht' : ker x y * shortfall ψ b y = 0 :=
    (sum_eq_zero_iff_of_nonneg (s := nz) (f := fun z => ker x z * shortfall ψ b z)
      (fun z hz' => mul_nonneg (ker_nonneg _ _) (sub_nonneg.mpr (hb z (mem_erase.mp hz').1)))).mp
      hsum y (mem_erase.mpr ⟨hy0,mem_univ _⟩)
  have hp : 0 < shortfall ψ b y := by
    rw [shortfall,hi y (mem_erase.mpr ⟨hy0,hy⟩)]
    linarith only [hstrict]
  by_contra h
  exact (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2/3) (ker_gap x y h)) hp).ne' ht'

end
end QuquintMask
#print axioms QuquintMask.shortfall_balance
#print axioms QuquintMask.min_max
#print axioms QuquintMask.plateau
