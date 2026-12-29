import SegreChain
/-! The terminal ideal of the chain cannot be the only zero of fewer
than m+n−1 equations on the Segre cone. This step uses the strong
Nullstellensatz and Krull's height theorem. -/
noncomputable section
open MvPolynomial Set
namespace Qutrit.Segre
variable {K : Type} [Field K] {m n : ℕ}

abbrev toCone (K : Type) [Field K] (m n : ℕ) := (param K m n).rangeRestrict
abbrev vertex (K : Type) [Field K] (m n : ℕ) := primeAt K m n (m+n-1)

theorem at_zero (f : entries K m n) (h : toCone K m n f ∈ vertex K m n) :
    aeval (0 : Slots m n → K) f = 0 := by
  have ht : (aeval (0 : Vars m n → K)).comp (param K m n) =
      aeval (0 : Slots m n → K) := by
    ext i; simp [param]
  have hs : (aeval (0 : Vars m n → K)).comp (mask K m n (m+n-1)) =
      aeval (0 : Vars m n → K) := by
    ext i
    simp only [AlgHom.comp_apply,mask,aeval_X]
    split <;> simp
  change mask K m n (m+n-1) (param K m n f) = 0 at h
  rw [← ht,AlgHom.comp_apply,← hs,AlgHom.comp_apply,h,map_zero]

theorem no_only_vertex [IsAlgClosed K] {D : Ideal (CoordRing K m n)}
    (hd : D ≤ vertex K m n)
    (h : ∀ z ∈ zeroLocus K (D.comap (toCone K m n)), z = 0) :
    vertex K m n ∈ D.minimalPrimes := by
  refine ⟨⟨primeAt_prime ..,hd⟩,?_⟩
  intro p hp _ a ha
  obtain ⟨f,rfl⟩ := (param K m n).rangeRestrict_surjective a
  have hf : f ∈ (D.comap (toCone K m n)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=K)]
    intro z hz
    rw [h z hz]
    exact at_zero _ ha
  have hh : toCone K m n f ∈ D.radical := by
    obtain ⟨l,hl⟩ := Ideal.mem_radical_iff.mp hf
    exact Ideal.mem_radical_iff.mpr ⟨l,by rw [← map_pow]; exact hl⟩
  exact hp.1.radical_le_iff.mpr hp.2 hh

theorem section_nonzero [IsAlgClosed K] {L : Type} [Fintype L]
    (hm : 0 < m) (hn : 0 < n) (hc : Fintype.card L < m+n-1)
    (g : L → CoordRing K m n) (hg : ∀ i, g i ∈ vertex K m n) :
    ∃ z : Slots m n → K, z ≠ 0 ∧
      z ∈ zeroLocus K ((Ideal.span (range g)).comap (toCone K m n)) := by
  classical
  let _ : IsNoetherianRing (CoordRing K m n) :=
    isNoetherianRing_of_surjective _ _ (toCone K m n).toRingHom
      (param K m n).rangeRestrict_surjective
  by_contra! h
  have hd : Ideal.span (range g) ≤ vertex K m n := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hg i
  have hmin := no_only_vertex hd (fun z hz => by_contra fun hne => h z hne hz)
  have hu := Ideal.height_le_card_of_mem_minimalPrimes_span (finite_range g) hmin
  have he : ((m+n-1 : ℕ) : ℕ∞) ≤ ((range g).ncard : ℕ∞) :=
    (prime_height hm hn _ le_rfl).trans hu
  have he' : m+n-1 ≤ (range g).ncard := by exact_mod_cast he
  have hn' : (range g).ncard ≤ Fintype.card L := by
    rw [← image_univ,← Nat.card_eq_fintype_card,← Set.ncard_univ]
    exact Set.ncard_image_le
  exact hc.not_ge (he'.trans hn')

theorem minor_mem (i k : Fin m) (j l : Fin n) :
    toCone K m n (X (i,j)*X (k,l) - X (i,l)*X (k,j)) = 0 := by
  apply Subtype.ext
  change param K m n _ = 0
  simp [param]
  ring

theorem factored {D : Ideal (CoordRing K m n)} {z : Slots m n → K} (hne : z ≠ 0)
    (hz : z ∈ zeroLocus K (D.comap (toCone K m n))) :
    ∃ (a : Fin m → K) (b : Fin n → K), a ≠ 0 ∧ b ≠ 0 ∧ ∀ i j, z (i,j) = a i*b j := by
  obtain ⟨⟨k,l⟩,hn⟩ := Function.ne_iff.mp hne
  change z (k,l) ≠ 0 at hn
  refine ⟨fun i => z (i,l),fun j => z (k,j)/z (k,l),?_,?_,?_⟩
  · exact fun he => hn (congrFun he k)
  · intro he
    have hh : z (k,l)/z (k,l) = 0 := congrFun he l
    rw [div_self hn] at hh
    exact one_ne_zero hh
  · intro i j
    have hh := hz (X (i,j)*X (k,l) - X (i,l)*X (k,j))
      (show toCone K m n _ ∈ D by rw [minor_mem];exact D.zero_mem)
    simp only [map_sub,map_mul,aeval_X] at hh
    rw [← mul_div_assoc,eq_div_iff hn]
    exact sub_eq_zero.mp hh

#print axioms section_nonzero
#print axioms factored
end Qutrit.Segre
