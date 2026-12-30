import FullContact

/-!
The graph on K joining x,y when their sum completes a prefix from A
admits one common two-colouring off a null set. Use a barycentric
coordinate modulo one. Each allowed prefix gives the same reflection
on this circle, since the coordinate is integer-valued on A.
-/

noncomputable section
open MeasureTheory Set Filter
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

variable {d : ℕ} {K : Set (V d)} {A : Finset (V d)}

lemma level_null (l : V d →ᵃ[ℝ] ℝ) (hl : ∃ x y, l x ≠ l y) (b : ℝ) :
    volume {x | l x = b} = 0 := by
  let H := AffineSubspace.comap l (affineSpan ℝ {b})
  have he (x : V d) : x ∈ H ↔ l x = b := by
    unfold H
    rw [AffineSubspace.mem_comap]
    change l x ∈ (↑(affineSpan ℝ ({b} : Set ℝ)) : Set ℝ) ↔ _
    rw [AffineSubspace.coe_affineSpan_singleton ℝ ℝ]
    rfl
  have hne : H ≠ ⊤ := by
    intro ht
    obtain ⟨x,y,hxy⟩ := hl
    have h (p) : l p = b := (he p).mp (by rw [ht]; exact AffineSubspace.mem_top ℝ _ _)
    exact hxy ((h x).trans (h y).symm)
  exact measure_mono_null (fun x hx => (he x).mpr hx) (volume.addHaar_affineSubspace H hne)

lemma bicolour (l : V d →ᵃ[ℝ] ℝ) (hl : ∃ x y, l x ≠ l y)
    (hA : ∀ x ∈ A, l x = 0 ∨ l x = 1) (c : V d) (k : ℕ) :
    ∃ f : V d → ℝ, Continuous f ∧ (∀ᵐ x ∂volume, f x ≠ 0) ∧
      ∀ (p : Fin k → V d), (∀ i, p i ∈ A) →
        ∀ x, f ((k+2) • c - (∑ i, p i) - x) = -f x := by
  let b : ℝ := ((k:ℝ)+2) * l c / 2
  let f := fun x => Real.sin ((l x - b)*(2*Real.pi))
  have hf : Continuous f :=
    Real.continuous_sin.comp ((l.continuous_of_finiteDimensional.sub continuous_const).mul continuous_const)
  refine ⟨f,hf,?_,?_⟩
  · rw [ae_iff]
    apply measure_mono_null _ (measure_iUnion_null
      (fun j : ℤ => level_null l hl (b+(j:ℝ)/2)))
    intro x hx
    have ht : Real.sin ((l x - b)*(2*Real.pi)) = 0 := not_not.mp hx
    obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp ht
    have h := mul_right_cancel₀ Real.pi_ne_zero
      (show (j:ℝ)*Real.pi = ((l x - b)*2)*Real.pi by rw [hj,mul_assoc])
    exact mem_iUnion.mpr ⟨j,show l x = b+(j:ℝ)/2 by linarith⟩
  intro p hp x
  have hl' (z) : l z = l.linear z + l 0 := by
    simpa only [vadd_eq_add,add_zero] using l.map_vadd (0 : V d) z
  have hz (i) : ∃ j : ℕ, l (p i) = j := by
    rcases hA _ (hp i) with h|h
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩
  choose j hj using hz
  have hlin : (∑ i, l.linear (p i)) = ((∑ i, j i : ℕ) : ℝ) - k*l 0 := by
    have he (i) : l.linear (p i) = (j i:ℝ) - l 0 :=
      eq_sub_of_add_eq ((hl' _).symm.trans (hj i))
    simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_sum]
  have he : (l ((k+2) • c - (∑ i, p i) - x) - b)*(2*Real.pi) =
      -((l x-b)*(2*Real.pi)) - ((∑ i, j i : ℕ):ℝ)*(2*Real.pi) := by
    rw [hl' (_ - x),map_sub,map_sub,map_nsmul,map_sum,hlin,nsmul_eq_mul]
    unfold b
    rw [hl' c,hl' x,Nat.cast_add,Nat.cast_ofNat]
    ring
  unfold f
  rw [he,(Real.sin_periodic.nat_mul _).sub_eq,Real.sin_neg]

theorem InteriorSimplex.colour (h : InteriorSimplex K A) (hd : 0 < d) (k : ℕ) :
    ∃ f : V d → ℝ, Continuous f ∧ (∀ᵐ x ∂volume, f x ≠ 0) ∧
      ∀ (p : Fin k → V d), (∀ i, p i ∈ A) →
        ∀ x, f (remainder K p - x) = -f x := by
  classical
  have htop : affineSpan ℝ (range ((↑) : A → V d)) = ⊤ := by
    rw [Subtype.range_coe]
    exact affineSpan_eq_top_of_nonempty_interior ⟨_,h.strict⟩
  let b : AffineBasis A ℝ (V d) := ⟨Subtype.val,h.contact.independent,htop⟩
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_coe,h.full];omega)
  obtain ⟨i,j,hij⟩ := exists_pair_ne A
  apply bicolour (b.coord i) _ _ (center K) k
  · exact ⟨b i,b j,by simp [b.coord_apply,hij]⟩
  · intro x hx
    change b.coord i (b ⟨x,hx⟩) = 0 ∨ b.coord i (b ⟨x,hx⟩) = 1
    rw [b.coord_apply]
    split <;> simp

end Wang
