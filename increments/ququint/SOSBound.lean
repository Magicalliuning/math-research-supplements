import SOSGrid

/-!
# A phase-independent certificate at the prescribed magnitudes
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit QuquintCoarse
open QuquintAlignment OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H1
namespace QuquintSOS
noncomputable section

lemma account (ξ : F2 → ℂ) (rs : List Block) (hr : ∀ r ∈ rs, rowOK r) :
    (rs.map (collectedPower (ξ ∘ loc))).sum =
      291^4 * ((rs.flatMap orbit).map (R (phased ξ))).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,
        mul_add,term_eq ξ r (hr r (by simp)),orbit_val]
    rw [ih (fun i hi => hr i (List.mem_cons_of_mem _ hi))]

lemma cut (ψ : F2 → ℂ) (ts : List (F2 × F2)) (hn : ts.Nodup)
    (hs : ∀ t ∈ ts, t.1 ≠ 0 ∧ t.2 ≠ 0) :
    (ts.map (R ψ)).sum ≤ off ψ := by
  have sub : ts.toFinset ⊆ S ×ˢ S := by
    intro t ht
    obtain ⟨h1,h2⟩ := hs t (List.mem_toFinset.mp ht)
    exact mem_product.mpr ⟨mem_erase.mpr ⟨h1,mem_univ _⟩,mem_erase.mpr ⟨h2,mem_univ _⟩⟩
  rw [← List.sum_toFinset _ hn]
  apply (sum_le_sum_of_subset_of_nonneg (f := R ψ) sub (fun _ _ _ => sq_nonneg _)).trans_eq
  rw [sum_product]
  rfl

lemma certified (ξ : F2 → ℂ) (hξ : ∀ x, ‖ξ x‖ = 1) (rs : List Block)
    (hr : ∀ r ∈ rs, rowOK r) (hn : (rs.flatMap orbit).Nodup)
    (hs : ∀ t ∈ rs.flatMap orbit, t.1 ≠ 0 ∧ t.2 ≠ 0) :
    (lower (allTerms rs):ℝ) ≤ 1000000 * (291^4 * off (phased ξ)) := by
  have h := certificate (ξ ∘ loc) (fun i => hξ _) rs
  rw [account ξ rs hr] at h
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (cut _ _ hn hs) (by norm_num)) (by norm_num))

lemma axis_int :
    (colI (values 4) 0)^2 + 2 * (∑ u ∈ S, colI (values 4) u ^ 2) = 552071581 := by
  decide +kernel

lemma base_identity :
    (C plus 0)^2 + 2 * (∑ u ∈ S, C plus u ^ 2) = 552071581/291^4 := by
  have eq : (C plus 0)^2 + 2 * (∑ u ∈ S, C plus u ^ 2) =
      (((colI (values 4) 0)^2 + 2*(∑ u ∈ S, colI (values 4) u ^ 2) : ℤ) : ℝ)/291^4 := by
    unfold plus
    rw [Int.cast_add,Int.cast_mul,Int.cast_sum,add_div,mul_div_assoc,sum_div]
    congr 1
    · rw [col]
      push_cast
      ring
    · rw [Int.cast_ofNat]
      congr 1
      refine sum_congr rfl fun u _ => ?_
      rw [col]
      push_cast
      ring
  rw [eq,axis_int]
  norm_num

theorem split (ψ : F2 → ℂ) (h : ∀ x, ‖ψ x‖ = ‖plus x‖) :
    IsNormalized ψ ∧ purity ψ = 552071581/291^4 + off ψ := by
  have hn : IsNormalized ψ := by
    unfold IsNormalized
    simp_rw [h]
    exact unitA
  have hc : C ψ = C plus := by funext x; unfold C; simp_rw [h]
  refine ⟨hn,?_⟩
  have sub : purity ψ = (C ψ 0)^2 + 2*(∑ u ∈ S, C ψ u ^ 2) + off ψ := (proof_H1 ψ hn).2
  rw [sub,hc,base_identity]

lemma represent (ψ : F2 → ℂ) (h : ∀ x, ‖ψ x‖ = ‖plus x‖) :
    ∃ ξ : F2 → ℂ, (∀ x, ‖ξ x‖ = 1) ∧ ψ = phased ξ := by
  let ξ := fun x => if plus x = 0 then (1:ℂ) else ψ x / plus x
  refine ⟨ξ,?_,?_⟩
  · intro x
    unfold ξ
    split
    · exact norm_one
    next hx => rw [norm_div,h,div_self (norm_ne_zero_iff.mpr hx)]
  · funext x
    unfold phased ξ
    split
    next hx =>
      have hz := h x
      rw [hx,norm_zero,norm_eq_zero] at hz
      simp [hz,hx]
    next hx => rw [mul_div_cancel₀ _ hx]

end
end QuquintSOS
