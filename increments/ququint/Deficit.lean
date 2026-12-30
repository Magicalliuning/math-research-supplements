import Global

/-!
# Exact distance and simultaneous bounds at the two multiples of a direction
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
We use the parent R2.H1 proved by @longvvy, as replayed in ParentData.lean.
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
open OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H1
namespace QuquintDeficit
noncomputable section

def S := (univ : Finset F2).erase 0

def C (ψ : F2 → ℂ) (u : F2) := ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2

def G (ψ : F2 → ℂ) (u w : F2) :=
  ∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))

def d (ψ : F2 → ℂ) (u : F2) := C ψ u - ∑ w ∈ S, ‖G ψ u w‖

def residual (ψ : F2 → ℂ) :=
  (C ψ 0 - 49/625)^2 + 2 * (∑ u ∈ S, (C ψ u - 24/625)^2) +
  ∑ u ∈ S, ∑ w ∈ S, (‖G ψ u w‖ - 1/625)^2

lemma residual_nonneg (ψ) : 0 ≤ residual ψ := by unfold residual; positivity

lemma sizeS : S.card = 24 := by simp [S,F2,ZMod.card]

private lemma centered (g : F2 → ℝ) (a : ℝ) :
    (∑ u ∈ S, (g u - a)^2) =
    (∑ u ∈ S, g u ^ 2) - (2*a) * (∑ u ∈ S, g u) + 24*a^2 := by
  have hx (u) : (g u - a)^2 = g u ^ 2 - 2*a*g u + a^2 := by ring
  simp_rw [hx]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, sizeS]
  norm_num

theorem identity (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    purity ψ - 49/625 = residual ψ - 2/625 * ∑ u ∈ S, d ψ u := by
  have mass : (∑ u ∈ S, C ψ u) = 1 - C ψ 0 := (proof_H1 ψ hn).1
  have parts : purity ψ = C ψ 0 ^ 2 + 2 * (∑ u ∈ S, C ψ u ^ 2) +
      ∑ u ∈ S, ∑ w ∈ S, ‖G ψ u w‖^2 := (proof_H1 ψ hn).2
  have corr (u : F2) :
      (∑ w ∈ S, (‖G ψ u w‖ - 1/625)^2) =
        (∑ w ∈ S, ‖G ψ u w‖^2) - 2*(1/625)*(∑ w ∈ S, ‖G ψ u w‖) + 24*(1/625)^2 :=
    centered (fun w => ‖G ψ u w‖) _
  have lat : (∑ u ∈ S, d ψ u) = 1 - C ψ 0 - ∑ u ∈ S, ∑ w ∈ S, ‖G ψ u w‖ := by
    unfold d
    rw [sum_sub_distrib,mass]
  rw [parts, lat]
  unfold residual
  simp_rw [corr]
  rw [centered, mass, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, sizeS,
    nsmul_eq_mul]
  ring

theorem oneNorm (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (h : 1 - C ψ 0 ≤ ∑ u ∈ S, ∑ w ∈ S, ‖G ψ u w‖) :
    49/625 + residual ψ ≤ purity ψ := by
  have mass : (∑ u ∈ S, C ψ u) = 1 - C ψ 0 := (proof_H1 ψ hn).1
  have hx := identity ψ hn
  unfold d at hx
  rw [sum_sub_distrib, mass] at hx
  linarith

lemma twiceSum (f : F2 → ℝ) : (∑ u ∈ S, f (u+u)) = ∑ u ∈ S, f u := by
  have inj : Function.Injective (fun u : F2 => u+u) := by
    intro x y h
    funext i
    have aux : ∀ a b : ZMod 5, a+a=b+b → a=b := by decide
    exact aux _ _ (congrFun h i)
  have allsum : (∑ u : F2, f (u+u)) = ∑ u : F2, f u :=
    Fintype.sum_bijective _ (Finite.injective_iff_bijective.mp inj) _ _ fun _ => rfl
  unfold S
  rw [sum_erase_eq_sub (mem_univ 0),sum_erase_eq_sub (mem_univ 0),allsum,zero_add]

lemma even_C (ψ : F2 → ℂ) (u : F2) : C ψ (-u) = C ψ u := by
  refine Fintype.sum_equiv (Equiv.subRight u) _ _ fun x => ?_
  simp only [Equiv.subRight_apply, sub_add_cancel, ← sub_eq_add_neg, mul_comm]

lemma even_G (ψ : F2 → ℂ) (u w : F2) : G ψ (-u) w = star (G ψ u w) := by
  unfold G
  rw [star_sum]
  refine Fintype.sum_equiv (Equiv.subRight u) _ _ fun x => ?_
  simp only [Equiv.subRight_apply, sub_add_cancel, star_mul, star_star,
    show x - u + w = x + w + -u by abel,
    show x + -u = x-u by abel]
  ring_nf

lemma even_d (ψ : F2 → ℂ) (u : F2) : d ψ (-u) = d ψ u := by
  simp [d, even_G, even_C]

private lemma pairChoice (f : F2 → ℝ) (he : ∀ u, f (-u) = f u) :
    ∃ u ∈ S, (∑ x ∈ S, f x) ≤ 24*f u ∧
      (∑ x ∈ S, f x) ≤ 12*(f u + f (u+u)) := by
  have ne : S.Nonempty := card_pos.mp (by rw [sizeS]; norm_num)
  obtain ⟨u,hu,hm⟩ := S.exists_max_image (fun x => f x + f (x+x)) ne
  have h : (∑ x ∈ S, (f x + f (x+x))) ≤ ∑ _ ∈ S, (f u + f (u+u)) :=
    sum_le_sum fun x hx => hm x hx
  rw [sum_add_distrib, twiceSum, sum_const, sizeS, nsmul_eq_mul] at h
  norm_num at h
  by_cases ha : f (u+u) ≤ f u
  · exact ⟨u,hu,by linarith,by linarith⟩
  have h4 : u+u+(u+u) = -u := by
    funext i
    have aux : ∀ a : ZMod 5, a+a+(a+a) = -a := by decide
    exact aux (u i)
  have h2 : u+u ∈ S := by
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro e
    rw [e,zero_add] at h4
    exact (mem_erase.mp hu).1 (neg_eq_zero.mp h4.symm)
  refine ⟨u+u,h2,by linarith,?_⟩
  rw [h4,he]
  linarith

theorem deficitPair (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    let M := 625/48 * (49/625 - purity ψ + residual ψ)
    ∃ u ∈ S, M ≤ d ψ u ∧ 2*M ≤ d ψ u + d ψ (u+u) := by
  intro M
  obtain ⟨u,hu,h₁,h₂⟩ := pairChoice (d ψ) (even_d ψ)
  refine ⟨u, hu, ?_, ?_⟩ <;> unfold M <;> linarith only [h₁,h₂,identity ψ hn]

end
end QuquintDeficit
