import Extremal

/-!
# Three projective directions in the selected window
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace QuquintHalf
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit
noncomputable section

def changeX (x : F2) : F2 := ![x 0 + x 1, 2*x 0 - x 1]
def changeV (x : F2) : F2 := ![2*x 0 + 4*x 1, 2*x 0 - 2*x 1]

lemma additive (x y : F2) : changeX (x+y) = changeX x + changeX y := by
  funext i
  fin_cases i <;> simp [changeX] <;> ring

lemma dual (x v : F2) : dot (changeV v) (changeX x) = dot v x := by
  simp [dot,changeX,changeV,Fin.sum_univ_two]
  have h : (5 : ZMod 5) = 0 := by decide
  linear_combination (v 0*x 0+v 1*x 1)*h

lemma bx : Function.Bijective changeX := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  have a := congrFun h 0
  have b := congrFun h 1
  simp [changeX] at a b
  have z : (5 : ZMod 5) = 0 := by decide
  funext i
  fin_cases i
  · change x 0 = y 0
    linear_combination 2*a+2*b-(x 0-y 0)*z
  · change x 1 = y 1
    linear_combination 4*a-2*b-(x 1-y 1)*z

lemma bv : Function.Bijective changeV := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  have a := congrFun h 0
  have b := congrFun h 1
  simp [changeV] at a b
  have z : (5 : ZMod 5) = 0 := by decide
  funext i
  fin_cases i
  · change x 0 = y 0
    linear_combination a+2*b-(x 0-y 0)*z
  · change x 1 = y 1
    linear_combination a-b-(x 1-y 1)*z

lemma transport (ψ : F2 → ℂ) (u v : F2) :
    power (ψ ∘ changeX) u v = power ψ (changeX u) (changeV v) := by
  unfold power
  congr 2
  refine Fintype.sum_bijective _ bx _ _ fun x => ?_
  simp only [Function.comp_apply, additive,dual]

lemma cTransport (ψ : F2 → ℂ) (u : F2) : C (ψ ∘ changeX) u = C ψ (changeX u) := by
  refine Fintype.sum_bijective _ bx _ _ fun x => ?_
  simp only [Function.comp_apply,additive]

lemma zeroX : changeX 0 = 0 := by funext i; fin_cases i <;> simp [changeX]

lemma onS (f : F2 → ℝ) : (∑ x ∈ S, f (changeX x)) = ∑ x ∈ S, f x := by
  unfold S
  rw [sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _),zeroX]
  exact congrArg (fun r => r - f 0) (Fintype.sum_bijective _ bx _ _ fun _ => rfl)

lemma sameWindow (ψ : F2 → ℂ) (hw : QuquintFrame.window ψ) :
    QuquintFrame.window (ψ ∘ changeX) := by
  let cond := fun z =>
    25 / 24 * (C z 0 - 1/13)^2 + (∑ u ∈ S, (C z u - (1-C z 0)/24)^2) < 6/105625
  change cond ψ at hw
  change cond (ψ ∘ changeX)
  unfold cond at *
  simp_rw [cTransport,zeroX]
  rw [onS (fun u => (C ψ u - (1-C ψ 0)/24)^2)]
  exact hw

def selected : Finset F2 :=
  S.filter (fun x => x 0 = 0 ∨ x 1 = 0 ∨ x 0 = x 1)

lemma sizeSelected : selected.card = 12 := by decide

lemma swapSides (u : F2) (hu : u ∈ S) : changeX u ∈ selected ↔ u ∉ selected := by
  have nz := (mem_erase.mp hu).1
  have hz : changeX u ≠ 0 := fun e => nz (bx.1 (e.trans zeroX.symm))
  have h : ∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      ((a+b = 0 ∨ 2*a-b = 0 ∨ a+b = 2*a-b) ↔ ¬(a=0 ∨ b=0 ∨ a=b)) := by decide
  have hab : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra! hn
    apply nz
    funext i
    fin_cases i
    · exact hn.1
    · exact hn.2
  have hx : changeX u ∈ S := mem_erase.mpr ⟨hz,mem_univ _⟩
  simp only [selected,mem_filter,hu,hx,true_and]
  exact h _ _ hab

def row (ψ : F2 → ℂ) (u : F2) := ∑ v, (power ψ u v - 1/25)^2
def halfSum (ψ : F2 → ℂ) := ∑ u ∈ selected, row ψ u

lemma halves (ψ : F2 → ℂ) :
    halfSum ψ + halfSum (ψ ∘ changeX) = ∑ u ∈ S, row ψ u := by
  have hr (u : F2) : row (ψ ∘ changeX) u = row ψ (changeX u) := by
    refine Fintype.sum_bijective _ bv _ _ fun v => ?_
    rw [transport]
  let pick := fun x : F2 => x 0 = (0 : ZMod 5) ∨ x 1 = 0 ∨ x 0 = x 1
  have ex : halfSum ψ = ∑ u ∈ S, if pick (changeX u) then row ψ (changeX u) else 0 := by
    rw [onS (fun v => if pick v then row ψ v else 0), ← sum_filter]
    rfl
  have ey : halfSum (ψ ∘ changeX) = ∑ u ∈ S, if pick u then row ψ (changeX u) else 0 := by
    unfold halfSum
    simp_rw [hr]
    rw [← sum_filter]
    rfl
  rw [ex,ey, ← sum_add_distrib, ← onS (row ψ)]
  refine sum_congr rfl fun u hu => ?_
  have hx : changeX u ∈ S := mem_erase.mpr ⟨fun e =>
    (mem_erase.mp hu).1 (bx.1 (e.trans zeroX.symm)),mem_univ _⟩
  have h : pick (changeX u) ↔ ¬pick u := by
    have t := swapSides u hu
    simp only [selected,mem_filter,hx,hu,true_and] at t
    exact t
  by_cases ha : pick u
  · rw [if_pos ha,if_neg (fun e => (h.mp e) ha),zero_add]
  · rw [if_neg ha,if_pos (h.mpr ha),add_zero]

lemma massPower (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    (∑ u, ∑ v, power ψ u v) = 25 := by
  have hr (u) : (∑ v, power ψ u v) = 25 * C ψ u := by
    let g := fun x => star (ψ (x+u)) * ψ x
    have hg (v) : power ψ u v = ‖QuquintFrame.freq g v‖^2 := by
      unfold power QuquintFrame.freq
      congr 2
      refine sum_congr rfl fun x _ => ?_
      unfold g
      ring
    simp_rw [hg]
    rw [QuquintFrame.parseval]
    simp [g,C,mul_pow]
  have sm : (∑ u ∈ S, C ψ u) = 1-C ψ 0 :=
    (OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H1.proof_H1 ψ hn).1
  simp_rw [hr]
  rw [← mul_sum, ← add_sum_erase _ (C ψ) (mem_univ (0:F2))]
  change 25 * (C ψ 0 + ∑ u ∈ S, C ψ u) = 25
  rw [sm]
  ring

lemma sumRow (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    (∑ u, row ψ u) = 25*purity ψ - 1 := by
  have e (u v) : (power ψ u v - 1 / 25)^2 =
      power ψ u v ^ 2 - (2/25)*power ψ u v + 1/625 := by ring
  have pp : purity ψ = (1/25) * ∑ u, ∑ v, power ψ u v ^ 2 := by
    unfold purity power
    simp_rw [← pow_mul]
  unfold row
  simp_rw [e, sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [massPower ψ hn,pp]
  simp only [sum_const,card_univ,show Fintype.card F2 = 25 by simp [F2,ZMod.card], nsmul_eq_mul]
  ring

def zeroCost (ψ : F2 → ℂ) :=
  ∑ v ∈ S, (power ψ 0 v - 1 / 25)^2

lemma decomposition (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    zeroCost ψ + halfSum ψ + halfSum (ψ ∘ changeX) = 25 * (purity ψ - 49/625) + 24/625 := by
  have e : power ψ 0 0 = 1 := by
    have hx (x : F2) : star (ψ (x+0)) * ω ^ (dot 0 x).val * ψ x =
        ((‖ψ x‖^2 : ℝ) : ℂ) := by
      simp only [dot,Pi.zero_apply,zero_mul,sum_const_zero,ZMod.val_zero,pow_zero,mul_one,add_zero]
      rw [mul_comm,Complex.star_def,Complex.mul_conj',Complex.ofReal_pow]
    unfold power
    simp_rw [hx]
    rw [← Complex.ofReal_sum,show ∑ x, ‖ψ x‖^2 = 1 from hn]
    simp
  have h := sumRow ψ hn
  rw [← add_sum_erase _ (row ψ) (mem_univ (0:F2))] at h
  have hr : row ψ 0 = (1 - 1/25)^2 + zeroCost ψ := by
    unfold row
    rw [← add_sum_erase _ _ (mem_univ (0:F2)),e]
    rfl
  rw [hr] at h
  rw [add_assoc,halves]
  unfold S at *
  linarith

/-- This three-line lower bound is a sufficient target on its own. -/
def ThreeLines : Prop :=
  ∀ ψ, IsNormalized ψ → QuquintFrame.window ψ → 12/625 ≤ halfSum ψ

theorem sharper (h : ThreeLines) (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hw : QuquintFrame.window ψ) :
    49/625 + zeroCost ψ / 25 ≤ purity ψ := by
  have hn' : IsNormalized (ψ ∘ changeX) := by
    unfold IsNormalized
    exact (Fintype.sum_bijective _ bx _ (fun x => ‖ψ x‖^2) fun _ => rfl).trans hn
  have h₁ := h ψ hn hw
  have h₂ := h _ hn' (sameWindow ψ hw)
  linarith only [decomposition ψ hn,h₁,h₂]

theorem sufficient (h : ThreeLines) :
    ∀ ψ, IsNormalized ψ → (49/625 : ℝ) ≤ purity ψ := by
  rw [QuquintMinimum.exact]
  rintro ⟨ψ,hs⟩
  have hn : 0 ≤ zeroCost ψ := by unfold zeroCost; positivity
  linarith only [sharper h ψ hs.unit hs.small,hs.below,hn]
end
end QuquintHalf
