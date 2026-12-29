import PartialAlignment
import RowFormula

/-!
# Transport of the minimum-axis tests and simultaneous chart selection
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace QuquintBalance
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintMinimum QuquintHalf QuquintDeficit
noncomputable section

lemma perm (f : F2 → ℝ) (g : F2 → F2) (b : Function.Bijective g) (h0 : g 0 = 0) :
    (∑ u ∈ S, f (g u)) = ∑ u ∈ S, f u := by
  unfold S
  rw [sum_erase_eq_sub (mem_univ _), sum_erase_eq_sub (mem_univ _),h0]
  exact congrArg (fun x => x - f 0) (Fintype.sum_bijective _ b _ _ fun _ => rfl)

lemma conjugate (X Y : F2 → F2) (hx : Function.Bijective X) (h0 : X 0 = 0)
    (k0 : Y 0 = 0) (pair : ∀ x y, dot (Y y) (X x) = dot y x)
    (Q : F2 → F2) (h : sym Q) :
    ∃ Q', sym Q' ∧ ∀ x, Q' (X x) = Y (Q x) := by
  let e := Equiv.ofBijective X hx
  let T := fun x => Y (Q (e.symm x))
  have he (x) : T (X x) = Y (Q x) := by
    change Y (Q (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  refine ⟨T,⟨?_,?_⟩,he⟩
  · rw [← h0,he,h.1,k0,h0]
  · intro x y
    obtain ⟨a,rfl⟩ := hx.2 x
    obtain ⟨b,rfl⟩ := hx.2 y
    rw [he,he,pair,pair,h.2 a b]

lemma zeroV : changeV 0 = 0 := by funext i; fin_cases i <;> simp [changeV]
lemma subV (x y) : changeV (x-y) = changeV x - changeV y := by
  funext i
  fin_cases i <;> simp [changeV] <;> ring

lemma weight (ψ : F2 → ℂ) (u v : F2) :
    W (ψ ∘ changeX) u v = W ψ (changeX u) (changeV v) := by
  change (power (ψ ∘ changeX) u v - 1/26)^2 = (power ψ (changeX u) (changeV v) - 1/26)^2
  rw [transport]

lemma swapMin {ψ : F2 → ℂ} (h : Selected ψ) : Selected (ψ ∘ changeX) := by
  have axisEq : axis (ψ ∘ changeX) = axis ψ := by
    unfold axis
    simp_rw [weight,zeroX]
    exact perm (W ψ 0) changeV bv zeroV
  have hp : purity (ψ ∘ changeX) = purity ψ := by
    change (1/25:ℝ) * (∑ u, ∑ v, ‖∑ x, star ((ψ ∘ changeX) (x+u)) *
      ω ^ (dot v x).val * (ψ ∘ changeX) x‖ ^4) = _
    unfold purity
    congr 1
    refine Fintype.sum_bijective _ bx _ _ fun u => ?_
    refine Fintype.sum_bijective _ bv _ _ fun v => ?_
    have ht := congrArg (fun r : ℝ => r^2) (transport ψ u v)
    simpa only [power,← pow_mul] using ht
  have hn : IsNormalized (ψ ∘ changeX) :=
    (Fintype.sum_bijective _ bx (fun x => ‖(ψ ∘ changeX) x‖^2) (fun x => ‖ψ x‖^2)
      fun _ => rfl).trans h.unit
  refine ⟨hn,hp.trans_lt h.below,?_,sameWindow ψ h.small,?_,?_⟩
  · intro z
    rw [hp]
    exact h.least z
  · intro Q hQ
    obtain ⟨Q',hq,e⟩ := conjugate _ _ bx zeroX zeroV dual Q hQ
    rw [axisEq]
    apply (h.graph Q' hq).trans_eq
    exact (perm (fun x => W ψ x (Q' x)) changeX bx zeroX).symm.trans
      (sum_congr rfl fun x _ => by rw [e,weight])
  · intro Q R hQ hR
    have alt (x y) : dot (changeX y) (changeV x) = dot y x := by
      rw [show dot (changeX y) (changeV x) = dot (changeV x) (changeX y) by simp [dot,mul_comm],
        dual]
      simp [dot,mul_comm]
    obtain ⟨Q',hq,e⟩ := conjugate _ _ bv zeroV zeroX alt Q hQ
    obtain ⟨R',hr,g⟩ := conjugate _ _ bx zeroX zeroV dual R hR
    rw [axisEq]
    apply (h.twice Q' R' hq hr).trans_eq
    exact (perm (fun x => W ψ (Q' x) (R' (Q' x)-x)) changeV bv zeroV).symm.trans
      (sum_congr rfl fun x _ => by rw [e,g,weight,subV])

theorem chooseChart (z : F2 → ℂ) (hn : IsNormalized z) (hb : purity z < 49/625) :
    ∃ ψ, Selected ψ ∧ halfSum ψ < 12/625 := by
  obtain ⟨ψ,h⟩ := select z hn hb
  have e := decomposition ψ h.unit
  have non : 0 ≤ zeroCost ψ := by unfold zeroCost; positivity
  by_cases he : halfSum ψ < 12/625
  · exact ⟨ψ,h,he⟩
  exact ⟨_,swapMin h, by linarith only [he,e,non,h.below]⟩
end
end QuquintBalance
