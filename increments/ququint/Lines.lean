import PhaseArc
import HalfPlane

/-!
# Modulation estimates restricted to lines of shifts
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace QuquintAlignment
open OMA.S_two_ququint_maximal_stabilizer_entropy QuquintDeficit QuquintHalf Finset
noncomputable section

def ray (l : F2 → ZMod 5) := S.filter (fun x => l x = 0)
def pair : Finset F2 := S.filter (fun x => x 0 = 0 ∨ x 1 = 0)

lemma oneLine (ψ : F2 → ℂ) (hn : IsNormalized ψ) (l : F2 → ZMod 5)
    (hl : ∀ x u, l (x+u) = l x + l u) :
    (L ψ)^2/5-1 ≤ ∑ u ∈ ray l, B ψ u := by
  let r := fun x => ‖ψ x‖
  let t := fun j => ∑ x, if l x = j then r x else 0
  have hsum : (∑ j, t j) = L ψ := by
    unfold t
    rw [sum_comm]
    simp [r,L]
  have expand (j) : t j ^ 2 =
      ∑ x, ∑ y, if l x = j ∧ l y = j then r x * r y else 0 := by
    unfold t
    rw [pow_two,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : l x = j <;> by_cases k : l y = j <;> simp [h,k]
  have both : (∑ j, t j ^ 2) = ∑ x, ∑ y, if l y = l x then r x * r y else 0 := by
    simp_rw [expand]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_eq_single (l x)]
    · simp
    · intro j _ ne
      exact if_neg fun e => ne e.1.symm
    · simp
  have hx (u) : (if l u = 0 then B ψ u else 0) =
      ∑ x, if l u = 0 then r x * r (x+u) else 0 := by
    by_cases e : l u = 0
    · simp only [e,if_true,B,r]
      exact sum_congr rfl fun x _ => mul_comm _ _
    · simp [e]
  have eq : (∑ j, t j ^ 2) = ∑ u, if l u = 0 then B ψ u else 0 := by
    rw [both]
    simp_rw [hx]
    rw [sum_comm (s := univ) (t := univ) (f := fun u x => if l u = 0 then r x*r (x+u) else 0)]
    refine sum_congr rfl fun x _ => ?_
    symm
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun u => ?_
    simp [hl]
  have g : 0 ≤ ∑ j, (t j - L ψ / 5)^2 := by positivity
  have h (j) : (t j - L ψ / 5)^2 = t j ^ 2 - (2*L ψ/5)*t j + (L ψ/5)^2 := by ring
  simp_rw [h] at g
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,hsum,eq,sum_const,card_univ,ZMod.card,
      nsmul_eq_mul] at g
  have lz : l 0 = 0 := by simpa using (hl 0 0).symm
  have bz : B ψ 0 = 1 := by simpa [B,sq,IsNormalized] using hn
  rw [← add_sum_erase _ (fun u => if l u = 0 then B ψ u else 0) (mem_univ 0),
      if_pos lz,bz] at g
  unfold ray S
  rw [sum_filter]
  push_cast at g
  linarith only [g]

lemma pair_sum (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    2*((L ψ)^2/5-1) ≤ ∑ u ∈ pair, B ψ u := by
  let p := fun x : F2 => x 0
  let q := fun x : F2 => x 1
  have hu : pair = ray p ∪ ray q := by decide
  have hd : Disjoint (ray p) (ray q) := by decide
  rw [hu, sum_union hd]
  linarith only [oneLine ψ hn p (fun _ _ => rfl),oneLine ψ hn q (fun _ _ => rfl)]

lemma triple_sum (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    3*((L ψ)^2/5-1) ≤ ∑ u ∈ selected, B ψ u := by
  let l := fun x : F2 => x 0 - x 1
  have hu : selected = pair ∪ ray l := by decide
  have hd : Disjoint pair (ray l) := by decide
  rw [hu,sum_union hd]
  have h (x y) : l (x+y) = l x + l y := by simp [l]; ring
  linarith only [pair_sum ψ hn,oneLine ψ hn l h]

def On (ψ : F2 → ℂ) (A : Finset F2) (k : ℝ) :=
  ∃ f : F2 → F2, k * (∑ u ∈ A, (B ψ u)^2) ≤ ∑ u ∈ A, power ψ u (f u)

lemma squares (A : Finset F2) (f : F2 → ℝ) :
    (∑ x ∈ A, f x)^2 ≤ (A.card:ℝ) * ∑ x ∈ A, (f x)^2 := by
  simpa using (sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) f)

lemma lowerRows (ψ : F2 → ℂ) (A : Finset F2) (k : ℝ) (hk : 0 ≤ k)
    (h : On ψ A k) (a : ℝ) (ha : 0 ≤ a) :
    2*a*k*(∑ u ∈ A, B ψ u)^2 - (A.card:ℝ)^2*(a^2+2*a/25) ≤
      (A.card:ℝ) * ∑ u ∈ A, row ψ u := by
  obtain ⟨f,hf⟩ := h
  have b (u) : 2*a*power ψ u (f u) - (a^2+2*a/25) ≤ row ψ u := by
    apply le_trans _ (single_le_sum (s := univ) (f := fun v => (power ψ u v - 1/25)^2)
      (fun _ _ => sq_nonneg _) (mem_univ (f u)))
    nlinarith only [sq_nonneg (power ψ u (f u) - 1/25 - a)]
  have e := sum_le_sum (s := A) fun u _ => b u
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at e
  have g := mul_le_mul_of_nonneg_left (squares A (B ψ)) (show 0 ≤ 2*a*k by positivity)
  have m := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*a*(A.card:ℝ) by positivity)
  have t := mul_le_mul_of_nonneg_left e (show 0 ≤ (A.card:ℝ) by positivity)
  linarith only [g,m,t]

end
end QuquintAlignment
