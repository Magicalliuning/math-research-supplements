import PeakPair

/-!
# One-line energy lower bound via peaks of two distinct shifts
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit QuquintAlignment
namespace QuquintPeak
noncomputable section

def concentrated (ψ : F2 → ℂ) (u : F2) : Prop :=
  ∀ w ∈ S, (9/10:ℝ) * ∑ x, ‖star (ψ (x+w+u)) * ψ (x+w) *
    (ψ (x+u) * star (ψ x))‖^2 ≤ ‖G ψ u w‖^2

def probs (ψ : F2 → ℂ) := fun x => ‖ψ x‖^2
def rowE (ψ : F2 → ℂ) (u : F2) := ∑ w ∈ S, ‖G ψ u w‖^2

lemma moment (ψ : F2 → ℂ) (u) (h : concentrated ψ u) (a)
    (ha : maxOn (probs ψ) u a) :
    9/10 * (C ψ u^2 - a*C ψ u) ≤ rowE ψ u := by
  let q := fun x => ‖ψ (x+u)‖^2 * ‖ψ x‖^2
  have sum : (∑ x, q x) = C ψ u := rfl
  have bound (x) : q x ≤ a := (mul_comm _ _).trans_le (ha.2 x)
  have corr (w) : 9/10 * (∑ x, q (x+w)*q x) ≤ ‖G ψ u w‖^2 := by
    by_cases hw : w=0
    · subst w
      rw [G_zero,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      have hq : ∀ x, 0 ≤ q x := fun _ => by unfold q; positivity
      have eq : (∑ x, q (x+0)*q x) ≤ C ψ u * C ψ u := by
        rw [← sum, mul_sum]
        refine sum_le_sum fun x hx => ?_
        rw [add_zero]
        exact mul_le_mul_of_nonneg_right (single_le_sum (f := q) (fun _ _ => hq _) hx) (hq _)
      nlinarith only [eq,sq_nonneg (C ψ u)]
    · have e := h w (mem_erase.mpr ⟨hw,mem_univ _⟩)
      simp only [norm_mul,norm_star,mul_pow] at e
      unfold q
      exact e
  have l : (∑ w, ∑ x, q (x+w)*q x) = C ψ u^2 := by
    rw [sum_comm,← sum,pow_two,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft x) _ q fun _ => rfl
  have t : (∑ x, q (x+0)*q x) ≤ a*C ψ u := by
    rw [← sum,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [add_zero]
    exact mul_le_mul_of_nonneg_right (bound x) (by unfold q; positivity)
  have e := sum_le_sum (s := S) fun w _ => corr w
  rw [← mul_sum,S,sum_erase_eq_sub (mem_univ _),l] at e
  unfold rowE S
  linarith only [t,e]

lemma complete (s t c H : ℝ)
    (caseH : H = 21/40*c - 99/20000 ∨ H = c/2+s-1/12) :
    13/12*(c-1/25)*(37/325-c) + 1/50000 ≤
      2*(s-(1-c)/12)^2+2*t^2+9/10*(s^2+t^2-(s+t)*H) := by
  rcases caseH with rfl|rfl
  · linarith only [sq_nonneg (s-167/6960*c-197327/3480000),
      sq_nonneg (t-189/2320*c+891/1160000),
      sq_nonneg (c-140573003/1498218500)]
  · linarith only [sq_nonneg (s-9/40*t-7/240*c-31/480),
      sq_nonneg (t-381/4478*c+27/8956),sq_nonneg (c-26941/288901)]

lemma scalar (x y c a b V E : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (peak : a+b ≤ 21/40*c-99/20000 ∨ a+b ≤ c/2+(x+y)-1/12)
    (hv : 4*((x-(1-c)/24)^2+(y-(1-c)/24)^2) ≤ V)
    (he : 2*(9/10*(x^2-a*x) + 9/10*(y^2-b*y)) ≤ E) :
    13/12*(c-1/25)*(37/325-c)+1/50000 ≤ V + E := by
  obtain ⟨H,h1,h2⟩ : ∃ H, (H=21/40*c-99/20000 ∨ H=c/2+(x+y)-1/12) ∧ a+b ≤ H := by
    rcases peak with k|k
    · exact ⟨_,Or.inl rfl,k⟩
    · exact ⟨_,Or.inr rfl,k⟩
  rcases le_total x y with h|h
  · linarith only [complete (x+y) (y-x) c H h1,he,hv,
      mul_le_mul_of_nonneg_right h2 hy, mul_le_mul_of_nonneg_left h ha]
  · linarith only [complete (x+y) (x-y) c H h1,he,hv,
      mul_le_mul_of_nonneg_right h2 hx, mul_le_mul_of_nonneg_left h hb]

lemma of_cpeaks (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (u : F2) (hu : u ≠ 0) (h : concentrated ψ u) (h₂ : concentrated ψ (u+u)) :
    49/625 + 1/50000 ≤ purity ψ := by
  have hp (x) : 0 ≤ probs ψ x := sq_nonneg _
  have cn : c (probs ψ) = C ψ 0 := by simp [c,C,probs,sq]
  obtain ⟨a,ha⟩ := attained (probs ψ) u
  obtain ⟨b,hb⟩ := attained (probs ψ) (u+u)
  have pk := jointPeak _ hp hn hu ha hb
  rw [cn] at pk
  have posa : 0 ≤ a := by obtain ⟨x,rfl⟩ := ha.1; exact mul_nonneg (hp _) (hp _)
  have posb : 0 ≤ b := by obtain ⟨x,rfl⟩ := hb.1; exact mul_nonneg (hp _) (hp _)
  have sub : L u ⊆ S := filter_subset _ _
  let F := fun v => (C ψ v - (1-C ψ 0)/24)^2
  have vf : (∑ v ∈ L u, F v) ≤ ∑ v ∈ S, F v :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _
  rw [fourSum hu F (fun v => by unfold F; rw [even_C])] at vf
  have eg : (∑ v ∈ L u, rowE ψ v) ≤ off ψ :=
    sum_le_sum_of_subset_of_nonneg (f := rowE ψ) sub fun _ _ _ => by unfold rowE; positivity
  rw [fourSum hu _ (fun v => by simp [rowE,even_G])] at eg
  have vm : 4*(F u+F (u+u)) ≤ V ψ := by
    change 4*(F u+F (u+u)) ≤ 2*∑ v ∈ S,F v
    linarith only [vf]
  have em := (mul_le_mul_of_nonneg_left
    (add_le_add (moment ψ u h a ha) (moment ψ (u+u) h₂ b hb)) (by norm_num : (0:ℝ) ≤ 2)).trans eg
  have hc (v) : 0 ≤ C ψ v := by unfold C; positivity
  have low := scalar (C ψ u) (C ψ (u+u)) (C ψ 0) a b (V ψ) (off ψ)
    (hc _) (hc _) posa posb pk vm em
  linarith only [low,formula ψ hn]
end
end QuquintPeak
