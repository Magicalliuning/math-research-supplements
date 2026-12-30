import BiasedDecay
import PowerInfluence

/-! The low-density regime: reduce the contribution of the initial
block count to the fair exponential average by six binary scales. -/
noncomputable section
open Finset FairCube Real
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n M a : ℕ} {t : ℝ}

theorem exp_crossover (s : Fin n) (W R : Edges n) (ht : 0 ≤ t)
    (hM : 2*exp t ≤ M) (ha : 0 < a) :
    avg R W (fun x => exp (t*components x)) ≤
      exp (t*(components W/(2^a)^6 + (2^a)^(12*M)*avg R W components)) := by
  have hM₀ : 0 < (M:ℝ) := by linarith only [hM,exp_pos t]
  let j := 6*a
  let d := M*j
  let p : ℝ := 1/d
  have hj : 0 < j := Nat.mul_pos (by decide) ha
  have hd : 0 < d := Nat.mul_pos (by exact_mod_cast hM₀) hj
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ)<d)).mpr (by linarith)
  have he : p*d=1 := by unfold p; field_simp
  obtain ⟨q,hq,hq',h₁,h₂⟩ := bias_decay s hp hp' he R j
  have h₃ : 2*q*exp t ≤ 1 := by
    have he' : (M:ℝ)*(j*p)=1 := by
      unfold d at he
      rw [Nat.cast_mul] at he
      linarith only [he]
    linarith only [mul_le_mul hM h₁ hq hM₀.le,he']
  apply ((region_law s).exp_tilt hq hq' ht h₃ R W).trans
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ ht
  rw [← pow_mul,← pow_mul,show a*6=j by unfold j; omega,
    show a*(12*M)=2*d by unfold d j; ring]
  exact h₂ W

lemma catch_up {k m u A : ℝ} {H : ℕ} (ht : 0 ≤ t) (ha : 2 ≤ A) (hu : 0 ≤ u)
    (hd : 6*t ≤ A) (hk : k ≤ u+m) (hm : m ≤ A^(H+5)*u) :
    t*(k/A^6 + A^H*u) ≤ A^(H+1)*u/2 := by
  have hp : 1 ≤ A := by linarith
  have ha' : 0 < A := by linarith
  have hi : k/A^6 ≤ 2*A^H*u := by
    rw [div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hp (show H+5 ≤ H+6 by omega)) hu
    have hv := mul_le_mul_of_nonneg_right (one_le_pow₀ hp (n := H+5)) hu
    rw [pow_add A H 6] at hh
    linarith only [hk,hm,hh,hv]
  rw [pow_succ A H]
  linarith only [mul_le_mul_of_nonneg_left hi ht,
    mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ A^H*u)]

theorem exp_late (s : Fin n) (W R : Edges n) (ht : 0 ≤ t)
    (hM : 2*exp t ≤ M) (ha : 0 < a) (hd : 6*t ≤ (2:ℝ)^a)
    (hm : (R.card:ℝ) ≤ (2^a)^(12*M+5)*avg R W components) :
    avg R W (fun x => exp (t*components x)) ≤ exp ((2^a)^(12*M+1)*avg R W components/2) := by
  have hh : (2:ℝ) ≤ 2^a := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ a from ha)
  exact (exp_crossover s W R ht hM ha).trans (exp_le_exp.mpr
    (catch_up ht hh (by linarith only [(region_law s).mean R W]) hd
      ((region_law s).start_le R W) hm))

#print axioms exp_crossover
#print axioms exp_late
end OMA.S_half_connected_spanning_subgraphs.CutFlower
