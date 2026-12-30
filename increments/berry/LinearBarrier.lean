import FloorLaw
import RivalCount

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryInformation
open BerryCrossing
open OMA.S_finance_berry_two_armed_bandit

/-- After a failure the first arm must still beat an opponent with at
least one recorded success. Apply the value envelope after a recovery. -/
theorem one_recovery (m : ℕ) (p t j c d : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (hj : 2 ≤ j)
    (hc : 0 < c) (hd : 0 < d) (he : c+d=t+j) (hw : p*t+1 ≤ c)
    (g : 0 < BerryShift.gap m (p*t) ((1-p)*t+1) c d) :
    1 < (p*t/(t+1)) * (j-1 + m*((p*t+1)/(t+2))*(j-2+((m:ℝ)-1)/2)) := by
  let A : Arm := (p*t, (1-p)*t+1)
  let B : Arm := (c,d)
  let x := p*t/(t+1)
  let z := (p*t+1)/(t+2)
  let L := (p*t+1)/(t+j)
  let α := z/(t+j)
  have hf := sub_pos.mpr hp1
  have hj0 : 0 < j := by linarith
  have T := add_pos ht hj0
  have hA : valid A := ⟨by dsimp [A]; positivity, by dsimp [A]; positivity⟩
  have hB : valid B := ⟨hc,hd⟩
  have eA : mass A = t+1 := by dsimp [mass,A]; ring
  have eW : mass (win A) = t+2 := by rw [win_mass,eA]; ring
  have eB : mass B = t+j := he
  have fA : floorAt (t+j) L (win A) :=
    ⟨by rw [eW]; linarith,(div_mul_cancel₀ _ T.ne').le⟩
  have fB : floorAt (t+j) L B :=
    ⟨eB.le,(div_mul_cancel₀ _ T.ne').le.trans hw⟩
  have hα : 0 ≤ α := by unfold α z; positivity
  have aT : α*(t+j) = z := div_mul_cancel₀ _ T.ne'
  have step : L ≤ α*(t+j) := by
    rw [aT]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have lim := (show 0 < gap m A B from g).trans_le (estimate m hA hB fA fB hα step)
  have ex : mean A = x := by rw [mean,eA]
  have ez : mean (win A) = z := by rw [mean,eW]; rfl
  have ey : L ≤ mean B := fB.now hB
  rw [ex,ez] at lim
  have u : 0 < x-L + x*((m:ℝ)*z-bill m L α) := by linarith only [ey,lim]
  have xT : x*(t+j) = p*t+x*(j-1) := by
    have u : x*(t+1) = p*t := div_mul_cancel₀ _ (by positivity)
    linarith only [u]
  have zT : z*(t+j) = p*t+1+z*(j-2) := by
    have u : z*(t+2) = p*t+1 := div_mul_cancel₀ _ (by positivity)
    linarith only [u]
  have LT : L*(t+j) = p*t+1 := div_mul_cancel₀ _ T.ne'
  change 1 < x * (j-1 + m*z*(j-2+((m:ℝ)-1)/2))
  have v := mul_pos u T
  unfold bill at v
  linarith only [v,xT,LT,congrArg (fun w => x*(m:ℝ)*w) zT,
    congrArg (fun w => x*(m:ℝ)*w) LT,
    congrArg (fun w => x*(m:ℝ)*((m:ℝ)-1)/2*w) aT]

lemma short_after_win (m n j : ℕ) (p t c d : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (hc : 0 < c) (hd : 0 < d)
    (hj : 1 ≤ j) (he : c+d=t+j) (hw : p*t+1 ≤ c)
    (hn : m+1+j ≤ n) (hl : (n:ℝ)*p ≤ 1)
    (large : (p*t+1)*(3*n-16) ≤ 4*(t+2))
    (g : 0 < BerryShift.gap m (p*t) ((1-p)*t+1) c d) :
    3 ≤ j ∧ m ≤ j+2 := by
  have j3 := (BerryShift.reach_count m j n p t c d hp hp1 ht hc hd hj he hw hn hl g).1
  have j3' : (3:ℝ) ≤ j := by exact_mod_cast j3
  refine ⟨j3,?_⟩
  by_contra! h
  have h₁ : (j:ℝ)+3 ≤ m := by exact_mod_cast (show j+3 ≤ m by omega)
  have h₂ : (m:ℝ)+1+j ≤ n := by exact_mod_cast hn
  have gain := one_recovery m p t j c d hp hp1 ht (by linarith) hc hd he hw g
  let z := (p*t+1)/(t+2)
  have cap : z*((j:ℝ)-2+((m:ℝ)-1)/2) ≤ 1 := by
    unfold z
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have e : 4*((j:ℝ)-2+((m:ℝ)-1)/2) ≤ 3*n-16 := by linarith only [h₁,h₂]
    linarith only [large,mul_le_mul_of_nonneg_left e (show 0 ≤ p*t+1 by positivity)]
  have x : p*t/(t+1) ≤ p := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have y : (j:ℝ)-1+m*z*((j:ℝ)-2+((m:ℝ)-1)/2) ≤ n := by
    linarith only [h₂,mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) m)]
  exact gain.not_ge ((mul_le_mul_of_nonneg_left y (by positivity)).trans
    ((mul_le_mul_of_nonneg_right x (Nat.cast_nonneg _)).trans (by linarith)))

end BerryInformation
#print axioms BerryInformation.one_recovery
#print axioms BerryInformation.short_after_win
