import Mathlib

/-! A strictly positive endpoint weight can close the normalized gap of a
product noise kernel. The two-corner trial is orthogonal to any specified
positive ground vector. This finite example has no Wilson identification. -/
namespace YangMillsTransferWells
open Filter
open scoped BigOperators Topology
noncomputable section

abbrev Cube (d : ℕ) := Fin (d+1) → Bool
def a (d : ℕ) : Cube d := fun _ => false
def b (d : ℕ) : Cube d := fun _ => true
theorem distinct (d : ℕ) : a d ≠ b d := fun h => by simpa [a,b] using congrFun h 0

def stay (d : ℕ) : ℝ := (3/4 : ℝ)^(d+1)
def cross (d : ℕ) : ℝ := (1/4 : ℝ)^(d+1)
def noise {d : ℕ} (x y : Cube d) : ℝ := ∏ i, if x i = y i then (3/4 : ℝ) else 1/4
def tilt {d : ℕ} (x : Cube d) : ℝ := if x = a d ∨ x = b d then 1 else cross d
def k {d : ℕ} (x y : Cube d) : ℝ := tilt x * noise x y * tilt y

theorem noise_row {d : ℕ} (x : Cube d) : ∑ y, noise x y = 1 := by
  unfold noise
  rw [← Fintype.prod_sum (fun i (j : Bool) => if x i = j then (3/4 : ℝ) else 1/4)]
  have one (i : Fin (d+1)) : (∑ j : Bool, if x i = j then (3/4:ℝ) else 1/4) = 1 := by
    cases h : x i <;> norm_num [Fintype.sum_bool]
  simp_rw [one]
  simp

private theorem noise_pos {d : ℕ} (x y : Cube d) : 0 < noise x y := by
  apply Finset.prod_pos
  intro i _
  split <;> norm_num
private theorem tilt_pos {d : ℕ} (x : Cube d) : 0 < tilt x := by
  unfold tilt cross
  split <;> positivity
private theorem tilt_le {d : ℕ} (x : Cube d) : tilt x ≤ 1 := by
  unfold tilt cross
  split
  · exact le_rfl
  · exact pow_le_one₀ (by norm_num) (by norm_num)

theorem k_pos {d : ℕ} (x y : Cube d) : 0 < k x y :=
  mul_pos (mul_pos (tilt_pos _) (noise_pos ..)) (tilt_pos _)

private theorem corners (d : ℕ) : noise (a d) (b d) = cross d ∧ noise (b d) (a d) = cross d := by
  simp [noise, a, b, cross]
private theorem diagonal {d : ℕ} (x : Cube d) : noise x x = stay d := by simp [noise,stay,div_pow]

/-- The complete, strictly positive tilted matrix has a small upper row bound.
Each row from a well has only two high-weight terminal sites. -/
theorem row_upper {d : ℕ} (x : Cube d) : ∑ y, k x y ≤ stay d + 2*cross d := by
  classical
  have posC : 0 ≤ cross d := (by dsimp [cross]; positivity)
  have posS : 0 ≤ stay d := (by dsimp [stay]; positivity)
  by_cases hx : x = a d ∨ x = b d
  · have hw : tilt x = 1 := if_pos hx
    have hle (y : Cube d) : k x y ≤ cross d * noise x y +
        (if y = a d then noise x (a d) else 0) + (if y = b d then noise x (b d) else 0) := by
      unfold k
      rw [hw,one_mul]
      by_cases ha : y = a d
      · subst y
        simp [tilt, distinct, mul_nonneg posC (noise_pos x (a d)).le]
      · by_cases hb : y = b d
        · subst y
          simp [tilt, ha, mul_nonneg posC (noise_pos x (b d)).le]
        · simp [tilt, ha, hb, mul_comm]
    calc
      _ ≤ _ := Finset.sum_le_sum fun y _ => hle y
      _ = cross d + noise x (a d) + noise x (b d) := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, noise_row]
      _ = _ := by rcases hx with h|h <;> subst x <;> rw [diagonal] <;>
                    simp only [(corners d).1,(corners d).2] <;> ring
  · have hw : tilt x = cross d := if_neg hx
    calc
      _ ≤ ∑ y, cross d * noise x y := Finset.sum_le_sum fun y _ => by
        unfold k
        rw [hw]
        exact mul_le_of_le_one_right (mul_nonneg posC (noise_pos ..).le) (tilt_le _)
      _ = cross d := by rw [← Finset.mul_sum, noise_row, mul_one]
      _ ≤ _ := by linarith

def trial {d : ℕ} (u v : ℝ) (x : Cube d) : ℝ :=
  (if x = a d then u else 0) + (if x = b d then v else 0)

theorem trial_pair {d : ℕ} (u v : ℝ) (F : Cube d → ℝ) :
    ∑ x, trial u v x * F x = u * F (a d) + v * F (b d) := by
  classical
  simp [trial, add_mul, Finset.sum_add_distrib, ite_mul]

theorem trial_energy {d : ℕ} (u v : ℝ) :
    (stay d - cross d) * (u^2 + v^2) ≤
      ∑ x : Cube d, trial u v x * (∑ y, trial u v y * k x y) := by
  simp_rw [trial_pair]
  have h1 : k (a d) (a d) = stay d := by simp [k, tilt, diagonal]
  have h2 : k (b d) (b d) = stay d := by simp [k, tilt, diagonal]
  have h3 : k (a d) (b d) = cross d := by simp [k, tilt, (corners d).1]
  have h4 : k (b d) (a d) = cross d := by simp [k, tilt, (corners d).2]
  rw [h1,h2,h3,h4]
  have hc : 0 ≤ cross d := by dsimp [cross]; positivity
  nlinarith [mul_nonneg hc (sq_nonneg (u+v))]

theorem centered_trial {d : ℕ} (ψ : Cube d → ℝ) (hp : ∀ x, 0 < ψ x) :
    ∃ f : Cube d → ℝ, (∑ x, f x * ψ x) = 0 ∧ 0 < ∑ x, f x ^ 2 ∧
      (stay d - cross d) * (∑ x, f x ^ 2) ≤ ∑ x, f x * (∑ y, f y * k x y) := by
  let u := ψ (b d)
  let v := -ψ (a d)
  let f : Cube d → ℝ := trial u v
  have fa : f (a d) = u := by simp [f,trial,distinct]
  have fb : f (b d) = v := by simp [f,trial,Ne.symm (distinct d)]
  have normSq : (∑ x, f x ^ 2) = u^2+v^2 := by
    calc
      _ = ∑ x, trial u v x * f x := by simp [f,pow_two]
      _ = _ := by rw [trial_pair,fa,fb]; ring
  refine ⟨f, ?_, ?_, ?_⟩
  · change ∑ x, trial u v x * ψ x = 0
    rw [trial_pair]
    dsimp [u,v]
    ring
  · rw [normSq]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (hp _)) (sq_nonneg _)
  · rw [normSq]
    exact trial_energy u v

theorem relative_bound_limit :
    Tendsto (fun d => (stay d - cross d)/(stay d + 2*cross d)) atTop (𝓝 1) := by
  have eqn (d : ℕ) : (stay d - cross d)/(stay d + 2*cross d) =
      (1-(1/3:ℝ)^(d+1))/(1+2*(1/3:ℝ)^(d+1)) := by
    have h : cross d = stay d * (1/3:ℝ)^(d+1) := by
      unfold stay cross
      rw [← mul_pow]
      norm_num
    have hs : 0 < stay d := by unfold stay; positivity
    rw [h, show stay d - stay d * (1/3:ℝ)^(d+1) = stay d * (1-(1/3:ℝ)^(d+1)) by ring,
      show stay d + 2*(stay d * (1/3:ℝ)^(d+1)) = stay d * (1+2*(1/3:ℝ)^(d+1)) by ring,
      mul_div_mul_left _ _ hs.ne']
  simp_rw [eqn]
  have h : Tendsto (fun d : ℕ => (1/3:ℝ)^(d+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  simpa [Pi.div_def] using (tendsto_const_nhds.sub h).div
    (tendsto_const_nhds.add (tendsto_const_nhds.mul h)) (by norm_num : (1:ℝ) + 2*0 ≠ 0)

end
end YangMillsTransferWells
