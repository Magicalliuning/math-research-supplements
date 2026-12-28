import Mathlib

/-! A mixed fourth moment bound on every finite sign cube.
The low branch omits the first sign. The high branch includes it. -/

namespace BlockCube
noncomputable section

inductive Walsh : ℕ → Type where
  | leaf (a : ℝ) : Walsh 0
  | fork {n : ℕ} (lo hi : Walsh n) : Walsh (n+1)

def val : {n : ℕ} → Walsh n → List Bool → ℝ
  | _, .leaf a, _ => a
  | _, .fork _ _, [] => 0
  | _, .fork a b, true :: s => val a s + val b s
  | _, .fork a b, false :: s => val a s - val b s

def weight (u : ℝ) : {n : ℕ} → Walsh n → ℝ
  | _, .leaf a => a^2
  | _, .fork a b => weight u a + u * weight u b

def avg : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => avg n fun s => (f (true :: s) + f (false :: s)) / 2

variable {n : ℕ}

theorem linear (f g : List Bool → ℝ) (a b : ℝ) :
    avg n (fun s => a * f s + b * g s) = a * avg n f + b * avg n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    rw [← ih]
    congr 1
    funext s
    ring

theorem mono {f g : List Bool → ℝ} (h : ∀ s, f s ≤ g s) : avg n f ≤ avg n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    apply ih
    intro s
    exact div_le_div_of_nonneg_right (add_le_add (h _) (h _)) (by norm_num)

theorem nonneg (p : Walsh n) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ weight u p := by
  induction p with
  | leaf a => exact sq_nonneg a
  | fork a b ha hb => exact add_nonneg ha (mul_nonneg hu hb)

theorem parseval (p : Walsh n) : avg n (fun s => (val p s)^2) = weight 1 p := by
  induction p with
  | leaf a => rfl
  | @fork n a b ha hb =>
    simp only [avg, val, weight]
    rw [← ha, ← hb]
    have h := linear (n := n) (fun s => (val a s)^2) (fun s => (val b s)^2) 1 1
    simp only [one_mul] at h ⊢
    rw [← h]
    congr 1
    funext s
    ring

def mix {n : ℕ} (p q : Walsh n) (s : List Bool) := (val p s)^2 * (val q s)^2

theorem mixed (p q : Walsh n) :
    avg n (mix p q) ≤ weight 3 p * weight 3 q := by
  induction p with
  | leaf a =>
    cases q with
    | leaf b => exact le_rfl
  | @fork n a b ha hb =>
    cases q with
    | fork c d =>
      have step : ∀ s, (mix (.fork a b) (.fork c d) (true :: s) +
          mix (.fork a b) (.fork c d) (false :: s)) / 2 ≤
          1 * (1 * mix a c s + 3 * mix a d s) +
          3 * (1 * mix b c s + 3 * mix b d s) := by
        intro s
        simp only [mix, val]
        linarith only [sq_nonneg (val a s * val d s - val b s * val c s),
          sq_nonneg (val b s * val d s)]
      refine le_trans (mono (n := n) step) ?_
      rw [linear, linear, linear]
      simp only [weight]
      linarith only [ha c, ha d, hb c, hb d]

theorem fourth (p : Walsh n) (k : ℕ)
    (h : weight 3 p ≤ 3^k * weight 1 p) :
    avg n (fun s => val p s ^ 4) ≤ 9^k * weight 1 p ^ 2 := by
  calc
    _ = avg n (mix p p) := by congr 1; funext s; unfold mix; ring
    _ ≤ _ := mixed p p
    _ = weight 3 p ^ 2 := by ring
    _ ≤ (3^k * weight 1 p)^2 := pow_le_pow_left₀ (nonneg p (by norm_num)) h 2
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm k, pow_mul]; norm_num

def Deg : {n : ℕ} → Walsh n → ℕ → Prop
  | _, .leaf _, _ => True
  | _, .fork a b, 0 => Deg a 0 ∧ weight 3 b = 0
  | _, .fork a b, k+1 => Deg a (k+1) ∧ Deg b k

theorem degreeWeight (p : Walsh n) (k : ℕ) (h : Deg p k) :
    weight 3 p ≤ 3^k * weight 1 p := by
  induction p generalizing k with
  | leaf a =>
    exact le_mul_of_one_le_left (sq_nonneg a) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))
  | fork a b ha hb =>
    cases k with
    | zero =>
      simp only [Deg] at h
      simp only [weight, pow_zero, one_mul, h.2, mul_zero, add_zero]
      simpa using (ha 0 h.1).trans (by
        simpa using le_add_of_nonneg_right (a := weight 1 a) (nonneg b (show (0:ℝ) ≤ 1 by norm_num)))
    | succ k =>
      simp only [Deg] at h
      have f := ha (k+1) h.1
      have g := hb k h.2
      simp only [weight, pow_succ] at f ⊢
      linarith only [f,g]

theorem constAvg (r : ℝ) : avg n (fun _ => r) = r := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [avg, show (r+r)/2 = r by ring] using ih

theorem tail (p : Walsh n) (k : ℕ) (h : Deg p k) (hp : 0 < weight 1 p) :
    1 / (4 * 9^k) ≤ avg n (fun s => if weight 1 p / 2 ≤ val p s ^ 2 then 1 else 0) := by
  let w := weight 1 p
  let d := (9:ℝ)^k
  let t := d * w
  let I := fun s => if w / 2 ≤ val p s ^ 2 then (1:ℝ) else 0
  have hw : 0 < w := hp
  have hd : 0 < d := by unfold d; positivity
  have ht : 0 < t := mul_pos hd hw
  have pt : ∀ s, 4 * t * (val p s ^ 2) + (-1) * (val p s ^ 4) ≤
        (4 * t^2) * I s + 1 * (2 * t * w) := by
    intro s
    dsimp only [I]
    split_ifs with e
    · linarith only [sq_nonneg (val p s ^ 2 - 2*t), mul_pos ht hw]
    · linarith only [mul_lt_mul_of_pos_left (lt_of_not_ge e) ht, pow_nonneg (sq_nonneg (val p s)) 2]
  have z := mono (n := n) pt
  rw [linear, linear, parseval, constAvg] at z
  have v : avg n (fun s => val p s ^ 4) ≤ d * w ^ 2 :=
    fourth p k (degreeWeight p k h)
  change 1 / (4 * d) ≤ avg n I
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < d*w^2 by positivity)
  change 4*t*w + -1 * _ ≤ _ at z
  dsimp only [t] at z
  linarith only [z,v]

end
end BlockCube

#print axioms BlockCube.parseval
#print axioms BlockCube.mixed
#print axioms BlockCube.fourth

#print axioms BlockCube.tail
