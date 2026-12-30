import GridAverages

/-! Two signed tests in each coordinate and one arbitrary nonnegative
continuous price can all be imposed on one and the same grid word. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric SimplexCone
namespace Wang.Grid

variable {d n : ℕ} {K : Set (Vec d)} {g : Vec d → ℝ} {m : ℕ}

def slack (hk : Body K) (n m : ℕ) :=
  (n:ℝ) * (weight d m * (outer hk m).card + volume.real K) * (scale m)⁻¹

lemma slack_zero (hk : Body K) (n : ℕ) : Tendsto (slack hk n) atTop (𝓝 0) := by
  have h := (((mass_limit hk).add_const (volume.real K)).const_mul (n:ℝ)).mul inv_zero
  rw [mul_zero] at h
  exact h

def low (hk : Body K) (m : ℕ) (y : Fin n → Vec d) (f : Vec d → ℝ) :=
  volume.real K * (∑ i, f (y i)) ≤ (n:ℝ) * quad hk m f + slack hk n m

lemma low_transfer (hk : Body K) (b : Fin n → Site d) (p q : Site d → ℤ)
    (hh : ((sites hk m).card:ℤ) * ∑ i, p (b i) ≤ n * ∑ a ∈ outer hk m, q a)
    (hn : ∀ i, 0 ≤ p (b i))
    (hl : ∀ i, g (pos m (b i)) ≤ (scale m)⁻¹ * (p (b i):ℝ) + (scale m)⁻¹)
    (hu : ∀ a ∈ outer hk m, (scale m)⁻¹ * (q a:ℝ) ≤ g (pos m a) + (scale m)⁻¹) :
    low hk m (fun i => pos m (b i)) g := by
  let t := (scale m)⁻¹
  have ht : 0 < t := inv_pos.mpr (scale_pos m)
  have he : ((sites hk m).card:ℝ) * ∑ i, (p (b i):ℝ) ≤
      (n:ℝ) * ∑ a ∈ outer hk m, (q a:ℝ) := by exact_mod_cast hh
  have hp : 0 ≤ ∑ i, (p (b i):ℝ) :=
    Finset.sum_nonneg fun i _ => by exact_mod_cast hn i
  have hw := weight_pos d m
  have hx := Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i
  have hy := Finset.sum_le_sum (s := outer hk m) fun a ha => hu a ha
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hx
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hy
  unfold low
  calc
    _ ≤ volume.real K * (t * (∑ i, (p (b i):ℝ)) + n*t) :=
      mul_le_mul_of_nonneg_left hx measureReal_nonneg
    _ = volume.real K * (t * (∑ i, (p (b i):ℝ))) + volume.real K * (n*t) := by ring
    _ ≤ (weight d m * (sites hk m).card) * (t * ∑ i, (p (b i):ℝ)) +
          volume.real K * (n*t) :=
      add_le_add (mul_le_mul_of_nonneg_right (inner_mass hk m) (mul_nonneg ht.le hp)) le_rfl
    _ = (weight d m * t) * ((sites hk m).card * ∑ i, (p (b i):ℝ)) +
          volume.real K * (n*t) := by ring
    _ ≤ (weight d m * t) * ((n:ℝ) * ∑ a ∈ outer hk m, (q a:ℝ)) +
          volume.real K * (n*t) :=
      add_le_add (mul_le_mul_of_nonneg_left he (mul_nonneg hw.le ht.le)) le_rfl
    _ = ((n:ℝ) * weight d m) * (t * ∑ a ∈ outer hk m, (q a:ℝ)) +
          volume.real K * (n*t) := by ring
    _ ≤ ((n:ℝ) * weight d m) * ((∑ a ∈ outer hk m, g (pos m a)) + (outer hk m).card*t) +
          volume.real K * (n*t) :=
      add_le_add (mul_le_mul_of_nonneg_left hy (mul_nonneg (Nat.cast_nonneg n) hw.le)) le_rfl
    _ = _ := by unfold t quad slack; ring

def affine (R : ℤ) (j : Fin d) (s : ℤ) (x : Vec d) := (R:ℝ) + s * x j

lemma affine_scaled (R : ℤ) (j : Fin d) (s : ℤ) (a : Site d) (m : ℕ) :
    affine R j s (pos m a) = (scale m)⁻¹ * ((bound R m + s * a j:ℤ):ℝ) := by
  simp only [affine,pos,Pi.smul_apply,smul_eq_mul,cast,Int.cast_add,Int.cast_mul,bound_cast]
  rw [mul_add,← mul_assoc (scale m)⁻¹ (scale m),inv_mul_cancel₀ (scale_pos m).ne']
  ring

def price (m : ℕ) (g : Vec d → ℝ) (a : Site d) : ℤ := ⌊scale m * g (pos m a)⌋

theorem low_word (hk : Body K) (h : Check d n) (hg : ∀ x, 0 ≤ g x) :
    ∃ R : ℤ, ∀ m, ∃ y : Fin n → Vec d,
      (∀ i, ∃ a ∈ outer hk m, y i = pos m a) ∧ low hk m y g ∧
      ∀ j s, s = 1 ∨ s = -1 → low hk m y (affine R j s) := by
  obtain ⟨R,hR⟩ := box hk
  refine ⟨R,fun m => ?_⟩
  have ht := scale_pos m
  have hn (a : Site d) : 0 ≤ price m g a :=
    Int.floor_nonneg.mpr (mul_nonneg ht.le (hg _))
  obtain ⟨b,hb,hc,hf⟩ := h _ (sites_nonempty hk m) (sites_round hk m)
    _ (hR m) (price m g) (fun a _ => hn a)
  refine ⟨fun i => pos m (b i),fun i => ⟨b i,hb i,rfl⟩,?_,?_⟩
  · apply low_transfer hk b (price m g) (price m g) hf (fun i => hn _)
    · intro i
      have he := (le_inv_mul_iff₀ ht).mpr (Int.lt_floor_add_one (scale m * g (pos m (b i)))).le
      rwa [mul_add,mul_one] at he
    intro a _
    exact (inv_mul_le_iff₀ ht).mpr (Int.floor_le _) |>.trans
      (le_add_of_nonneg_right (inv_pos.mpr ht).le)
  intro j s hs
  let p : Site d → ℤ := fun a => bound R m + s * a j
  apply low_transfer hk b p (fun a => p a + 1) (hc j s hs)
  · intro i
    have hu := abs_le.mp (hR m _ (hb i) j)
    unfold p
    rcases hs with rfl|rfl <;> simp only [one_mul,neg_one_mul] <;> omega
  · intro i
    rw [affine_scaled]
    exact le_add_of_nonneg_right (inv_pos.mpr ht).le
  intro a _
  rw [affine_scaled,Int.cast_add,Int.cast_one,mul_add,mul_one]

end Wang.Grid
