import Mathlib

/-! Exact local obstructions for the digit projections. -/
namespace A402459.CarryProjection

theorem lift_options (a b c : ℝ) (n : ℤ) (ha : 0≤a ∧ a≤1/2)
    (hb : 0≤b ∧ b≤1/2) (hc : 0≤c ∧ c≤1/2)
    (he : a-2*b+c=1/10+n) : n=0 ∨ n= -1 := by
  have l : (-2:ℤ) < n := by exact_mod_cast (show (-2:ℝ)<n by linarith)
  have r : n < (1:ℤ) := by exact_mod_cast (show (n:ℝ)<1 by linarith)
  omega

theorem right_carry (a b c d : ℝ) (ha : 0≤a) (hb : b≤1/2)
    (hd : 0≤d) (he : a-2*b+c= -9/10) : 1/4 ≤ b-2*c+d := by linarith

theorem left_carry (a b c d : ℝ) (ha : 0≤a) (hc : c≤1/2)
    (hd : 0≤d) (he : b-2*c+d= -9/10) : 1/4 ≤ a-2*b+c := by linarith

theorem five_digits (a b c d e : ℤ) (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1)
    (hc : 0≤c ∧ c≤1) (hd : 0≤d ∧ d≤1) (he : 0≤e ∧ e≤1)
    (h₁ : (a-2*b+c)%3=2) (h₂ : (b-2*c+d)%3=0) (h₃ : (c-2*d+e)%3=1) :
    False := by
  have h₄ : d-a=1+3*((b-2*c+d)/3-(a-2*b+c)/3+c-b-1) := by omega
  have h₅ : e-b=1+3*((c-2*d+e)/3-(b-2*c+d)/3+d-c) := by omega
  have had : d-a=1 := by
    generalize (b-2*c+d)/3-(a-2*b+c)/3+c-b-1=n at h₄
    clear h₁ h₂ h₃ h₅
    omega
  have hbe : e-b=1 := by
    generalize (c-2*d+e)/3-(b-2*c+d)/3+d-c=n at h₅
    clear h₁ h₂ h₃ h₄
    omega
  clear h₂ h₃ h₄ h₅
  omega

theorem avoid_two (x y : ℤ) : ∃ i : ℤ, 0 ≤ i ∧ i < 3 ∧
    i ≠ x%3 ∧ i ≠ y%3 := by
  by_cases h : x%3=0 ∨ y%3=0
  · by_cases h' : x%3=1 ∨ y%3=1
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
  · exact ⟨0,by omega⟩

theorem two_missing (x y z : ℤ) (hx : 0≤x ∧ x≤1) (hy : 0≤y ∧ y≤1)
    (hz : 0≤z ∧ z≤1) : ¬ ((y-x)%3=1 ∧ (z-x)%3=2) ∧
    ¬ ((y-x)%3=2 ∧ (z-x)%3=1) := by omega

theorem shifted_grid (a : ℤ) : (a%3=1 ∨ a%3=2) ∨
    ((a+1)%3=1 ∨ (a+1)%3=2) := by omega

theorem five_classes (i j k : ℕ) (hs : i+j+k=5) : i≤1 ∨ j≤1 ∨ k≤1 := by omega

theorem ambiguous_hex (u v u' v' : ℝ)
    (hu : -1/2≤u ∧ u≤1/2) (hv : -1/2≤v ∧ v≤1/2)
    (hu' : -1/2≤u' ∧ u'≤1/2) (hv' : -1/2≤v' ∧ v'≤1/2)
    (hw : -1/2≤u-v ∧ u-v≤1/2) (hw' : -1/2≤u'-v' ∧ u'-v'≤1/2)
    (h : u-u'=1) (n : ℤ) (hn : v-v'=n) :
    u=1/2 ∧ (v=0 ∨ v=1/2) := by
  have l : (0:ℤ) ≤ n := by exact_mod_cast (show (0:ℝ) ≤ n by linarith)
  have r : n ≤ (1:ℤ) := by exact_mod_cast (show (n:ℝ) ≤ 1 by linarith)
  rcases (show n=0 ∨ n=1 by omega) with h₀|h₀
  · rw [h₀,Int.cast_zero] at hn
    exact ⟨by linarith,Or.inl (by linarith)⟩
  · rw [h₀,Int.cast_one] at hn
    exact ⟨by linarith,Or.inr (by linarith)⟩

theorem measure_margin : 2^35 < (3:ℕ)^24 ∧ 2^3 < (3:ℕ)^2 := by decide

theorem orbit_left (h N i step k : ℤ) (hh : 0 ≤ i*step)
    (he : 2*i*step ≤ 2*h-step) (hs : 8*N ≤ step)
    (hk : 0≤k ∧ k<N) : -h ≤ -h+N+k+i*step ∧
    4*(-h+N+k+i*step) ≤ -step := by constructor <;> linarith

theorem orbit_right (h N i step k : ℤ) (hl : 2*h+step ≤ 2*i*step)
    (he : i*step ≤ 2*h-step) (hs : 8*N ≤ step)
    (hk : 0≤k ∧ k<N) : 0 ≤ -h+N+k+i*step ∧
    4*(-h+N+k+i*step) ≤ 4*h-step := by constructor <;> linarith

theorem short_cycle (p : ℕ) (hp : 3≤p) : p<2*(p-1) := by omega

#print axioms lift_options
#print axioms right_carry
#print axioms left_carry
#print axioms five_digits
#print axioms avoid_two
#print axioms two_missing
#print axioms shifted_grid
#print axioms five_classes
#print axioms ambiguous_hex
#print axioms measure_margin
#print axioms orbit_left
#print axioms orbit_right
#print axioms short_cycle
end A402459.CarryProjection
