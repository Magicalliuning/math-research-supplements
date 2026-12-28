import TriangleSigns
import TriangleChain

noncomputable section
namespace SquareFan
variable {g : Plane → ℝ} {x : Plane}

def eastSlope (g : Plane → ℝ) := T g 0 east north - T g 0 (-east) (-north)
def northSlope (g : Plane → ℝ) := T g 0 north (-east) - T g 0 (-north) east
def avg (g : Plane → ℝ) :=
  (T g 0 east north + T g 0 north (-east) + T g 0 (-east) (-north) +
    T g 0 (-north) east)/4

lemma fan_value (hg : Continuous g) (x : Plane) :
    budget x.1 x.2 (T g x east north) (T g x north (-east))
      (T g x (-east) (-north)) (T g x (-north) east) (T g x east (-east))
      (T g x north (-north)) =
    4*avg g + x.1*eastSlope g + x.2*northSlope g := by
  unfold avg eastSlope northSlope
  rw [show ∀ y : ℝ, 4*(y/4)=y from fun y => by ring]
  apply fan_cancel _ _ _ _ _ _ _ _ _ _ _ _ (S g x east 0) (S g x north 0)
    (S g x (-east) 0) (S g x (-north) 0)
  · have h := S_chain hg x east north 0 (by norm_num [area,wedge,east,north])
    rw [show 2*(1-x.1) = area x east north by simp [area,wedge,east,north]; ring,
      show (2:ℝ) = area 0 east north by norm_num [area,wedge,east,north]]
    exact h
  · have h := S_chain hg x north (-east) 0 (by norm_num [area,wedge,east,north])
    rw [show 2*(1-x.2) = area x north (-east) by simp [area,wedge,east,north]; ring,
      show (2:ℝ) = area 0 north (-east) by norm_num [area,wedge,east,north]]
    exact h
  · have h := S_chain hg x (-east) (-north) 0 (by norm_num [area,wedge,east,north])
    rw [show 2*(1+x.1) = area x (-east) (-north) by simp [area,wedge,east,north]; ring,
      show (2:ℝ) = area 0 (-east) (-north) by norm_num [area,wedge,east,north]]
    exact h
  · have h := S_chain hg x (-north) east 0 (by norm_num [area,wedge,east,north])
    rw [show 2*(1+x.2) = area x (-north) east by simp [area,wedge,east,north]; ring,
      show (2:ℝ) = area 0 (-north) east by norm_num [area,wedge,east,north]]
    exact h
  · rw [show -2*(x.1+x.2) = area x east (-east) by simp [area,wedge,east]; ring]
    exact S_diameter hg x east
  · rw [show 2*(x.1-x.2) = area x north (-north) by simp [area,wedge,north]; ring]
    exact S_diameter hg x north

theorem point_bound (hg : Continuous g) (hx : x ∈ Q) {m : ℝ} (h : Test x g m) :
    m ≤ avg g + x.1*(eastSlope g/4) + x.2*(northSlope g/4) := by
  linarith only [square_bound hg hx h,fan_value hg x]

private lemma two_halves (hg : Continuous g) (p q : Plane) (hd : wedge p q ≠ 0) :
    2*T g (-q) p q = T g 0 p q + T g 0 (-q) p := by
  have ht : along q (-q) (1/2) = 0 := by
    ext <;> simp [along] <;> ring
  have h := S_split hg p q (-q) (1/2)
  rw [ht,S_rot hg (-q) p q,S_rot hg 0 p q,S_rot hg (-q) p 0,S_rot hg 0 (-q) p] at h
  have h₁ : area (-q) p q = 2*wedge p q := by simp [area,wedge]; ring
  have h₂ : area 0 p q = wedge p q := by simp [area]
  have h₃ : area 0 (-q) p = wedge p q := by simp [area,wedge]; ring
  unfold S at h
  rw [h₁,h₂,h₃] at h
  apply mul_left_cancel₀ hd
  linarith only [h]

lemma halves (hg : Continuous g) :
    avg g = (T g (-north) east north + T g (-north) (-east) north)/2 := by
  have h₁ := two_halves hg east north (by norm_num [east,north,wedge])
  have h₂ := two_halves hg (-east) north (by norm_num [east,north,wedge])
  rw [T_flip g 0 north (-east),T_flip g 0 (-east) (-north)] at h₂
  unfold avg
  linarith only [h₁,h₂]

#print axioms fan_value
#print axioms point_bound
end SquareFan
