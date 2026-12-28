import Mirror
namespace Pyramid
open intervalIntegral
/-- For 0 ≤ u ≤ 1 the linear interpolation is a coordinate of a point
on an actual upper edge. The lower edge has the opposite ordinate. -/
def mix (p q u : ℝ) := (1-u)*p+u*q

theorem strip_height (v : ℝ) : (∫ _ : ℝ in -v..v, (1:ℝ)) = 2*v := by
  rw [integral_const]
  simp
  ring
theorem strip_odd (v : ℝ) : (∫ y : ℝ in -v..v, y) = 0 := by
  rw [integral_id];ring

noncomputable def stripMass (x y a b : ℝ) :=
  ∫ u in (0:ℝ)..1, (a-x)*(∫ _ : ℝ in -mix y b u..mix y b u, (1:ℝ))
noncomputable def stripX (x y a b : ℝ) :=
  ∫ u in (0:ℝ)..1, (a-x)*(∫ _ : ℝ in -mix y b u..mix y b u, mix x a u)

theorem strip_mass (x y a b : ℝ) : stripMass x y a b =
    y*a-x*b + a*b-x*y := by
  have he : (fun u : ℝ => (a-x)*(∫ _ : ℝ in -mix y b u..mix y b u, (1:ℝ))) =
      fun u => 2*(a-x)*y+2*(a-x)*(b-y)*u := by
    funext u;rw [strip_height];unfold mix;ring
  unfold stripMass
  rw [he,integral_add,integral_const,integral_const_mul,integral_id]
  · simp;ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem strip_moment (x y a b : ℝ) :
    3*stripX x y a b = (y*a-x*b)*(x+a)+2*a^2*b-2*x^2*y := by
  have he : (fun u : ℝ => (a-x)*(∫ _ : ℝ in -mix y b u..mix y b u, mix x a u)) =
      fun u => 2*(a-x)*y*x + 2*(a-x)*(x*(b-y)+y*(a-x))*u +
        2*(a-x)*(b-y)*(a-x)*u^2 := by
    funext u
    rw [integral_const,smul_eq_mul]
    unfold mix
    ring
  unfold stripX
  rw [he,integral_add,integral_add,integral_const,integral_const_mul,integral_const_mul,
    integral_id,integral_pow]
  · simp;ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

noncomputable def sliceMass (X Y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => sliceMass X Y i + stripMass (X i) (Y i) (X (i+1)) (Y (i+1))
noncomputable def sliceX (X Y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => sliceX X Y i + stripX (X i) (Y i) (X (i+1)) (Y (i+1))

theorem slice_mass (X Y : ℕ → ℝ) (k : ℕ) :
    sliceMass X Y k = graphArea k X Y := by
  induction k with
  | zero => simp [sliceMass,graphArea,areaFan]
  | succ i ih =>
    rw [sliceMass,ih,strip_mass]
    unfold graphArea
    rw [areaFan,crossW]
    ring

theorem slice_moment (X Y : ℕ → ℝ) (k : ℕ) :
    3*sliceX X Y k = graphMoment k X Y := by
  induction k with
  | zero => simp [sliceX,graphMoment,momentFan]
  | succ i ih =>
    rw [sliceX,mul_add,ih,strip_moment]
    unfold graphMoment
    rw [momentFan,crossW]
    ring

noncomputable def sliceY (X Y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => sliceY X Y i + ∫ u in (0:ℝ)..1, (X (i+1)-X i)*
      (∫ y in -mix (Y i) (Y (i+1)) u..mix (Y i) (Y (i+1)) u, y)

theorem slice_odd (X Y : ℕ → ℝ) (k : ℕ) : sliceY X Y k = 0 := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [sliceY,ih]
    simp only [strip_odd,mul_zero,integral_zero,add_zero]

/-- Section at t has area (1-t)^2 times the base area. The horizontal
coordinate becomes (1-t)*x+t*a and the height is h*t. -/
noncomputable def volumeBySlices (k : ℕ) (X Y : ℕ → ℝ) (h : ℝ) :=
  ∫ t in (0:ℝ)..1, h*sliceMass X Y k*(1-t)^2

noncomputable def integratedCentre (k : ℕ) (X Y : ℕ → ℝ) (a h : ℝ) : Vtx :=
  let V := volumeBySlices k X Y h
  ((∫ t in (0:ℝ)..1, h*((1-t)*sliceX X Y k+t*a*sliceMass X Y k)*(1-t)^2)/V,
   (∫ t in (0:ℝ)..1, h*(1-t)^3*sliceY X Y k)/V,
   (∫ t in (0:ℝ)..1, h*sliceMass X Y k*(t*h*(1-t)^2))/V)

theorem volume_value (k : ℕ) (X Y : ℕ → ℝ) (h : ℝ) :
    volumeBySlices k X Y h = h * graphArea k X Y / 3 := by
  unfold volumeBySlices
  rw [integral_const_mul,section_mass,slice_mass];ring

private theorem cancel_volume (A h I : ℝ) (hp : 0 < A) (hh : 0 < h) :
    h*A*I/(h*A/3) = I/(1/3) := by field_simp

theorem Graph.integrated {k : ℕ} {X Y : ℕ → ℝ} {a h : ℝ} (g : Graph k X Y a h) :
    integratedCentre k X Y a h = (0,0,h/4) := by
  have hp := g.mass
  have hh := g.height
  have hm : sliceX X Y k = graphArea k X Y*graphCentre k X Y := by
    unfold graphCentre
    rw [← slice_moment]
    field_simp
  have he : (fun t : ℝ => h*((1-t)*sliceX X Y k+t*a*sliceMass X Y k)*(1-t)^2) =
      fun t => (h*graphArea k X Y)*(((1-t)*graphCentre k X Y+t*a)*(1-t)^2) := by
    funext t
    rw [hm,slice_mass]
    ring
  unfold integratedCentre
  dsimp only
  rw [he,volume_value,integral_const_mul,slice_mass,slice_odd]
  simp only [mul_zero,integral_zero,zero_div,Prod.mk.injEq,true_and]
  constructor
  · have hc := g.centered
    unfold graphProjection at hc
    rw [section_mass] at hc
    rw [cancel_volume _ _ _ hp hh]
    exact hc
  · rw [integral_const_mul]
    have hc := height_centroid h
    rw [section_mass] at hc
    rw [cancel_volume _ _ _ hp hh]
    exact hc

def slicedCounts : Set ℕ :=
  {n | ∃ (k : ℕ) (X Y : ℕ → ℝ) (a h : ℝ),
    Graph k X Y a h ∧
    (∃! p, strictVertex (vertices k X Y a h) (integratedCentre k X Y a h) p) ∧
    n = (vertices k X Y a h).card}

theorem sliced_minimum : IsLeast slicedCounts 16 := by
  have he : slicedCounts = vertexCounts := by
    ext n
    constructor
    · rintro ⟨k,X,Y,a,h,g,hu,hv⟩
      rw [g.integrated] at hu
      exact ⟨k,X,Y,a,h,g,hu,hv⟩
    · rintro ⟨k,X,Y,a,h,g,hu,hv⟩
      exact ⟨k,X,Y,a,h,g,by rwa [g.integrated],hv⟩
  rw [he]
  exact mirror_minimum

#print axioms slice_odd
#print axioms sliced_minimum
#print axioms strip_height
#print axioms strip_odd
#print axioms strip_mass
#print axioms strip_moment
#print axioms slice_mass
#print axioms slice_moment
#print axioms volume_value
#print axioms Graph.integrated
end Pyramid
