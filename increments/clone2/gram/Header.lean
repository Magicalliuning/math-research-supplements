import gram.Squares
noncomputable section
namespace Clone2.Gram

/-- The two bare coefficients and five absolute class totals are rounded up. -/
structure Profile where
  d0 : ℝ
  d1 : ℝ
  r00 : ℝ
  r01 : ℝ
  r03 : ℝ
  r11 : ℝ
  r12 : ℝ

def capA (v : Profile) :=
  (v.d0+v.r00+((27/25)*v.r01+v.r03)/4)/10^14

def capB (v : Profile) :=
  (v.d1+v.r11+v.r01/(4*(27/25))+v.r12/2)/10^14

def total (v : Profile) (a b : ℝ) :=
  (v.d0*a + v.d1*b + v.r00*a + v.r01*((27/25)*a+b/(27/25))/4 +
    v.r03*a/4 + v.r11*b + v.r12*b/2)/10^14

theorem collect (v : Profile) (a b : ℝ) :
    total v a b = capA v*a+capB v*b := by
  unfold total capA capB
  ring

theorem closing {v : Profile} {s a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : a+b = 1/2)
    (hA : capA v < 8*s) (hB : capB v < 8*s) : total v a b < 4*s := by
  rw [collect]
  have he := congrArg (fun t : ℝ => 8*s*t) hn
  rcases ha.eq_or_lt with h|h
  · have hp : 0 < b := by linarith
    linarith only [he,mul_lt_mul_of_pos_right hB hp,mul_le_mul_of_nonneg_right hA.le ha]
  · linarith only [he,mul_lt_mul_of_pos_right hA h,mul_le_mul_of_nonneg_right hB.le hb]

variable {I J K H : Type*} [Fintype I] [Fintype J] [Fintype K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Comparison (J K I H : Type*) [Fintype J] [Fintype K] [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (lo hi : ℝ) (U V : Profile) (z : ℝ) where
  a : ℝ
  b : ℝ
  posA : 0 ≤ a
  posB : 0 ≤ b
  mass : a+b = 1/2
  moment : I → ℝ
  envelope : I → ℝ
  caps : ∀ i, |moment i| ≤ envelope i
  intercept : I → ℝ
  slope : I → ℝ
  gramVec : J → H
  factor : J → K → ℝ
  signed : ℝ
  nullTerm : ℝ
  bound : z ≤ signed
  vanish : nullTerm = 0
  expand : product (line intercept slope z) moment = signed + form gramVec factor + nullTerm
  profileLo : (∑ i, |line intercept slope (4*lo) i| *envelope i) ≤ total U a b
  profileHi : (∑ i, |line intercept slope (4*hi) i| *envelope i) ≤ total V a b

theorem rejects {lo hi z : ℝ} {U V : Profile} (hz : 4*lo ≤ z) (hp : z < 4*hi)
    (c : Comparison J K I H lo hi U V z)
    (hU : capA U < 8*lo ∧ capB U < 8*lo)
    (hV : capA V < 8*hi ∧ capB V < 8*hi) : False := by
  have h₀ := (weighted_bound c.moment c.envelope c.caps
    (line c.intercept c.slope (4*lo))).trans c.profileLo
  have h₁ := (weighted_bound c.moment c.envelope c.caps
    (line c.intercept c.slope (4*hi))).trans c.profileHi
  exact contradiction_at hz hp _ _ _ c.signed c.bound c.gramVec c.factor c.nullTerm
    c.vanish c.expand
    (h₀.trans_lt (closing c.posA c.posB c.mass hU.1 hU.2))
    (h₁.trans_lt (closing c.posA c.posB c.mass hV.1 hV.2))

end Clone2.Gram
