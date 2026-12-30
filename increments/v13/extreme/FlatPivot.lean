import SelectRows
import TwoAxes

/-!
At a rank-two maximizer two projected tests fix the in-plane metric up to
scale. The proof perturbs the face of the semidefinite cone, without making
the original three-dimensional hull degenerate.
-/
open Filter Topology
noncomputable section
namespace V13.Orbit.Extreme

variable {ι : Type} {v : ι → E} {p : ι → ι} {r : ι} {a b : E}

abbrev Two := Fin 2 → ℝ

def crossTerm (a b : E) := projCoord (a+b) - projCoord a - projCoord b

def tang (a b : E) (u : Two) : Six := u 0 • projCoord a + u 1 • crossTerm a b

theorem evalTang (a b : E) (u : Two) (x y : E) :
    evaluate x y (tang a b u) =
      u 0 * (inner ℝ a x * inner ℝ a y) +
        u 1 * (inner ℝ a x * inner ℝ b y + inner ℝ b x * inner ℝ a y) := by
  simp only [tang,crossTerm,map_add,map_sub,map_smul,smul_eq_mul,evalProj,inner_add_left]
  ring

def flatRow (v : ι → E) (p : ι → ι) (a b : E) (i : ι) : Two →ₗ[ℝ] ℝ where
  toFun u := u 0 * loss v p a i + u 1 * mix v p a b i
  map_add' x y := by simp only [Pi.add_apply];ring
  map_smul' x y := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

theorem atTang (v : ι → E) (p : ι → ι) (a b : E) (i : ι) (u : Two) :
    testRow v p i (tang a b u) = flatRow v p a b i u := by
  rw [testRow,evalTang]
  rfl

theorem closePositive {f : ℝ → ℝ} (c : Continuous f) (h : 0 < f 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < f t :=
  continuousAt_const.eventually_lt c.continuousAt h

theorem smallPlane (a b : E) (u : Two) (k : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), psd (shadow a b + t • (tang a b u - k • shadow a b)) := by
  have e₁ : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1/2+t*(u 0-k) :=
    closePositive (by fun_prop) (by norm_num)
  have e₂ : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1/2-t*k :=
    closePositive (by fun_prop) (by norm_num)
  have e₃ : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1/2+t*u 1 :=
    closePositive (by fun_prop) (by norm_num)
  have e₄ : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1/2-t*u 1 :=
    closePositive (by fun_prop) (by norm_num)
  filter_upwards [e₁,e₂,e₃,e₄] with t h₁ h₂ h₃ h₄
  intro x
  rw [map_add,map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,evalTang,shadowEval]
  let A := inner ℝ a x
  let B := inner ℝ b x
  linarith only [mul_nonneg h₁.le (sq_nonneg A),mul_nonneg h₂.le (sq_nonneg B),
    mul_nonneg h₃.le (sq_nonneg (A+B)),mul_nonneg h₄.le (sq_nonneg (A-B))]

theorem noRadial (na : a ≠ 0) (nb : b ≠ 0) (ab : inner ℝ a b = 0)
    {u : Two} {k : ℝ} (h : tang a b u = k • shadow a b) : u = 0 := by
  have ba : inner ℝ b a = 0 := (real_inner_comm _ _).trans ab
  have aa : inner ℝ a a ≠ 0 := inner_self_ne_zero.mpr na
  have bb : inner ℝ b b ≠ 0 := inner_self_ne_zero.mpr nb
  have val (x y : E) := congrArg (evaluate x y) h
  have eq := val b b
  simp only [evalTang,map_smul,smul_eq_mul,shadowEval,ab,zero_mul,mul_zero,add_zero,zero_add] at eq
  have zero : k = 0 := (mul_eq_zero.mp eq.symm).resolve_right (mul_ne_zero bb bb)
  have aa' := val a a
  have ab' := val a b
  simp only [evalTang,map_smul,smul_eq_mul,zero,ab,ba,zero_mul,mul_zero,add_zero,zero_add] at aa' ab'
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp aa').resolve_right (mul_ne_zero aa aa)
  · exact (mul_eq_zero.mp ab').resolve_right (mul_ne_zero aa bb)

def fixedPlane (v : ι → E) (r : ι) (p : ι → ι) (a b : E) :=
  ∃ f : Fin 2 ↪ ι, (∀ j, activeOnly v r p a b (f j)) ∧
    ∀ u, (∀ j, flatRow v p a b (f j) u = 0) → u=0

variable [Fintype ι]

theorem twoTight (m : extremal v r p (shadow a b))
    (na : a ≠ 0) (nb : b ≠ 0) (ab : inner ℝ a b = 0) : fixedPlane v r p a b := by
  apply squareRows (activeOnly v r p a b) (flatRow v p a b) (show Module.finrank ℝ Two = 2 by
    simp [Two])
  intro u h
  let k := tr (tang a b u)
  have traceD : tr (tang a b u - k • shadow a b) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,m.1.1,mul_one];exact sub_self _
  have eq (i) (hi : tightAt v r p (shadow a b) i) :
      testRow v p i (tang a b u - k • shadow a b) = 0 := by
    rw [map_sub,map_smul,hi.2,smul_zero,sub_zero,atTang]
    exact h i hi
  exact noRadial na nb ab (sub_eq_zero.mp (rigid m traceD eq (smallPlane a b u k)))

end V13.Orbit.Extreme

#print axioms V13.Orbit.Extreme.smallPlane
#print axioms V13.Orbit.Extreme.twoTight
