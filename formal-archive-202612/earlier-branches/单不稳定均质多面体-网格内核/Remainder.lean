import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Bridge

/-! Unit-cell interpolation, including the mixed fourth derivative price.
Derivative data refer to the unit parameter, absorbing the mesh spacing. -/
namespace Remainder
open Set
noncomputable section
def mix (t x y : ℝ) : ℝ := (1-t)*x+t*y

theorem mix_le {a b c d t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h : a ≤ c) (k : b ≤ d) :
    mix t a b ≤ mix t c d :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left k ht.1)

theorem mix_mono {a b c t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h : a ≤ c) (k : b ≤ c) :
    mix t a b ≤ c := by
  have u := mix_le ht h k
  unfold mix at *
  linarith only [u]

theorem secant {f g k : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (j : ∀ x, HasDerivAt g (k x) x) (pos : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ k x)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : f t ≤ mix t (f 0) (f 1) := by
  have u : ConvexOn ℝ (Icc (0:ℝ) 1) f :=
    convexOn_of_hasDerivWithinAt2_nonneg (f':=g) (f'':=k) (convex_Icc _ _)
      (fun x _ => (h x).continuousAt.continuousWithinAt)
      (fun x _ => (h x).hasDerivWithinAt) (fun x _ => (j x).hasDerivWithinAt)
      (fun x hx => pos x (interior_subset hx))
  simpa [smul_eq_mul,mix] using
    u.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

def R (a b x : ℝ) := ((2*a+b)/6)*x - (a/2)*x^2 + ((a-b)/6)*x^3
def S (a b x : ℝ) := (2*a+b)/6 - a*x + ((a-b)/2)*x^2

theorem first (a b x : ℝ) : HasDerivAt (R a b) (S a b x) x := by
  have h := hasDerivAt_id' x
  unfold R S
  convert ((h.const_mul ((2*a+b)/6)).sub ((h.pow 2).const_mul (a/2))).add
    ((h.pow 3).const_mul ((a-b)/6)) using 1
  <;> first | rfl | (norm_num; ring)

theorem second (a b x : ℝ) : HasDerivAt (S a b) (-mix x a b) x := by
  have h := hasDerivAt_id' x
  unfold S mix
  convert (((h.const_mul a).const_sub ((2*a+b)/6)).add
    ((h.pow 2).const_mul ((a-b)/2))) using 1
  <;> first | rfl | (norm_num; ring)

theorem barrier {f g k : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (j : ∀ x, HasDerivAt g (k x) x) {a b : ℝ}
    (up : ∀ x ∈ Icc (0:ℝ) 1, -k x ≤ mix x a b)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    f t ≤ mix t (f 0) (f 1)+t*(1-t)/2*((2-t)*a+(1+t)*b)/3 := by
  have z := secant (f:=fun x => f x-R a b x) (g:=fun x => g x-S a b x)
    (k:=fun x => k x- -mix x a b)
    (fun x => (h x).sub (first a b x)) (fun x => (j x).sub (second a b x))
    (fun x hx => by linarith only [up x hx]) ht
  unfold R mix at *
  linarith only [z]

theorem quadratic {f g k : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (j : ∀ x, HasDerivAt g (k x) x) {A : ℝ} (ha : 0 ≤ A)
    (up : ∀ x ∈ Icc (0:ℝ) 1, -k x ≤ A)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : f t ≤ mix t (f 0) (f 1)+A/8 := by
  have z := barrier h j (a:=A) (b:=A)
    (fun x hx => by unfold mix; linarith only [up x hx]) ht
  linarith only [z,mul_nonneg ha (sq_nonneg (1-2*t))]

structure C4 (f k : ℝ → ℝ) (J K : ℝ) where
  g : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  d1 : ∀ x, HasDerivAt f (g x) x
  d2 : ∀ x, HasDerivAt g (k x) x
  d3 : ∀ x, HasDerivAt k (p x) x
  d4 : ∀ x, HasDerivAt p (q x) x
  j0 : 0 ≤ J
  k0 : 0 ≤ K
  third : ∀ x ∈ Icc (0:ℝ) 1, |p x| ≤ J
  fourth : ∀ x ∈ Icc (0:ℝ) 1, q x ≤ K

theorem one {f k : ℝ → ℝ} {J K : ℝ} (h : C4 f k J K)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    f t ≤ mix t (f 0) (f 1) +
      (mix t (max 0 (-k 0)) (max 0 (-k 1))+J/3+K/8)/8 := by
  have e : ∀ x ∈ Icc (0:ℝ) 1, -k x ≤ mix x (-k 0+K/8) (-k 1+K/8) := by
    intro x hx
    have u := quadratic (f:=fun y => -k y) (g:=fun y => -h.p y) (k:=fun y => -h.q y)
      (fun y => (h.d3 y).neg) (fun y => (h.d4 y).neg) h.k0
      (fun y hy => by simpa using h.fourth y hy) hx
    unfold mix at *
    linarith only [u]
  obtain ⟨y,hy,p⟩ := exists_hasDerivAt_eq_slope k h.p (zero_lt_one : (0:ℝ)<1)
    (fun x _ => (h.d3 x).continuousAt.continuousWithinAt) (fun x _ => h.d3 x)
  simp only [sub_zero,div_one] at p
  have u := h.third y (Ioo_subset_Icc_self hy)
  rw [p,abs_le] at u
  have v := Paths.cubic (p:=-k 0) (q:=-k 1) (K:=J) ht.1 ht.2
    (by linarith only [u.2]) (by linarith only [u.1])
  have s := barrier h.d1 h.d2 e ht
  have nn : 0 ≤ mix t (max 0 (-k 0)) (max 0 (-k 1))+J/3+K/8 :=
    add_nonneg (add_nonneg (add_nonneg
     (mul_nonneg (sub_nonneg.mpr ht.2) (le_max_left _ _)) (mul_nonneg ht.1 (le_max_left _ _)))
     (div_nonneg h.j0 (by norm_num))) (div_nonneg h.k0 (by norm_num))
  have f₁ := mul_le_mul_of_nonneg_left v (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  have f₂ := mul_nonneg nn (sq_nonneg (1-2*t))
  unfold mix at *
  linarith only [s,f₁,f₂]

abbrev U := Icc (0:ℝ) 1
abbrev Plane := ℝ → ℝ → ℝ
def bi (u v : ℝ) (f : Plane) :=
  mix u (mix v (f 0 0) (f 0 1)) (mix v (f 1 0) (f 1 1))

structure Bi (F X Y : Plane) (J L K N M : ℝ) where
  along : ∀ b, C4 (fun a => F a b) (fun a => X a b) J K
  across : ∀ a, C4 (F a) (Y a) L N
  p : Plane
  q : Plane
  dx : ∀ a b, HasDerivAt (X a) (p a b) b
  dxx : ∀ a b, HasDerivAt (p a) (q a b) b
  nm : 0 ≤ M
  mixed : ∀ a b, b ∈ U → q a b ≤ M

variable {F X Y : Plane} {J L K N M : ℝ}

def adjust (F X Y : Plane) (J L K N M a b : ℝ) :=
  F a b+(max 0 (-X a b)+max 0 (-Y a b)+(J+L)/3+(K+N+M)/8)/8

theorem two (h : Bi F X Y J L K N M) {u v : ℝ} (hu : u ∈ U) (hv : v ∈ U) :
    F u v ≤ bi u v (adjust F X Y J L K N M) := by
  have endpoint (a : ℝ) :
      F a v+ (max 0 (-X a v)+J/3+K/8)/8 ≤
      mix v (adjust F X Y J L K N M a 0) (adjust F X Y J L K N M a 1) := by
    have z := quadratic (f:=fun y => -X a y) (g:=fun y => -h.p a y) (k:=fun y => -h.q a y)
      (fun y => (h.dx a y).neg) (fun y => (h.dxx a y).neg) h.nm
      (fun y hy => by simpa using h.mixed a y hy) hv
    have z' : max 0 (-X a v) ≤ mix v (max 0 (-X a 0)) (max 0 (-X a 1))+M/8 := by
      apply max_le
      · exact add_nonneg (add_nonneg
          (mul_nonneg (sub_nonneg.mpr hv.2) (le_max_left _ _))
          (mul_nonneg hv.1 (le_max_left _ _))) (div_nonneg h.nm (by norm_num))
      · exact z.trans (add_le_add_left (mix_le hv (le_max_right _ _) (le_max_right _ _)) _)
    have r := one (h.across a) hv
    unfold adjust mix at *
    linarith only [z',r]
  have z := mix_le hu (endpoint 0) (endpoint 1)
  have r := one (h.along v) hu
  unfold bi mix at *
  linarith only [z,r]

theorem corners {f g : Plane} {u v : ℝ} (hu : u ∈ U) (hv : v ∈ U)
    (h : ∀ a ∈ ({0,1} : Set ℝ), ∀ b ∈ ({0,1} : Set ℝ), f a b ≤ g a b) :
    bi u v f ≤ bi u v g := by
  apply mix_le hu <;> apply mix_le hv <;> apply h <;> simp

/-- Node enclosures involve just four points, never a continuous cell estimate. -/
theorem enclosed (h : Bi F X Y J L K N M) {u v : ℝ} (hu : u ∈ U) (hv : v ∈ U)
    (g : Plane) (e : ∀ a ∈ ({0,1} : Set ℝ), ∀ b ∈ ({0,1} : Set ℝ),
        adjust F X Y J L K N M a b ≤ g a b) : F u v ≤ bi u v g :=
  (two h hu hv).trans (corners hu hv e)

end
end Remainder
