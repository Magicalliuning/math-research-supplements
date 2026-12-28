import Price
namespace Lens
open Real Mesh
def stride (h : ℕ) := div piBox (2*h)
def coord (h i : ℕ) := mul (num i) (stride h)
def sn (h i : ℕ) := trig true (coord h i)
def cs (h i : ℕ) := trig false (coord h i)
def sinGap (h a b : ℕ) (c : Bool) :=
  if c then sn h ((a+b)%(4*h))
  else if a ≤ b then sn h (b-a) else neg (sn h (a-b))
def cosGap (h a b : ℕ) := if a ≤ b then cs h (b-a) else cs h (a-b)
def tilt (z : ℤ) := div (num z) 1000
def normB (z : ℤ) := plus (num 1) (div (mul (tilt z) (tilt z)) 2)
def radius (h j a : ℕ) := radiusJ j (coord h a)
def dir (h a : ℕ) (z : ℤ) := dirJ (tilt z) (sn h a) (cs h a)
def rise (h a : ℕ) := verJ (sn h a) (cs h a)
def arc (h a b : ℕ) (c : Bool) :=
  sinJ c (sinGap h a b c) (if c then cs h ((a+b)%(4*h)) else cosGap h a b)
def dot (h a b : ℕ) := cosJ (sinGap h a b false) (cosGap h a b)

noncomputable section
def step (h : ℕ) := π/(2*(h:ℝ))
def theta (h i : ℕ) := i*step h
def tiltR (z : ℤ) := (z:ℝ)/1000
def angle {h R j : ℕ} (t : Place h R j) := t.a*step h

def axis {h R j : ℕ} (t : Place h R j) : Axis :=
  ⟨theta h t.i,if j=0 then 0 else step h⟩

variable {h R j a b : ℕ}
theorem stepPos (p : 0 < h) : 0 < step h := by unfold step; positivity
theorem turn (p : 0 < h) : (4*h:ℝ)*step h=2*π := by
  unfold step
  field_simp
  ring
theorem halfTurn (p : 0 < h) : (h:ℝ)*step h=π/2 := by linarith only [turn p]
theorem strideH (p : 0 < h) : Has (stride h) (step h) := by
  simpa [step,stride] using pi_ok.div (show 0 < 2*h by omega)
theorem coordH (p : 0 < h) (i : ℕ) : Has (coord h i) (theta h i) :=
  (nat i).mul (strideH p)
theorem coordSize (p : 0 < h) (a₀ : a ≤ 4*h) : |theta h a| ≤ 7 := by
  have z := stepPos p
  have e : (a:ℝ) ≤ 4*h := by exact_mod_cast a₀
  rw [theta,abs_of_nonneg (by positivity : 0 ≤ (a:ℝ)*step h)]
  linarith only [mul_le_mul_of_nonneg_right e z.le,turn p,Real.pi_lt_d2]

theorem snH (p : 0 < h) (a₀ : a ≤ 4*h) : Has (sn h a) (sin (theta h a)) :=
  (coordH p a).trig true (coordSize p a₀)
theorem csH (p : 0 < h) (a₀ : a ≤ 4*h) : Has (cs h a) (cos (theta h a)) :=
  (coordH p a).trig false (coordSize p a₀)

theorem wrap (p : 0 < h) (a b : ℕ) :
    theta h a+theta h b=theta h ((a+b)%(4*h))+(((a+b)/(4*h):ℕ):ℝ)*(2*π) := by
  have w := congrArg (fun i : ℕ => (i:ℝ)*step h) (Nat.mod_add_div (a+b) (4*h))
  push_cast at w
  unfold theta
  rw [← turn p]
  linarith only [w]

theorem wrapH (p : 0 < h) (a b : ℕ) :
    Has (sn h ((a+b)%(4*h))) (sin (theta h a+theta h b)) ∧
    Has (cs h ((a+b)%(4*h))) (cos (theta h a+theta h b)) := by
  rw [wrap p a b,sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi]
  have hh := (Nat.mod_lt (a+b) (show 0 < 4*h by omega)).le
  exact ⟨snH p hh,csH p hh⟩

theorem gapH (p : 0 < h) (ha : a ≤ 4*h) (hb : b ≤ 4*h) :
    Has (sinGap h a b false) (sin (theta h b-theta h a)) ∧
    Has (cosGap h a b) (cos (theta h b-theta h a)) := by
  by_cases z : a ≤ b
  · have e : theta h b-theta h a = theta h (b-a) := by
      unfold theta; rw [Nat.cast_sub z]; ring
    simp only [e,sinGap,cosGap,if_pos z,Bool.false_eq_true,if_false]
    exact ⟨snH p (by omega),csH p (by omega)⟩
  · have e : theta h b-theta h a = -theta h (a-b) := by
      unfold theta; rw [Nat.cast_sub (by omega : b ≤ a)]; ring
    simp only [e,sinGap,cosGap,if_neg z,Bool.false_eq_true,if_false,sin_neg,cos_neg]
    exact ⟨(snH p (by omega)).neg,csH p (by omega)⟩

theorem tiltH (z : ℤ) : Has (tilt z) (tiltR z) := by
  simpa [tilt,tiltR] using (lit z).div (by decide : 0<1000)
theorem normH (z : ℤ) : Has (normB z) (bias (tiltR z)) := by
  simpa [normB,bias,sq] using one.add (((tiltH z).mul (tiltH z)).div (by decide : 0<2))

theorem axisH (p : 0 < h) (t : Place h R j) : |(axis t).h| ≤ step h := by
  by_cases e : j=0 <;> simp [axis,e,(stepPos p).le,abs_of_pos (stepPos p)]

theorem axisAt (t : Place h R j) : (axis t).atP t.t = angle t := by
  by_cases e : j=0
  · have z := t.hi
    simp [top,e] at z
    have hn : t.a = 0 := z.elim (fun w => (not_lt_of_ge t.nn w).elim) id
    simp [axis,Axis.atP,e,theta,Place.i,hn,angle]
  · simp [axis,Axis.atP,e,theta,Place.t,angle]
    ring

theorem axisCorner (t : Place h R j) (i : Bool) :
    (axis t).atP (bit i) = theta h (t.ang i) := by
  by_cases e : j=0
  · have z := t.lt
    have k : t.i=0 := by simpa [width,e] using z
    simp [axis,Axis.atP,e,k,Place.ang,atA]
  · cases i <;> simp [axis,Axis.atP,e,theta,Place.ang,atA,bit]
    ring

theorem small (t : Place h R j) (i : Bool) : t.ang i ≤ 4*h :=
  (t.nodeBound i).trans (min_le_left _ _)

end
end Lens
