import FirstMark

/-! Closed rectangle tests, including their boundaries. -/
namespace V13.ShortFan
open V13.Shell

def S : ℤ := 32768

structure Rect where
  xl : ℤ
  xh : ℤ
  yl : ℤ
  yh : ℤ

def domain : Rect := ⟨-S,S,0,S⟩
def Rect.has (T : Rect) (x y : ℝ) :=
  T.xl ≤ x ∧ x ≤ T.xh ∧ T.yl ≤ y ∧ y ≤ T.yh

def Rect.check (T : Rect) (f : ℤ → ℤ → Bool) :=
  f T.xl T.yl && f T.xl T.yh && f T.xh T.yl && f T.xh T.yh

def Rect.atFour (T : Rect) (f : ℝ → ℝ → Prop) :=
  f T.xl T.yl ∧ f T.xl T.yh ∧ f T.xh T.yl ∧ f T.xh T.yh

theorem ofCheck {T : Rect} {f : ℤ → ℤ → Bool} {g : ℝ → ℝ → Prop}
    (h : T.check f = true) (each : ∀ a b : ℤ, f a b = true → g a b) :
    T.atFour g := by
  simp only [Rect.check,Bool.and_eq_true] at h
  exact ⟨each _ _ h.1.1.1,each _ _ h.1.1.2,each _ _ h.1.2,each _ _ h.2⟩

variable {T : Rect} {x y a b c : ℝ}

theorem cornerMin (ok : T.has x y) (b c : ℝ) :
    ∃ u v : ℝ, (u = T.xl ∨ u = T.xh) ∧ (v = T.yl ∨ v = T.yh) ∧
      b*u+c*v ≤ b*x+c*y := by
  obtain ⟨u,hu,w⟩ : ∃ u : ℝ, (u = T.xl ∨ u = T.xh) ∧ b*u ≤ b*x := by
    rcases le_total 0 b with h|h
    · exact ⟨_,.inl rfl,mul_le_mul_of_nonneg_left ok.1 h⟩
    exact ⟨_,.inr rfl,mul_le_mul_of_nonpos_left ok.2.1 h⟩
  rcases le_total 0 c with h|h
  · exact ⟨u,_,hu,.inl rfl,add_le_add w (mul_le_mul_of_nonneg_left ok.2.2.1 h)⟩
  exact ⟨u,_,hu,.inr rfl,add_le_add w (mul_le_mul_of_nonpos_left ok.2.2.2 h)⟩

theorem linearTest (ok : T.has x y) (h : T.atFour (fun i j => 0 ≤ a + b*i + c*j)) :
    0 ≤ a + b*x + c*y := by
  obtain ⟨u,v,hu,hv,le⟩ := cornerMin ok b c
  have l : 0 ≤ a + b*u + c*v := by
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    exact h.2.2.2
  linarith only [l,le]

theorem integerTest (ok : T.has x y) {a b c : ℤ}
    (h : T.check (fun i j => decide (0 ≤ a+b*i+c*j)) = true) :
    0 ≤ (a:ℝ) + b*x + c*y := by
  apply linearTest ok
  refine ofCheck h ?_
  intro i j t
  simp only [decide_eq_true_eq] at t
  exact_mod_cast t

def hitTest (T : Rect) (a b : ℤ) :=
  decide (0 < T.yl ∧ 0 ≤ b) &&
  T.check (fun x y => decide (0 ≤ 0 + -b*x + a*y)) &&
  T.check (fun x y => decide (0 ≤ -(S*b) + b*x + (1000-a)*y))

theorem included (ok : T.has x y) {a b : ℤ} (h : hitTest T a b = true) :
    reaches (x/S) (y/S) ((a:ℝ)/1000) ((b:ℝ)/1000) := by
  simp only [hitTest,Bool.and_eq_true] at h
  have h0 := of_decide_eq_true h.1.1
  have yl : 0 < (T.yl:ℝ) := by exact_mod_cast h0.1
  have nb : 0 ≤ (b:ℝ) := by exact_mod_cast h0.2
  have py := yl.trans_le ok.2.2.1
  have l := integerTest ok h.1.2
  have u := integerTest ok h.2
  norm_num [S] at l u ⊢
  exact ⟨by positivity,by positivity,by linarith only [l],by linarith only [u]⟩

end V13.ShortFan
#print axioms V13.ShortFan.linearTest
#print axioms V13.ShortFan.integerTest
#print axioms V13.ShortFan.included
