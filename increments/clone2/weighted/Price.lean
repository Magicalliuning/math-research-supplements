import word_bound.Symmetric
import sos.FastBridge

/-! Integer coefficients of the two accepted masses. -/
noncomputable section
namespace Clone2.SOS.WordBound
open Matrix Clone2.Physical Clone2.SOS.Fast
open scoped ComplexOrder BigOperators InnerProductSpace

def scale (u v : ℕ) : ℤ := 4*(u:ℤ)*v

def prices (u v : ℕ) : ℕ → ℕ → ℤ × ℤ
  | 0, 0 => (scale u v,0)
  | 0, 1 => ((u:ℤ)^2,(v:ℤ)^2)
  | 0, 3 => ((u:ℤ)*v,0)
  | 1, 1 => (0,scale u v)
  | 1, 2 => (0,2*(u:ℤ)*v)
  | _, _ => (scale u v,scale u v)

theorem scale_cast (u v : ℕ) : (scale u v : ℝ) = 4*(u:ℝ)*v := by
  simp [scale]

theorem caps {dA dB : ℕ} {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (u v : ℕ) (x y : Fin 4) (a b : List ℕ) :
    (scale u v : ℝ)*|symMom U V ψ x y a b| ≤
      ((prices u v x.val y.val).1 : ℝ) * symMom U V ψ 0 0 [] [] +
      ((prices u v x.val y.val).2 : ℝ) * symMom U V ψ 1 1 [] [] := by
  have hm0 : mass U V ψ 0 = symMom U V ψ 0 0 [] [] := rfl
  have hm1 : mass U V ψ 1 = symMom U V ψ 1 1 [] [] := rfl
  have hm2 : mass U V ψ 2 = symMom U V ψ 1 1 [] [] := rfl
  have hm3 : mass U V ψ 3 = symMom U V ψ 0 0 [] [] := rfl
  have hs : 0 ≤ (u:ℝ)*v := by positivity
  have h0 : 0 ≤ (scale u v : ℝ) := by rw [scale_cast]; positivity
  by_cases hh : (x,y) = (0,0) ∨ (x,y) = (0,1) ∨ (x,y) = (0,3) ∨
      (x,y) = (1,1) ∨ (x,y) = (1,2)
  · simp only [Prod.mk.injEq] at hh
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have h := young_sym hU hV ψ (maskSame 0) (r:=1) (by norm_num) (by norm_num)
        zero_le_one zero_le_one a b
      rw [hm0] at h
      norm_num [prices,scale] at h ⊢
      linarith only [mul_le_mul_of_nonneg_left h hs]
    · have h := young_sym hU hV ψ mask01 (r:=2) (by norm_num) (by norm_num)
        (Nat.cast_nonneg u) (Nat.cast_nonneg v) a b
      rw [hm0,hm1] at h
      norm_num [prices,scale] at h ⊢
      exact h
    · have h := young_sym hU hV ψ mask03 (r:=4) (by norm_num) (by norm_num)
        zero_le_one zero_le_one a b
      rw [hm0,hm3] at h
      norm_num [prices,scale] at h ⊢
      linarith only [mul_le_mul_of_nonneg_left h hs]
    · have h := young_sym hU hV ψ (maskSame 1) (r:=1) (by norm_num) (by norm_num)
        zero_le_one zero_le_one a b
      rw [hm1] at h
      norm_num [prices,scale] at h ⊢
      linarith only [mul_le_mul_of_nonneg_left h hs]
    · have h := young_sym hU hV ψ mask12 (r:=2) (by norm_num) (by norm_num)
        zero_le_one zero_le_one a b
      rw [hm1,hm2] at h
      norm_num [prices,scale] at h ⊢
      linarith only [mul_le_mul_of_nonneg_left h hs]
  · have he : prices u v x.val y.val = (scale u v,scale u v) := by
      fin_cases x <;> fin_cases y <;> first | rfl | exact False.elim (hh (by decide))
    rw [he]
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (symMom_abs_le hU hV ψ x y a b) h0

def tagPrices (u v : ℕ) (t : TagN) : ℤ × ℤ :=
  if t.1 < 4 ∧ t.2.1 < 4 then prices u v t.1 t.2.1 else (0,0)

theorem tag_caps {dA dB : ℕ} {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (u v : ℕ) (t : TagN) :
    (scale u v : ℝ)*|evalTagN U V ψ t| ≤
      ((tagPrices u v t).1 : ℝ) * symMom U V ψ 0 0 [] [] +
      ((tagPrices u v t).2 : ℝ) * symMom U V ψ 1 1 [] [] := by
  unfold evalTagN tagPrices
  split_ifs with h
  · exact caps hU hV ψ u v ⟨_,h.1⟩ ⟨_,h.2⟩ _ _
  · simp

end Clone2.SOS.WordBound
