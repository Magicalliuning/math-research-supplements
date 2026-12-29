import Cell
import Reversal
-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- A positive integer scale w represents a unit update by adding w to a
-- success or failure numerator. Prior parameters are a/w, b/w, c/w, d/w.
namespace BerryGrid
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (exchange)
noncomputable section

def rising (w : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, s => s*rising w n (s+w)

lemma rising_end (n : ℕ) (w x : ℝ) :
    rising w (n+1) x = (x+n*w)*rising w n x := by
  induction n generalizing x with
  | zero => simp [rising]
  | succ n ih =>
    rw [show rising w (n+1+1) x = x*rising w (n+1) (x+w) from rfl,ih (x+w),
      show rising w (n+1) x = x*rising w n (x+w) from rfl,Nat.cast_succ]
    ring

lemma positive (n : ℕ) {w x : ℝ} (hw : 0 < w) (hx : 0 < x) : 0 < rising w n x := by
  induction n generalizing x with
  | zero => simp [rising]
  | succ n ih =>
    rw [rising]
    exact mul_pos hx (ih (by positivity))

def scale (n : ℕ) (w a b c d : ℕ) : ℝ :=
  rising w (n+1) ((a:ℝ)+b) * rising w (n+1) ((c:ℝ)+d)
abbrev g (n w a b c d : ℕ) :=
  BerryShift.gap n ((a:ℝ)/w) ((b:ℝ)/w) ((c:ℝ)/w) ((d:ℝ)/w)
abbrev signed (z : ℕ × ℕ) := (z.1:ℝ)-z.2

lemma scale_pos (n w a b c d : ℕ) (hw : 0 < w)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < scale n w a b c d :=
  mul_pos (positive _ (by positivity) (by positivity)) (positive _ (by positivity) (by positivity))

lemma clip {u v : ℕ} {S z : ℝ} (hs : 0 ≤ S) (h : (u:ℝ)-v=S*z) :
    ((u-v : ℕ):ℝ) = S*max z 0 := by
  rw [mul_max_of_nonneg _ _ hs,mul_zero,← h]
  rcases le_total v u with hv|hu
  · rw [Nat.cast_sub hv, max_eq_left (sub_nonneg.mpr (by exact_mod_cast hv))]
  rw [Nat.sub_eq_zero_of_le hu,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (by exact_mod_cast hu))]

lemma ratio (a b w : ℕ) (hw : 0 < w) :
    ((a:ℝ)/w)/(a/w+(b:ℝ)/w) = (a:ℝ)/(a+b) := by
  rw [← add_div,div_div_div_cancel_right₀ (by positivity)]

lemma shift (a w : ℕ) (hw : 0 < w) :
    (a:ℝ)/w + 1 = ((a+w:ℕ):ℝ)/w := by
  rw [Nat.cast_add,add_div,div_self (by positivity)]

lemma g_step (n w a b c d : ℕ) (hw : 0 < w)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    g (n+1) w a b c d =
      a/((a:ℝ)+b) * max (g n w (a+w) b c d) 0 +
      b/((a:ℝ)+b) * max (g n w a (b+w) c d) 0 -
      (c/((c:ℝ)+d) * max (-g n w a b (c+w) d) 0 +
       d/((c:ℝ)+d) * max (-g n w a b c (d+w)) 0) := by
  unfold g BerryShift.gap
  rw [exchange n _ _ _ _ (by positivity) (by positivity)]
  dsimp only
  rw [ratio a b w hw, ratio c d w hw, shift a w hw, shift b w hw,shift c w hw,shift d w hw]
  rw [← add_div,← add_div,
    div_div_div_cancel_right₀ (by positivity),div_div_div_cancel_right₀ (by positivity)]

lemma times_block (n : ℕ) (w a b c d u v : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (c+d+(n+1:ℝ)*w) *
      (a*(rising w (n+1) (a+w+b)*rising w (n+1) (c+d)*u)
       + b*(rising w (n+1) (a+(b+w))*rising w (n+1) (c+d)*v)) =
    rising w (n+2) (a+b)*rising w (n+2) (c+d)*(a/(a+b)*u+b/(a+b)*v) := by
  rw [rising_end (n+1) w (c+d), Nat.cast_succ,
    show rising w (n+2) (a+b)=(a+b)*rising w (n+1) (a+b+w) from rfl,
    show a+w+b = a+b+w by ring,show a+(b+w)=a+b+w by ring]
  field_simp

theorem grid (n w a b c d : ℕ) (hw : 0 < w)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    signed (cell w n a b c d) = scale n w a b c d * g n w a b c d := by
  induction n generalizing a b c d with
  | zero =>
    simp only [signed,cell,scale,g,rising, BerryShift.gap,pullFirst,pullSecond,value,
      Nat.cast_mul,Nat.cast_add,mul_one,add_zero,mul_zero,ratio a b w hw,ratio c d w hw]
    field_simp
  | succ n ih =>
    have h1 := clip (scale_pos n w (a+w) b c d hw (by omega) hb hc hd).le
      (ih _ _ _ _ (by omega) hb hc hd)
    have h2 := clip (scale_pos n w a (b+w) c d hw ha (by omega) hc hd).le
      (ih _ _ _ _ ha (by omega) hc hd)
    have z3 := ih a b (c+w) d ha hb (by omega) hd
    have z4 := ih a b c (d+w) ha hb hc (by omega)
    have h3 := clip (u:=(cell w n a b (c+w) d).2) (v:=(cell w n a b (c+w) d).1)
      (z:= -g n w a b (c+w) d) (scale_pos n w a b (c+w) d hw ha hb (by omega) hd).le
      (by unfold signed at z3; linarith only [z3])
    have h4 := clip (u:=(cell w n a b c (d+w)).2) (v:=(cell w n a b c (d+w)).1)
      (z:= -g n w a b c (d+w)) (scale_pos n w a b c (d+w) hw ha hb hc (by omega)).le
      (by unfold signed at z4; linarith only [z4])
    rw [g_step n w a b c d hw ha hb hc hd,mul_sub]
    simp only [cell,signed,Nat.cast_mul,Nat.cast_add,Nat.cast_one,h1,h2,h3,h4,scale]
    congr 1
    · exact times_block n _ _ _ _ _ _ _ (by positivity) (by positivity)
    · rw [mul_comm (rising _ (n+2) ((a:ℝ)+b)) (rising _ _ _)]
      conv_lhs =>
        rw [mul_comm (rising _ (n+1) ((a:ℝ)+b)) (rising _ _ _),
          mul_comm (rising _ (n+1) ((a:ℝ)+b)) (rising _ _ _)]
      exact times_block n _ _ _ _ _ _ _ (by positivity) (by positivity)

theorem grid_order (n w a b c d : ℕ) (hw : 0 < w)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < g n w a b c d ↔ (cell w n a b c d).2 < (cell w n a b c d).1 := by
  have ht := grid n w a b c d hw ha hb hc hd
  rw [← mul_pos_iff_of_pos_left (scale_pos n w a b c d hw ha hb hc hd), ← ht]
  unfold signed
  rw [sub_pos]
  exact Nat.cast_lt

end
end BerryGrid
#print axioms BerryGrid.grid
#print axioms BerryGrid.grid_order
