import BoundaryMain
-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- Resolve the terminal boundary for every positive real pair of priors.
namespace BerryBuffer
open BerryLow
noncomputable section
variable {h i j : ℕ} {r : ℝ} {X Y A B C : Arm}

lemma Row.difference (e : Row h i j r X Y A B C) :
    (p (D C)-p (D B))*(s C+1)*(s B+1) ≤ r*(s Y-s X) := by
  have ca : p (D C)*(s C+1)=C.a := by
    rw [pD]; exact div_mul_cancel₀ _ (add_pos (s_pos C) one_pos).ne'
  have ba : p (D B)*(s B+1)=B.a := by
    rw [pD]; exact div_mul_cancel₀ _ (add_pos (s_pos B) one_pos).ne'
  have prod : (p (D C)-p (D B))*(s C+1)*(s B+1) =
      C.a*(s B+1)-B.a*(s C+1) := by
    rw [sub_mul,sub_mul,ca,mul_right_comm (p (D B)),ba]
  have x : r*s X=X.a := by rw [← e.initial.small,ps]
  have y : r*s Y=Y.a := by rw [← e.initial.large,ps]
  rw [prod,e.b,e.c,e.left,e.right,← x,← y]
  linarith only [mul_nonneg (sub_nonneg.mpr e.above) (sub_nonneg.mpr e.initial.order)]

lemma Row.weighted (e : Row h i j r X Y A B C) : p A*s A=r*s Y := by
  rw [ps,e.a,← e.initial.large,ps]

lemma Row.charged (e : Row h i j r X Y A B C) :
    p (D C)-p (D B) ≤ p A-p (D A) := by
  have z : r*(s Y-s X) ≤ p A*s A := by
    rw [e.weighted]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (s_pos X).le) e.initial.pos.le
  have u := e.difference.trans z
  have c : (s A+1)*s A ≤ (s C+1)*(s B+1) :=
    mul_le_mul (by linarith only [e.mass,e.mass_order]) (by linarith only [e.mass])
      (s_pos A).le (add_pos (s_pos C) one_pos).le
  rw [moveD,le_div_iff₀ (add_pos (s_pos A) one_pos)]
  rcases le_total (p (D C)-p (D B)) 0 with d|d
  · exact (mul_nonpos_of_nonpos_of_nonneg d (add_pos (s_pos A) one_pos).le).trans (p_nonneg A)
  apply le_of_mul_le_mul_right _ (s_pos A)
  linarith only [u,mul_le_mul_of_nonneg_left c d]

lemma Row.near_charge (e : Row h i 1 r X Y A B C) :
    p (D C)-p (D B)+p A/(s C+1) ≤ p A-p (D A) := by
  have order : s A < s C := by linarith only [e.mass,e.mass_order]
  have l : p A*s A=r*s Y := e.weighted
  have j1 := e.fresh
  rw [Nat.cast_one] at j1
  have r0 : p A ≤ r := by
    apply le_of_mul_le_mul_right _ (s_pos Y)
    linarith only [l,congrArg (fun z => p A*z) j1,p_pos A]
  have z : r*(s Y-s X) ≤ p A*(s C-s A) := by
    have d : s Y-s X+1 ≤ s C-s A := by linarith only [e.left,e.right,e.mass]
    linarith only [l,congrArg (fun z => p A*z) j1,
      mul_nonneg (sub_nonneg.mpr r0) (s_pos X).le,mul_le_mul_of_nonneg_left d (p_nonneg A)]
  have charge : (p (D C)-p (D B))*(s C+1)*(s A+1) ≤ p A*(s C-s A) := by
    rcases le_total (p (D C)-p (D B)) 0 with d|d
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg d
        (add_pos (s_pos C) one_pos).le) (add_pos (s_pos A) one_pos).le).trans
          (mul_nonneg (p_nonneg A) (sub_nonneg.mpr order.le))
    exact (mul_le_mul_of_nonneg_left (by linarith only [e.mass] : s A+1 ≤ s B+1)
      (mul_nonneg d (add_pos (s_pos C) one_pos).le)).trans (e.difference.trans z)
  have c0 := s_pos C
  have a0 := s_pos A
  rw [moveD]
  field_simp
  linarith only [charge]

lemma Row.above_two (e : Row h i j r X Y A B C) (two : 2 ≤ j) :
    p A ≤ p (D (D C)) := by
  rw [pD,sD,le_div_iff₀ (by have := s_pos C; positivity)]
  change p A*(s C+1+1) ≤ C.a
  rw [e.right,e.c,← e.a,← ps A,e.fresh]
  have high : p A ≤ r := by
    apply le_of_mul_le_mul_right _ (s_pos Y)
    have t := e.weighted
    rw [e.fresh] at t
    linarith only [t,mul_nonneg (p_nonneg A) (Nat.cast_nonneg (α:=ℝ) j)]
  have two' : (2:ℝ) ≤ j := by exact_mod_cast two
  linarith only [mul_le_mul_of_nonneg_right high (Nat.cast_nonneg (α:=ℝ) i),e.above,
    mul_le_mul_of_nonneg_left two' (p_nonneg A)]

lemma Row.above_one (e : Row h i 1 r X Y A B C) :
    p A ≤ p (D C) := by
  rw [pD,le_div_iff₀ (add_pos (s_pos C) one_pos)]
  rw [e.right,e.c,← e.a,← ps A,e.fresh,Nat.cast_one]
  have high : p A ≤ r := by
    apply le_of_mul_le_mul_right _ (s_pos Y)
    have t := e.weighted
    rw [e.fresh,Nat.cast_one] at t
    linarith only [t,p_nonneg A]
  linarith only [mul_le_mul_of_nonneg_right high (Nat.cast_nonneg (α:=ℝ) i),e.above]

theorem base_last (e : Row h i j r X Y A B C) (has : 1 ≤ j) :
    G 1 (D C) A ≤ G 0 (D B) (D A) := by
  have z : 0 ≤ negAvg 0 (D C) A := add_nonneg
    (mul_nonneg (p_nonneg _) (F_nonneg _ _ _))
    (mul_nonneg (q_nonneg _) (F_nonneg _ _ _))
  rw [G_succ,G_zero]
  rcases (show j=1 ∨ 2≤j by omega) with rfl|more
  · have b := neg_zero A (D C)
    rw [max_eq_left (sub_nonneg.mpr e.above_one),sD] at b
    have c : p A/(s C+1+1) ≤ p A/(s C+1) :=
      div_le_div_of_nonneg_left (p_nonneg A) (add_pos (s_pos C) one_pos)
        (le_add_of_nonneg_right zero_le_one)
    rw [gain_exchange]
    linarith only [b,z,c,e.near_charge]
  have low := e.above_two more
  have high := low.trans ((pD_lt (D C)).le.trans (p_ltW (D C)).le)
  have gh : 0 ≤ G 0 (W (D C)) A := by rw [G_zero];exact sub_nonneg.mpr high
  have gl : 0 ≤ G 0 (D (D C)) A := by rw [G_zero];exact sub_nonneg.mpr low
  rw [posAvg,J_eq _ gh,J_eq _ gl,G_zero,G_zero]
  linarith only [p_avg (D C),z,e.charged]

end
end BerryBuffer
#print axioms BerryBuffer.Row.difference
#print axioms BerryBuffer.Row.charged
#print axioms BerryBuffer.Row.near_charge
#print axioms BerryBuffer.base_last

namespace BerryBuffer
open BerryLow

def Longer : Prop :=
  ∀ (r : ℝ) (X Y A B C : Arm) (h i j : ℕ), Row (h+1) i j r X Y A B C →
    i = ⌊1/r⌋₊ → 1 ≤ j → h+1+j ≤ i → 0 < h →
    J (h+1) (D C) A ≤ J h (D B) (D A)

theorem last_iff_longer : LastTest ↔ Longer := by
  constructor
  · exact fun t r X Y A B C h i j e f g k _ => t r X Y A B C h i j e f g k
  intro t r X Y A B C h i j e f g k
  rcases Nat.eq_zero_or_pos h with rfl|pos
  · exact max_le_max_right _ (base_last e g)
  exact t r X Y A B C h i j e f g k pos

end BerryBuffer
#print axioms BerryBuffer.last_iff_longer
