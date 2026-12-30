import Separation
-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryLattice
open BerryCrossing
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (monotone_gap swap_gap)

theorem real_window (N : ℕ) (a b c d p δ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hm : a+b ≤ c+d)
    (hl : c/(c+d) ≤ p) (hu : p ≤ a/(a+b)) (hδ : 0 < δ)
    (sep : Separated N (1-p) δ)
    (bound : (1-p)*((N:ℝ)-2)^2 ≤ 4*δ*(c+d+N-1)) :
    pullSecond N a b c d ≤ pullFirst N a b c d := by
  have hp := lt_of_lt_of_le (show 0 < c/(c+d) by positivity) hl
  have hp1 := lt_of_le_of_lt hu ((div_lt_one (by positivity)).mpr (show a < a+b by linarith))
  have hf := sub_pos.mpr hp1
  have h := separated_prior N p δ (a+b) (c+d) hp hp1 (by positivity) hm hδ sep bound
  have hpa := (le_div_iff₀ (by positivity : 0 < a+b)).mp hu
  have hpc := (div_le_iff₀ (by positivity : 0 < c+d)).mp hl
  have u := monotone_gap N (p*(a+b)) ((1-p)*(a+b)) a b (p*(c+d)) ((1-p)*(c+d))
    (by positivity) hb (by positivity) (by positivity) hpa (by linarith)
  have v := monotone_gap N c d (p*(c+d)) ((1-p)*(c+d)) a b hc
    (by positivity) ha hb hpc (by linarith)
  rw [swap_gap N c d _ _,swap_gap N (p*(c+d)) ((1-p)*(c+d)) _ _] at v
  exact sub_nonneg.mp ((h.trans u).trans (neg_le_neg_iff.mp v))

lemma sep_integer (N A B : ℕ) (u ε : ℝ) (hb : 0 < B)
    (he : 0 ≤ ε) (lo : (A:ℝ) ≤ B*u) (hi : B*u ≤ A+ε) :
    Separated N u ((2-N*ε)/(2*B)) := by
  intro i d _ hsmall _ h
  have hB : (0:ℝ) < B := by exact_mod_cast hb
  have hab : (i:ℝ)*A < d*(B:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) i),
      mul_lt_mul_of_pos_right h hB]
  have hn : i*A < d*B := by exact_mod_cast hab
  have hgap : (i:ℝ)*A+1 ≤ d*(B:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hn)
  have hi' : (2:ℝ)*i ≤ N := by exact_mod_cast hsmall.le
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith only [hgap,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) i),
    mul_le_mul_of_nonneg_right hi' he]

/-- The slope u=1-p can lie in a one-sided real interval about a rational. -/
theorem mesh (N A B : ℕ) (a b c d p ε : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hm : a+b ≤ c+d)
    (hl : c/(c+d) ≤ p) (hu : p ≤ a/(a+b)) (hB : 0 < B)
    (he : 0 ≤ ε) (small : (N:ℝ)*ε < 2)
    (lo : (A:ℝ) ≤ B*(1-p)) (hi : B*(1-p) ≤ A+ε)
    (bound : (B:ℝ)*(1-p)*((N:ℝ)-2)^2 ≤ (4-2*N*ε)*(c+d+N-1)) :
    pullSecond N a b c d ≤ pullFirst N a b c d := by
  have hv : (0:ℝ) < B := by exact_mod_cast hB
  apply real_window N a b c d p ((2-N*ε)/(2*B)) ha hb hc hd hm hl hu
    (div_pos (by linarith) (by positivity)) (sep_integer _ A B _ ε hB he lo hi)
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [bound]

theorem rational_window (N A B : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hm : a+b ≤ c+d)
    (hB : 0 < B) (hl : c/(c+d) ≤ 1-(A:ℝ)/B) (hu : 1-(A:ℝ)/B ≤ a/(a+b))
    (bound : (A:ℝ)*((N:ℝ)-2)^2 ≤ 4*(c+d+N-1)) :
    pullSecond N a b c d ≤ pullFirst N a b c d := by
  have hv : (0:ℝ) < B := by exact_mod_cast hB
  have e : (B:ℝ)*(1-(1-(A:ℝ)/B)) = A := by
    rw [sub_sub_cancel,mul_div_cancel₀ _ hv.ne']
  apply mesh N A B a b c d (1-(A:ℝ)/B) 0 ha hb hc hd hm hl hu hB le_rfl
    (by simp) e.ge (by rw [e,add_zero])
  simpa only [e,mul_zero,sub_zero] using bound

theorem half (N : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hm : a+b ≤ c+d) (hl : c ≤ d) (hu : b ≤ a)
    (bound : ((N:ℝ)-2)^2 ≤ 4*(c+d+N-1)) :
    pullSecond N a b c d ≤ pullFirst N a b c d := by
  apply rational_window N 1 2 a b c d ha hb hc hd hm (by norm_num)
  · rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  · rw [le_div_iff₀ (by positivity)]; norm_num; linarith
  · simpa using bound

theorem middle_example :
    let a : ℝ := 1154
    let b : ℝ := 1154
    let c : ℝ := 2309/2
    let d : ℝ := 2309/2
    c+d-(a+b) = 1 ∧ a/(a+b) = c/(c+d) ∧ 100*(c/(c+d)) > 1 ∧
      c+d < 4*(100-1)^3/27 ∧ pullSecond 100 a b c d ≤ pullFirst 100 a b c d := by
  dsimp only
  refine ⟨?_,?_,?_,?_,half 100 _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num

end BerryLattice
#print axioms BerryLattice.real_window
#print axioms BerryLattice.mesh
#print axioms BerryLattice.rational_window
#print axioms BerryLattice.half
#print axioms BerryLattice.middle_example
