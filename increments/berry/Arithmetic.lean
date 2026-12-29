import Dense
import Bridge
-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
namespace BerryGrid
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1 (H1 H2)
noncomputable section

def Arithmetic : Prop :=
  ∀ n w a b c d : ℕ, 0 < w → 0 < a → 0 < b → 0 < c → 0 < d →
    a+b < c+d → a*d=c*b → (cell w n a b c d).2 ≤ (cell w n a b c d).1

theorem order_iff (n w a b c d : ℕ) (hw : 0 < w)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 ≤ g n w a b c d ↔ (cell w n a b c d).2 ≤ (cell w n a b c d).1 := by
  have ht := grid n w a b c d hw ha hb hc hd
  rw [← mul_nonneg_iff_of_pos_left (scale_pos n w a b c d hw ha hb hc hd), ← ht]
  unfold signed
  rw [sub_nonneg]
  exact Nat.cast_le

lemma rational (h : Arithmetic) (n i j s u t v : ℕ)
    (hi : 0 < i) (hj : i < j) (hs : 0 < s) (hu : 0 < u) (ht : 0 < t) (hv : 0 < v)
    (hst : (s:ℝ)/u < (t:ℝ)/v) :
    let p := (i:ℝ)/j
    0 ≤ BerryShift.fresh n p ((s:ℝ)/u) (p*((t:ℝ)/v)) ((1-p)*((t:ℝ)/v)) := by
  have hj' : 0 < j := hi.trans hj
  have hp : 0 < j-i := Nat.sub_pos_of_lt hj
  have st : s*v < t*u := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hst
    exact_mod_cast hst
  have lo : i*s*v + (j-i)*s*v < i*t*u + (j-i)*t*u := by
    rw [← add_mul,← add_mul,← add_mul,← add_mul,add_tsub_cancel_of_le hj.le]
    rw [mul_assoc,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left st hj'
  have claim := (order_iff n (j*u*v) (i*s*v) ((j-i)*s*v) (i*t*u) ((j-i)*t*u)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)).mpr
      (h _ _ _ _ _ _ (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) lo (by ring))
  unfold g at claim
  dsimp only [BerryShift.fresh]
  convert claim using 2
  all_goals push_cast [Nat.cast_sub hj.le]; field_simp

lemma real_priors (h : Arithmetic) (n : ℕ) (p s t : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t) :
    0 ≤ BerryShift.fresh n p s (p*t) ((1-p)*t) := by
  have ht := hs.trans hst
  have hf := sub_pos.mpr hp1
  let F := fun q r v => BerryShift.fresh n q r (q*v) ((1-q)*v)
  by_contra! bad
  obtain ⟨i,j,hi,hj,_,hl,x⟩ := nearby (fun q => F q s t) p 1 hp hp1
    (cont n (fun q => q*s) (fun q => (1-q)*s) (fun q => q*t) (fun q => (1-q)*t) p
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by simpa using mul_pos hp hs) (by simpa using mul_pos hf hs)
      (by simpa using mul_pos hp ht) (by simpa using mul_pos hf ht)) bad
  let q := (i:ℝ)/j
  have hq : 0 < q := by unfold q; positivity
  have hq1 : 0 < 1-q := sub_pos.mpr hl
  obtain ⟨r,u,hr,hu,_,hrt,y⟩ := nearby (fun w => F q w t) s t hs hst
    (cont n (fun w => q*w) (fun w => (1-q)*w) (fun _ => q*t) (fun _ => (1-q)*t) s
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (mul_pos hq hs) (mul_pos hq1 hs) (mul_pos hq ht) (mul_pos hq1 ht)) x
  have hru : 0 < (r:ℝ)/u := by positivity
  obtain ⟨w,v,hw,hv,htw,_,z⟩ := nearby (F q ((r:ℝ)/u)) t (t+1) ht (by linarith)
    (cont n (fun _ => q*((r:ℝ)/u)) (fun _ => (1-q)*((r:ℝ)/u)) (fun w => q*w)
      (fun w => (1-q)*w) t (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (mul_pos hq hru) (mul_pos hq1 hru) (mul_pos hq ht) (mul_pos hq1 ht)) y
  have hij : i < j := by
    have ho := (div_lt_one (by positivity : 0 < (j:ℝ))).mp hl
    exact_mod_cast ho
  exact z.not_ge (rational h n i j r u w v hi hij hr hu hw hv (hrt.trans htw))

theorem grid_iff :
    (∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → a+b ≤ c+d →
      c/(c+d) ≤ a/(a+b) → pullSecond N a b c d ≤ pullFirst N a b c d) ↔ Arithmetic := by
  constructor
  · intro full n w a b c d hw ha hb hc hd hs he
    apply (order_iff n w a b c d hw ha hb hc hd).mp
    apply sub_nonneg.mpr
    apply full n _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)
    · rw [← add_div,← add_div,div_le_div_iff_of_pos_right (by positivity)]
      exact_mod_cast hs.le
    rw [ratio c d w hw,ratio a b w hw,div_le_div_iff₀ (by positivity) (by positivity)]
    have u : (a:ℝ)*d = (c:ℝ)*b := by exact_mod_cast he
    linarith
  · intro ar
    have eq : ∀ n a b c d, 0 < a → 0 < b → 0 < c → 0 < d →
        a/(a+b)=c/(c+d) → a+b < c+d → pullSecond n a b c d ≤ pullFirst n a b c d := by
      intro n a b c d ha hb hc hd he hs
      have z := real_priors ar n (c/(c+d)) (a+b) (c+d) (by positivity)
        ((div_lt_one (by positivity)).mpr (by linarith)) (by positivity) hs
      have e : c/(c+d)*(a+b)=a := by rw [← he,div_mul_cancel₀ _ (by positivity)]
      have f : c/(c+d)*(c+d)=c := div_mul_cancel₀ _ (by positivity)
      unfold BerryShift.fresh at z
      rw [e,f,show (1-c/(c+d))*(a+b)=b by linarith,show (1-c/(c+d))*(c+d)=d by linarith] at z
      exact sub_nonneg.mp z
    apply original_iff.mpr
    constructor <;> intro k a b c d ha hb hc hd he hs _ _ _ _ <;>
      exact eq _ _ _ _ _ ha hb hc hd he hs

end
end BerryGrid
#print axioms BerryGrid.order_iff
#print axioms BerryGrid.real_priors
#print axioms BerryGrid.grid_iff
