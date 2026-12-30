import Fold

/-!
An explicit obstruction to using only the two tolerance-two inequalities
of the folded current. The examples are NOT asserted to come from the
all-south trajectory. Liuning Peng (@Magicalliuning) with OpenAI Codex.
Apache-2.0.
-/
noncomputable section
namespace RotorFold
open Finset

def profile (N r : ℕ) : ℝ := ∑ k ∈ Ico r N, 1/(4*((k:ℝ)+1))
def taper (N : ℕ) (i j : ℤ) : ℝ := ((j:ℝ)+1)*profile N (max i j).toNat
def rough (N : ℕ) : Board := fun i j => ⌊taper N i j⌋

lemma vanish {N r : ℕ} (h : N ≤ r) : profile N r = 0 := by
  simp [profile,Ico_eq_empty_of_le h]

lemma profile_step (N r : ℕ) :
    0 ≤ profile N r - profile N (r+1) ∧
    profile N r - profile N (r+1) ≤ 1/(4*((r:ℝ)+1)) := by
  by_cases le : N ≤ r
  · rw [vanish le,vanish (by omega),sub_zero]
    exact ⟨le_rfl,by positivity⟩
  have a : Ico r N = insert r (Ico (r+1) N) := by
    ext i
    simp only [mem_Ico,mem_insert]
    omega
  unfold profile
  rw [a,sum_insert (by simp),add_sub_cancel_right]
  exact ⟨by positivity,le_rfl⟩

lemma scaled {a : ℝ} {r : ℕ} (N : ℕ) (ha : 0 ≤ a) (hb : a ≤ (r:ℝ)+1) :
    0 ≤ a * (profile N r - profile N (r+1)) ∧
    a * (profile N r - profile N (r+1)) ≤ 1/4 := by
  have p : 0 < (r:ℝ)+1 := by positivity
  obtain ⟨lo,hi⟩ := profile_step N r
  exact ⟨mul_nonneg ha lo,(mul_le_mul hb hi lo p.le).trans (by field_simp;norm_num)⟩

lemma taper_H (N : ℕ) (i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    0 ≤ taper N i j - taper N (i+1) j ∧ taper N i j - taper N (i+1) j ≤ 1/4 := by
  unfold taper
  by_cases a : i < j
  · rw [max_eq_right a.le,max_eq_right (show i+1 ≤ j by omega)]
    norm_num
  rw [max_eq_left (show j ≤ i by omega),max_eq_left (show j ≤ i+1 by omega),
      show (i+1).toNat = i.toNat+1 by omega,← mul_sub]
  exact scaled N (by exact_mod_cast (show (0:ℤ) ≤ j+1 by omega))
    (by exact_mod_cast (show j+1 ≤ (i.toNat:ℤ)+1 by omega))

lemma taper_V (N : ℕ) (i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    let z := profile N (max i j).toNat
    z-1/4 ≤ taper N i j - taper N i (j-1) ∧ taper N i j - taper N i (j-1) ≤ z := by
  dsimp only [taper]
  rw [Int.cast_sub,Int.cast_one,sub_add_cancel]
  by_cases a : j ≤ i
  · rw [max_eq_left a,max_eq_left (show j-1 ≤ i by omega)]
    constructor <;> linarith
  have t : ((j-1).toNat:ℝ) + 1 = j := by
    exact_mod_cast (show ((j-1).toNat:ℤ)+1 = j by omega)
  have b := scaled (r:=(j-1).toNat) N (a:=(j:ℝ)) (by exact_mod_cast hj) t.ge
  rw [max_eq_right (show i ≤ j by omega),max_eq_right (show i ≤ j-1 by omega),
    show j.toNat=(j-1).toNat+1 by omega]
  constructor <;> linarith only [b]

lemma weak_rough (N : ℕ) : Weak (rough N) := by
  have error (i j : ℤ) : (rough N i j:ℝ) ≤ taper N i j ∧
      taper N i j < (rough N i j:ℝ)+1 :=
    ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  constructor
  · constructor
    · intro i _
      simp [rough,taper]
    · refine ⟨N,fun i j _ _ h => ?_⟩
      have a := vanish (show N ≤ (max i j).toNat by omega)
      simp [rough,taper,a]
  · intro i j hi hj
    have center : profile N (max j i).toNat = profile N (max i j).toNat := by rw [max_comm]
    have h := taper_H N i j hi hj
    have h' := taper_H N j i hj hi
    have v := taper_V N i j hi hj
    have v' := taper_V N j i hj hi
    dsimp only at v v'
    rw [center] at v'
    have a : |((H (rough N) i j + H (rough N) j i:ℤ):ℝ)| < 3 := by
      unfold H
      push_cast
      rw [abs_lt]
      constructor <;> linarith only [h,h',error i j,error j i,error (i+1) j,error (j+1) i]
    have b : |((V (rough N) i j - V (rough N) j i:ℤ):ℝ)| < 3 := by
      unfold V
      push_cast
      rw [abs_lt]
      constructor <;> linarith only [v,v',error i j,error j i,error i (j-1),error j (i-1)]
    have x : |H (rough N) i j + H (rough N) j i| < 3 := by exact_mod_cast a
    have y : |V (rough N) i j - V (rough N) j i| < 3 := by exact_mod_cast b
    omega

lemma profile_accum (k : ℕ) : (k:ℝ)/8 ≤ profile (2^k) 0 := by
  induction k with
  | zero => norm_num [profile]
  | succ k ih =>
    let m := 2^k
    have hm : 0 < (m:ℝ) := by unfold m;positivity
    have step : 1/8 ≤ profile (2*m) m := by
      calc (1:ℝ)/8 = (m:ℝ) * (1/(8*(m:ℝ))) := by field_simp
        _ = ∑ _i ∈ Ico m (2*m), 1/(8*(m:ℝ)) := by
          rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*m-m=m by omega]
        _ ≤ _ := by
          apply sum_le_sum
          intro i hi
          have a : (i:ℝ)+1 ≤ 2*m := by exact_mod_cast (mem_Ico.mp hi).2
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have spl : profile (2*m) 0 = profile m 0 + profile (2*m) m := by
      unfold profile
      exact (sum_Ico_consecutive _ (Nat.zero_le m) (by omega : m ≤ 2*m)).symm
    rw [pow_succ',Nat.cast_succ]
    change ((k:ℝ)+1)/8 ≤ profile (2*m) 0
    change (k:ℝ)/8 ≤ profile m 0 at ih
    linarith only [ih,spl,step]

theorem loss_of_coupling (b : ℕ) : ∃ f : Board, Weak f ∧ (b:ℤ) < f 0 0 := by
  refine ⟨rough (2^(8*(b+1))),weak_rough _,?_⟩
  have z : (b:ℝ)+1 ≤ profile (2^(8*(b+1))) 0 := by
    have a := profile_accum (8*(b+1))
    push_cast at a
    linarith only [a]
  rw [rough,taper]
  simp only [Int.cast_zero,zero_add,one_mul,max_self,Int.toNat_zero]
  have q := Int.le_floor.mpr (show (((b:ℤ)+1:ℤ):ℝ) ≤ profile (2^(8*(b+1))) 0 by simpa using z)
  omega

end RotorFold
end
#print axioms RotorFold.weak_rough
#print axioms RotorFold.loss_of_coupling
