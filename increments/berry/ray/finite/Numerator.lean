import RayScale

-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- The two observation kernels use the symmetric exchange identity from R3.
namespace BerryPieces
open OMA.S_finance_berry_two_armed_bandit
open History
noncomputable section

def adv (n : ℕ) (p : ℚ) (A B : History) (z : ℝ) :=
  pullFirst n (A.a p z) (A.b p z) (B.a p z) (B.b p z) -
  pullSecond n (A.a p z) (A.b p z) (B.a p z) (B.b p z)

def gain (n : ℕ) (p : ℚ) (A B : History) (z : ℝ) :=
  A.rate p z*max (adv n p A.up B z) 0 + (1-A.rate p z)*max (adv n p A.down B z) 0

def weighted (n : ℕ) (p : ℚ) (A B : History) (z : ℝ) :=
  (A.weight n z * B.weight n z)*adv n p A B z

def row (n : ℕ) (p : ℚ) (A B : History) (z : ℝ) :=
  (B.size z+(n:ℝ)+1) *
    (A.factor p z*max (weighted n p A.up B z) 0 +
      (A.initial z-A.factor p z)*max (weighted n p A.down B z) 0)

def orderBound (n : ℕ) (A B : History) := 2*n+A.rank+B.rank-1

variable (n : ℕ) (p : ℚ) (A B : History)

lemma history_exchange {z : ℝ} (ha : 0 < (A.scale:ℝ)) (hb : 0 < (B.scale:ℝ)) (hz : 0 < z) :
    adv (n+1) p A B z = gain n p A B z - gain n p B A z := by
  have h := BerryRayRange.symmetric_exchange n (A.a p z) (A.b p z) (B.a p z) (B.b p z)
    (by rw [total];exact A.positive z ha hz) (by rw [total];exact B.positive z hb hz)
  dsimp only at h
  rw [total,total] at h
  simp only [gain,adv,rate,up,down,a,b,Nat.cast_add,Nat.cast_one,← add_assoc] at h ⊢
  exact h

lemma pos_scale {c : ℝ} (hc : 0 < c) (x : ℝ) : max (c*x) 0 = c*max x 0 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left (mul_nonneg hc.le h),max_eq_left h]
  rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc.le h),max_eq_right h,mul_zero]

lemma gain_scale {z : ℝ} (ha : 0 < (A.scale:ℝ)) (hb : 0 < (B.scale:ℝ)) (hz : 0 < z) :
    (A.weight (n+1) z * B.weight (n+1) z)*gain n p A B z = row n p A B z := by
  have h : 0 < A.tail (n+1) z * B.weight n z :=
    mul_pos (A.tail_pos z _ ha hz) (B.weight_pos z _ hb hz)
  unfold row weighted gain
  rw [weight_up,weight_down,pos_scale h,pos_scale h,B.weight_succ z n]
  change (A.initial z*A.tail (n+1) z * _) * _ = _
  unfold factor
  ring

theorem split {z : ℝ} (ha : 0 < (A.scale:ℝ)) (hb : 0 < (B.scale:ℝ)) (hz : 0 < z) :
    weighted (n+1) p A B z = row n p A B z - row n p B A z := by
  rw [weighted, history_exchange _ _ _ _ ha hb hz, mul_sub, gain_scale _ _ _ _ ha hb hz,
    mul_comm (A.weight _ z) (B.weight _ z), gain_scale _ _ _ _ hb ha hz]

lemma origin {z : ℝ} (ha : 0 < (A.scale:ℝ)) (hb : 0 < (B.scale:ℝ)) (hz : 0 < z) :
    weighted 0 p A B z = (A.offset p:ℝ)*B.initial z-(B.offset p:ℝ)*A.initial z := by
  have h : adv 0 p A B z=A.rate p z-B.rate p z := by
    simp only [adv,pullFirst,pullSecond,value,rate,total,mul_zero,add_zero,mul_one]
  have u := A.centered p z ha hz
  have v := B.centered p z hb hz
  unfold factor at u v
  rw [weighted,h]
  simp only [weight,tail,mul_one]
  linear_combination B.initial z * u - A.initial z * v

lemma build_row (ha : 0 < (A.scale:ℝ))
    (u : Family (orderBound n A.up B) (weighted n p A.up B))
    (d : Family (orderBound n A.down B) (weighted n p A.down B)) :
    Family (orderBound (n+1) A B) (row n p A B) := by
  have c := A.factor_family p ha
  have e : orderBound n A.down B = orderBound n A.up B := by
    rw [orderBound,orderBound,rank_up,rank_down]
  rw [e] at d
  have f := (B.next_family n).mul ((c.mul u.clip).add ((A.initial_family.sub c).mul d.clip))
  exact f.raise (by unfold orderBound; rw [rank_up];omega)

theorem finite_numerators (ha : 0 < (A.scale:ℝ)) (hb : 0 < (B.scale:ℝ)) :
    Family (orderBound n A B) (weighted n p A B) := by
  induction n generalizing A B with
  | zero =>
    have f := A.off_family p B
    have g := B.off_family p A
    rw [add_comm B.rank A.rank] at g
    rw [orderBound,Nat.mul_zero,zero_add]
    exact (f.sub g).congr fun _ hz => (origin p A B ha hb hz).symm
  | succ n ih =>
    have f := build_row n p A B ha (ih A.up B ha hb) (ih A.down B ha hb)
    have g := build_row n p B A hb (ih B.up A hb ha) (ih B.down A hb ha)
    rw [show orderBound (n+1) B A=orderBound (n+1) A B by unfold orderBound;omega] at g
    exact (f.sub g).congr fun _ hz => (split n p A B ha hb hz).symm

def start (r : ℚ) : History := ⟨r,0,0⟩
theorem ray_degree {r : ℚ} (hr : 0 < (r:ℝ)) :
    Family (2*n-1) (weighted n p (start 1) (start r)) := by
  have pos : 0 < ((start 1).scale:ℝ) := by simp [start]
  exact finite_numerators n p (start 1) (start r) pos hr

end
end BerryPieces
#print axioms BerryPieces.split
#print axioms BerryPieces.finite_numerators
#print axioms BerryPieces.ray_degree
