import DeltaLog

/-!
A logarithmic estimate in the duration, uniformly in the starting time
and the target. The block uses the original rotors with no restart of
their directions. Liuning Peng (@Magicalliuning) with OpenAI Codex.
Apache-2.0. The finite set counting argument continues MonoDrift.lean.
-/
noncomputable section
namespace RotorMode
open OMA.S_oeis_a402155 Finset

def hits (a h : ℕ) (m : ℤ) := (c (a+h) m:ℤ) - c a m
def block (a h : ℕ) (m : ℤ) := (hits a h m:ℝ) - h*q m

lemma block_mass (A : Finset ℤ) (a h : ℕ) :
    0 ≤ ∑ j ∈ A, hits a h j ∧ (∑ j ∈ A, hits a h j) ≤ h := by
  induction h with
  | zero => simp [hits]
  | succ h ih =>
    have step (j : ℤ) : hits a (h+1) j = hits a h j +
        if OMA.S_oeis_a402155.a (a+h+1)=j then 1 else 0 := by
      have e := RotorDual.landing_step (a+h) j
      unfold hits
      rw [← Nat.add_assoc]
      omega
    simp only [step,sum_add_distrib,sum_ite_eq]
    split <;> omega

lemma massR (A : Finset ℤ) (a h : ℕ) :
    0 ≤ ∑ j ∈ A, (hits a h j:ℝ) ∧ (∑ j ∈ A, (hits a h j:ℝ)) ≤ h := by
  exact_mod_cast block_mass A a h

lemma averaged {s A : ℝ} (hA : 0 ≤ A)
    (h : ∀ k : ℕ, 1 ≤ k → (k:ℝ)^2 * s ≤ A*k) : s ≤ 0 := by
  by_contra! hs
  obtain ⟨k,hk⟩ := exists_nat_gt (A/s)
  have p := (div_lt_iff₀ hs).mp hk
  have gt : 0 < (k:ℝ) := lt_of_le_of_lt (div_nonneg hA hs.le) hk
  have g : 1 ≤ k := by exact_mod_cast (show 0 < (k:ℝ) from gt)
  linarith only [h k g,mul_lt_mul_of_pos_left p gt]

lemma square_estimate {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    |(hits 0 (k^2) m:ℝ) - (k:ℝ)^2*q m| ≤ 12505702*k := by
  have e := explicit_log (k^2) m
  have z : (hits 0 (k^2) m:ℝ) = (c (k^2) m:ℝ) := by simp [hits,c]
  rw [z]
  have p : (1:ℝ) ≤ k := by exact_mod_cast hk
  have L : Real.log ((k:ℝ)^2+1) ≤ 2*k := by
    have up := Real.log_le_log (by positivity : 0 < (k:ℝ)^2+1)
      (show (k:ℝ)^2+1 ≤ ((k:ℝ)+1)^2 by nlinarith)
    rw [Real.log_pow] at up
    push_cast at up
    linarith only [up,Real.log_le_sub_one_of_pos (show (0:ℝ)<k+1 by positivity)]
  have b : Real.log ((k:ℝ)^2+1)/Real.pi ≤ 2*k := by
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  push_cast at e
  exact e.trans (by linarith only [p,b])

theorem probability_mass (A : Finset ℤ) :
    0 ≤ ∑ m ∈ A, q m ∧ ∑ m ∈ A, q m ≤ 1 := by
  let S := ∑ m ∈ A, q m
  let K : ℝ := (A.card:ℝ)*12505702
  have hK : 0 ≤ K := by unfold K; positivity
  have both (k : ℕ) (hk : 1 ≤ k) :
      (k:ℝ)^2*(-S) ≤ K*k ∧ (k:ℝ)^2*(S-1) ≤ K*k := by
    have a := (abs_sum_le_sum_abs
      (fun m => (hits 0 (k^2) m:ℝ)-(k:ℝ)^2*q m) A).trans
      (sum_le_sum (fun m _ => square_estimate hk m))
    rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,abs_le] at a
    have b := massR A 0 (k^2)
    push_cast at b
    unfold K S
    constructor <;> linarith only [a,b]
  have lo := averaged hK (s := -S) (fun k hk => (both k hk).1)
  have hi := averaged hK (s := S-1) (fun k hk => (both k hk).2)
  exact ⟨neg_nonpos.mp lo,sub_nonpos.mp hi⟩

lemma block_aggregate (a h : ℕ) (A : Finset ℤ) : |∑ j ∈ A, block a h j| ≤ h := by
  have x := massR A a h
  have y := probability_mass A
  unfold block
  rw [sum_sub_distrib,← mul_sum,abs_le]
  constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) h]

lemma block_shift (a h : ℕ) (m j : ℤ) (d : ℕ) (hd : (m-j).natAbs ≤ d) :
    |block a h m - block a h j| ≤ (8/Real.pi)*(1+Real.log ((d:ℝ)+4)) + 50063468 := by
  have b (t : ℤ) : block a h t = err (a+h) t - err a t := by
    unfold block hits err
    push_cast
    ring
  rw [b,b,abs_le,show (8:ℝ)/Real.pi = 2*(4/Real.pi) by ring]
  have u := abs_le.mp (spatial a m j d hd)
  have v := abs_le.mp (spatial (a+h) m j d hd)
  constructor <;> linarith only [u,v]

/-- Uniform in all three parameters. In particular a is unrestricted
even for short windows of h walkers very late in a trajectory. -/
theorem uniform_window (a h : ℕ) (m : ℤ) :
    |(c (a+h) m:ℝ)-c a m-h*q m| ≤
      (8/Real.pi)*(1+Real.log ((h:ℝ)+4)) + 50063469 := by
  let A := Icc m (m+(h:ℤ))
  let B := (8/Real.pi)*(1+Real.log ((h:ℝ)+4)) + 50063468
  have card : A.card = h+1 := by unfold A;rw [Int.card_Icc];omega
  have e (j : ℤ) (hj : j ∈ A) : |block a h m - block a h j| ≤ B := by
    obtain ⟨l,r⟩ := mem_Icc.mp hj
    exact block_shift a h m j h (by omega)
  have v := (abs_sum_le_sum_abs (fun j => block a h m - block a h j) A).trans
    (sum_le_sum e)
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card,abs_le] at v
  have w := abs_le.mp (block_aggregate a h A)
  push_cast at v
  have z : |block a h m| ≤ B+1 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < h+1 by positivity)
    rw [← abs_of_pos (show (0:ℝ) < h+1 by positivity),← abs_mul,
      abs_of_pos (show (0:ℝ) < h+1 by positivity),abs_le]
    constructor <;> linarith only [v,w]
  have eq : block a h m = (c (a+h) m:ℝ)-c a m-h*q m := by simp [block,hits]
  rw [eq] at z
  exact z.trans (by unfold B;linarith)

end RotorMode
end
#print axioms RotorMode.probability_mass
#print axioms RotorMode.block_aggregate
#print axioms RotorMode.uniform_window
