import UnitColumns
import DyadicTune

/-! After reserving one degree as the final switch, the remaining
contributions fit in a uniform interval strictly smaller than that step. -/
namespace OMA.S_half_connected_spanning_subgraphs.Tune
open Matching Finset
open scoped Classical

lemma linear_budget {m : ℕ} (hm : 16 ≤ m) : 32*m+2 ≤ 2^(m-6) := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    rw [show m+1-6 = (m-6)+1 by omega,pow_succ]
    omega

lemma error_budget {m : ℕ} (hm : 16 ≤ m) :
    loss (8*m) + (8*m:ℝ)*step (8*m+1) ≤ step m/64 := by
  have base : (3/4:ℝ)^(3*(2*m)) ≤ step (2*m) := by
    unfold step;rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h1 : (3/4:ℝ)^(8*m+1-2) ≤ step (2*m) :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans base
  have h2 : (3/4:ℝ)^(8*m-2) ≤ step (2*m) :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans base
  have h3 := step_mono (show 2*m ≤ 8*m by omega)
  have h4 := step_mono (show 2*m ≤ 8*m+1 by omega)
  have h5 : 32*(m:ℝ)+2 ≤ 2^(m-6) := by exact_mod_cast linear_budget hm
  have hf : (2:ℝ)^(m-6)*step (2*m) = step m/64 := by
    have he : (2:ℝ)^m = 2^(m-6)*2^6 := by
      rw [← pow_add,Nat.sub_add_cancel (show 6 ≤ m by omega)]
    unfold step
    rw [one_div_pow,one_div_pow,Nat.mul_comm 2 m, pow_mul,he]
    field_simp
    ring
  have hs := step_pos (2*m)
  unfold loss
  push_cast
  change ((8:ℝ)*m+1)*(3/4:ℝ)^(8*m+1-2)+8*m*(3/4:ℝ)^(8*m-2)+step (8*m)+
    8*m*step (8*m+1) ≤ step m/64
  linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (8:ℝ)*m+1),
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (8:ℝ)*m),h3,
    mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (8:ℝ)*m),
    mul_le_mul_of_nonneg_right h5 hs.le,hf,hs,show 0 ≤ (m:ℝ)*step (2*m) by positivity]

lemma cum_bounds (d : ℕ → ℕ) (r : ℕ) : 0 ≤ cum d r ∧ cum d r ≤ 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => keep_ge _),
    prod_le_one (fun _ _ => keep_ge _) (fun _ _ => keep_le _)⟩

lemma pad_bounds (d : ℕ → ℕ) (r k : ℕ) :
    cum d r - k*step (k+1) ≤ cum d r * keep (k+1)^(k-r) ∧
      cum d r * keep (k+1)^(k-r) ≤ cum d r := by
  obtain ⟨ha,hb⟩ := cum_bounds d r
  have hev := step_pos (k+1)
  have ht : ((k-r:ℕ):ℝ) ≤ k := by exact_mod_cast Nat.sub_le k r
  refine ⟨?_,mul_le_of_le_one_right ha (pow_le_one₀ (keep_ge _) (keep_le _))⟩
  have he := mul_le_mul_of_nonneg_left (lower_pow _ hev.le (step_le (k+1)) (k-r)) ha
  have hval := mul_le_mul_of_nonneg_right ht hev.le
  unfold keep
  linarith only [he,hval,mul_le_mul_of_nonneg_right hb
    (show 0 ≤ ((k-r:ℕ):ℝ)*step (k+1) by positivity)]

lemma exact_product {r k : ℕ} {d : ℕ → ℕ} (h : Admissible k r d) :
    productTarget (fun i => (pattern h i).card+1) = cum d r * keep (k+1)^(k-r) := by
  let e : ℕ → ℕ := fun i => if i < r then d i else k+1
  have he : productTarget (fun i => (pattern h i).card+1) = cum e k := by
    unfold productTarget cum
    rw [← Fin.prod_univ_eq_prod_range (fun i => keep (e i)) k]
    apply prod_congr rfl
    intro i _
    simp only [pattern_size]
    rfl
  rw [he]
  have hs := append_const d r (k-r) (k+1)
  rw [Nat.add_sub_of_le h.1] at hs
  exact hs

theorem chosen_interval {r m : ℕ} {d : ℕ → ℕ} (hm : 16 ≤ m) (h : Admissible (8*m) r d)
    (π : Order (8*m)) :
    cum d r - step m / 64 ≤ FairStates.rel (wire (pattern h) π) ∧
      FairStates.rel (wire (pattern h) π) ≤ cum d r := by
  have he := wire_estimate (by omega : 0 < 8*m) (pattern h) π
  dsimp only at he
  rw [exact_product h] at he
  obtain ⟨ha,hb⟩ := pad_bounds d r (8*m)
  push_cast at ha
  exact ⟨by linarith only [he.1,ha,error_budget hm],he.2.trans hb⟩

noncomputable def θ (m : ℕ) := 1/2 + 3 * step m/8

lemma choose_digits {s m : ℕ} (hs : 2 ≤ s) (hb : 2^s ≤ m) (_hm : 16 ≤ m) :
    ∃ (r : ℕ) (d : ℕ → ℕ), r ≤ 4*m+12 ∧
      (∀ j < r, s ≤ d j ∧ d j ≤ m+6) ∧ θ m ≤ cum d r ∧ cum d r < θ m + step m/64 := by
  have hl : s ≤ m+6 := by have := Nat.lt_two_pow_self (n:=s);omega
  have ht : step (m+6) = step m/64 := by unfold step;rw [pow_add];ring
  obtain ⟨r,d,hr,hd,hlo,hhi⟩ := tune hs hl (θ m)
    (by unfold θ;linarith [step_pos m]) (by unfold θ;linarith [step_le m])
  rw [ht] at hhi
  exact ⟨r,d,by omega,hd,hlo,hhi⟩

#print axioms error_budget
#print axioms chosen_interval
#print axioms choose_digits
end OMA.S_half_connected_spanning_subgraphs.Tune
