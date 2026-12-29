import Descendants
/-!
# Consecutive attained failures under a single omission
Liuning Peng (Magicalliuning), with OpenAI Codex.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure Filter
namespace Suffix303
noncomputable section
open scoped Classical

def Few (k h n : ℕ) := 4*tolerance k * (roots n h).card ≤ (dictionary n).card

def fee (N h : ℕ) : ℝ :=
  ((10:ℝ)^(h+1)/9)*((h:ℝ)+1)*Real.log (300*(2*((N:ℝ)+h)+3)^2)

def lowCount (k h N : ℕ) := ((Finset.range N).filter (Few k h)).card

/-- Only logarithmically many exceptions, also after demanding *all*
continuations up to any fixed length h. -/
theorem root_bound {m : ℕ} (hm : 0 < m) (miss : ∀ i, 1 ≤ i → a i ≠ m)
    (N h : ℕ) :
    let k := guardWidth m
    (lowCount k h N : ℝ) ≤
      (((Nat.log 2 (300*(2*N+3)^2)+1)*10^(k+1)*(k+1) : ℕ) : ℝ)
      + 2*fee N 0 + 4*(tolerance k : ℝ)*fee N h := by
  let k := guardWidth m
  let d (j n : ℕ) : ℝ := ((incomplete n j).card:ℝ) / (dictionary n).card
  have point (n : ℕ) :
      (if Few k h n then (1:ℝ) else 0) ≤
      (if Quiet k n then (1:ℝ) else 0) + 2*d 0 n + (4*(tolerance k:ℝ))*d h n := by
    have p : (0:ℝ) < (dictionary n).card := by exact_mod_cast dictionary_pos n
    have dp (j) : 0 ≤ d j n := by unfold d;positivity
    have dp' := mul_nonneg (by positivity : (0:ℝ) ≤ 4*(tolerance k:ℝ)) (dp h)
    split
    · rename_i s
      by_cases q : Quiet k n
      · rw [if_pos q];linarith [dp 0]
      rw [if_neg q]
      rcases (quiet_or_deficit s).resolve_left q with e|e
      · have v : (1:ℝ) ≤ 2*d 0 n := by
          unfold d
          rw [←mul_div_assoc,le_div_iff₀ p,one_mul]
          exact_mod_cast e
        linarith
      · have v : (1:ℝ) ≤ 4*(tolerance k:ℝ)*d h n := by
          unfold d
          rw [←mul_div_assoc,le_div_iff₀ p,one_mul]
          exact_mod_cast e
        linarith [dp 0]
    · split <;> linarith [dp 0]
  have bound := Finset.sum_le_sum (s:=Finset.range N) (fun i _ => point i)
  rw [Finset.sum_boole,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_boole,←Finset.mul_sum,←Finset.mul_sum] at bound
  refine bound.trans ?_
  have quiet := log_limit hm miss N
  have a : (countQuiet k N:ℝ) ≤ (((Nat.log 2 (300*(2*N+3)^2)+1)*10^(k+1)*(k+1) : ℕ) : ℝ) :=
    by exact_mod_cast quiet.le
  exact add_le_add (add_le_add a (mul_le_mul_of_nonneg_left (total_incomplete N 0) (by norm_num)))
    (mul_le_mul_of_nonneg_left (total_incomplete N h) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (Nat.cast_nonneg (tolerance k))))

theorem fee_bound {j h : ℕ} (hj : 1 ≤ j) (hh : h ≤ j) :
    fee (2^j) h ≤ ((10:ℝ)^(h+1)/9)*((h:ℝ)+1)*(16*j*Real.log 2) := by
  have d : (300:ℝ)*(2*(((2^j:ℕ):ℝ)+h)+3)^2 ≤ 2^(14+2*j) := by
    have h1 : h ≤ 2^j := hh.trans (Nat.lt_two_pow_self.le)
    have h2 : 1 ≤ 2^j := Nat.one_le_pow _ _ (by decide)
    have e : 300*(2*(2^j+h)+3)^2 ≤ (2:ℕ)^(14+2*j) := by
      have t : 2*(2^j+h)+3 ≤ 7*2^j := by omega
      have v := Nat.pow_le_pow_left t 2
      rw [pow_add, mul_comm 2 j, pow_mul]
      norm_num
      nlinarith
    exact_mod_cast e
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Real.log_le_log (by positivity) d).trans
  rw [Real.log_pow]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  exact_mod_cast (show 14+2*j ≤ 16*j by omega)

theorem log2_bound {j : ℕ} (hj : 1 ≤ j) :
    Nat.log 2 (300*(2*2^j+3)^2)+1 ≤ 17*j := by
  have h2 : 1 ≤ 2^j := Nat.one_le_pow _ _ (by decide)
  have d : 300*(2*2^j+3)^2 ≤ (2:ℕ)^(14+2*j) := by
    have t : 2*2^j+3 ≤ 7*2^j := by omega
    have v := Nat.pow_le_pow_left t 2
    rw [pow_add, mul_comm 2 j, pow_mul]
    norm_num
    nlinarith
  have e := Nat.log_mono_right (b:=2) d
  rw [Nat.log_pow (by decide : 1 < 2)] at e
  omega

end
end Suffix303

namespace Suffix303
noncomputable section
open scoped Classical

theorem plenty {m : ℕ} (hm : 0 < m) (miss : ∀ i, 1 ≤ i → a i ≠ m)
    (h M : ℕ) : ∃ n ≥ M, ¬ Few (guardWidth m) h n := by
  let k := guardWidth m
  let A := (10:ℝ)^(k+1)*((k:ℝ)+1)
  let B (t : ℕ) := ((10:ℝ)^(t+1)/9)*((t:ℝ)+1)
  let D := 17*A+(2*B 0 + 4*(tolerance k:ℝ)*B h)*(16 * Real.log 2)
  have dp : 0 < D := by
    have lg : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold D A B
    positivity
  have bound (j : ℕ) (hj : 1 ≤ j) (hh : h ≤ j) :
      (lowCount k h (2^j) : ℝ) ≤ D*j := by
    have q := root_bound hm miss (2^j) h
    change (lowCount k h (2^j):ℝ) ≤
      (((Nat.log 2 (300*(2*2^j+3)^2)+1)*10^(k+1)*(k+1) : ℕ):ℝ) +
        2*fee (2^j) 0 + 4*(tolerance k:ℝ)*fee (2^j) h at q
    refine q.trans ?_
    have upper : (((Nat.log 2 (300*(2*2^j+3)^2)+1)*10^(k+1)*(k+1) : ℕ):ℝ) ≤
        17*j*A := by
      unfold A
      rw [←mul_assoc]
      exact_mod_cast Nat.mul_le_mul_right (k+1) (Nat.mul_le_mul_right (10^(k+1)) (log2_bound hj))
    have u := fee_bound hj (Nat.zero_le j)
    have v := fee_bound hj hh
    have e := mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 4*(tolerance k:ℝ))
    unfold D B
    linarith only [upper,u,e]
  by_contra! bad
  have dec := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
  obtain ⟨j,large,small⟩ := ((eventually_ge_atTop (M+h+1)).and
    (dec.eventually (gt_mem_nhds (show (0:ℝ) < 1/(D+1) by positivity)))).exists
  have small' : (D+1)*j < (2:ℝ)^j := by
    rw [pow_one,div_lt_div_iff₀ (by positivity) (by positivity)] at small
    linarith
  have full : Finset.Ico M (2^j) ⊆ (Finset.range (2^j)).filter (Few k h) := by
    intro n hn
    obtain ⟨l,u⟩ := Finset.mem_Ico.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u,bad n l⟩
  have card := Finset.card_le_card full
  rw [Nat.card_Ico] at card
  have lt : 2^j ≤ lowCount k h (2^j) + j := by
    unfold lowCount
    omega
  have v : (2:ℝ)^j ≤ (lowCount k h (2^j):ℝ)+j := by exact_mod_cast lt
  linarith [bound j (by omega) (by omega)]

/-- A permanent omission would force every prescribed interval width:
one aligned block of 9*10^h consecutive *actual* values, all of them
failing one-digit descent. -/
theorem thick_stuck {m : ℕ} (hm : 0 < m) (miss : ∀ i, 1 ≤ i → a i ≠ m)
    (h : ℕ) :
    ∃ x : ℕ, values x ∧ Stuck x ∧ ∀ w : ℕ, 10^h ≤ w → w < 10^(h+1) →
      InImage (10^(h+1)*x+w) ∧ Stuck (10^(h+1)*x+w) := by
  obtain ⟨n,_,many⟩ := plenty hm miss (h+1) 0
  have pos : 0 < (roots n (h+1)).card := by
    by_contra! zero
    apply many
    unfold Few
    rw [show (roots n (h+1)).card = 0 by omega,mul_zero]
    omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
  obtain ⟨lev,bad⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
  refine ⟨x,(Finset.mem_filter.mp lev).2,bad,?_⟩
  intro w lo hi
  obtain ⟨v,s⟩ := Finset.mem_filter.mp (full_interval hx w lo hi)
  rcases (Finset.mem_filter.mp v).2 with e|e
  · have hp : 0 < 10^h := by positivity
    omega
  exact ⟨e,s⟩

theorem bounded_run_iff : H2 ↔
    ∃ H : ℕ, ∀ a : ℕ, ∃ x : ℕ, a ≤ x ∧ x < a+H ∧ ¬(InImage x ∧ Stuck x) := by
  constructor
  · intro h
    refine ⟨1,fun a => ⟨a,le_rfl,by omega,?_⟩⟩
    rintro ⟨_,d,low,_,nz,bad⟩
    obtain ⟨_|i,hi,e⟩ := h _ nz
    · omega
    have lt := Nat.mod_lt a (show 0 < 10^d by positivity)
    exact bad _ (lt.trans_le low) (Nat.mod_eq_of_lt lt) (Or.inr ⟨i,e⟩)
  · rintro ⟨H,unif⟩
    by_contra fail
    unfold H2 at fail
    push Not at fail
    obtain ⟨m,hm,miss⟩ := fail
    obtain ⟨x,_,_,block⟩ := thick_stuck hm miss H
    obtain ⟨y,le,lt,no⟩ := unif (10^(H+1)*x+10^H)
    have ph : H < 10^H := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _)
    let w := y-10^(H+1)*x
    have eq : y = 10^(H+1)*x+w := by unfold w;omega
    apply no
    rw [eq]
    exact block w (by omega) (by rw [pow_succ];omega)
end
end Suffix303
#print axioms Suffix303.root_bound
#print axioms Suffix303.thick_stuck
#print axioms Suffix303.bounded_run_iff
