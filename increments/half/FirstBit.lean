import ColorBudget
import FactorCost

/-! The power-of-two chromatic parity test, after yuka30240's board note
3296079. We allow any lower bound on the chromatic number. The color
count is over unlabeled set partitions. -/
namespace OMA.S_half_connected_spanning_subgraphs.Colors
open SimpleGraph Finset
open scoped Classical

lemma falling (q t : ℕ) (ht : t ≤ q) :
    q.descFactorial t ≡ q^t*t.factorial [MOD q+1] := by
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
    have ha : q-t ≡ q*(t+1) [MOD q+1] := by
      have h : q*(t+1) = (q+1)*t+(q-t) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one];omega
      rw [h]
      exact Nat.ModEq.modulus_mul_add.symm
    rw [Nat.descFactorial_succ, Nat.factorial_succ, pow_succ]
    have h := ha.mul (ih (by omega))
    convert h using 1
    ring

lemma power_unit {a q : ℕ} (ha : 2^a ∣ q) (hb : ¬2^(a+1) ∣ q) :
    q ≡ 2^a [MOD 2^(a+1)] := by
  obtain ⟨r,rfl⟩ := ha
  have h : ¬2 ∣ r := by
    intro hr
    apply hb
    rw [pow_succ]
    exact mul_dvd_mul (dvd_refl _) hr
  rw [pow_succ]
  have he := Nat.ModEq.mul_left' (2^a) (show r ≡ 1 [MOD 2] by unfold Nat.ModEq;omega)
  rwa [mul_one] at he

lemma lead_term {k q : ℕ} (hq : k ≤ q) (h2 : 2^(cost k+1) ∣ q+1) :
    q.descFactorial k ≡ 2^(cost k) [MOD 2^(cost k+1)] := by
  have hc : 2 ∣ q+1 := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _)) h2
  have ho : Odd q := ⟨q/2,by omega⟩
  have hp := (Nat.coprime_two_left.mpr ho).pow_right k
  refine ((falling q k hq).of_dvd h2).trans (power_unit
    (dvd_mul_of_dvd_right (cost_dvd k) _) ?_)
  exact fun he => cost_not k ((hp.pow_left (cost k+1)).dvd_of_dvd_mul_left he)

variable {n a k s : ℕ} {G : SimpleGraph (Fin n)}

noncomputable def properCount (G : SimpleGraph (Fin n)) (a : ℕ) : ℕ :=
  {p : Partition n | blocks p = a ∧ internal G p = 0}.ncard

theorem first_bit (r : Fin n) (hs : 0 < s) (hk : k+1=2^s) (hg : AtLeast G (k+1)) :
    connectingCount G ≡ 2^cost k * properCount G (k+1) [MOD 2^(cost k+1)] := by
  let q := 2^(cost k+1)*(k+1)-1
  have he : q+1 = 2^(cost k+1)*(k+1) := by
    have hp := Nat.mul_pos (Nat.two_pow_pos (cost k+1)) (Nat.succ_pos k)
    unfold q;exact Nat.sub_add_cancel hp
  have hq : k ≤ q := by
    have hw := Nat.le_mul_of_pos_left (k+1) (Nat.two_pow_pos (cost k+1))
    omega
  have hd : 2^(cost k+1) ∣ q+1 := ⟨_,he⟩
  apply ((residue r G q).of_dvd hd).trans
  have hc : 2^cost k * properCount G (k+1) =
      ∑ p : Partition n, if blocks p = k+1 ∧ internal G p=0 then 2^cost k else 0 := by
    unfold properCount
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_ofPred,
      ← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  rw [hc]
  apply sum_mod
  intro p
  have hb := budget hg p
  have hp := pos_blocks p r
  split
  next h =>
    rw [h.1,h.2,pow_zero,mul_one,Nat.add_sub_cancel]
    exact lead_term hq hd
  next h =>
    rw [Nat.modEq_zero_iff_dvd]
    apply weight_dvd
    exact first_weight hs hk (by omega) (by omega)

theorem clique_div (r : Fin n) (hs : 0 < s) (hk : k+1=2^s) (hg : AtLeast G (k+1)) :
    2^cost k ∣ connectingCount G := by
  have h := (first_bit r hs hk hg).of_dvd (Nat.pow_dvd_pow 2 (Nat.le_succ (cost k)))
  exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_right _ _)))

theorem more_bit (r : Fin n) (hs : 0 < s) (hk : k+1=2^s) (hg : AtLeast G (k+1)) :
    2^(cost k+1) ∣ connectingCount G ↔ 2 ∣ properCount G (k+1) := by
  have h := first_bit r hs hk hg
  rw [← Nat.modEq_zero_iff_dvd, show (connectingCount G ≡ 0 [MOD 2^(cost k+1)]) ↔ (2^cost k * properCount G (k+1) ≡ 0 [MOD 2^(cost k+1)]) from ⟨fun e => h.symm.trans e,fun e => h.trans e⟩]
  rw [Nat.modEq_zero_iff_dvd,pow_succ,Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)]

#print axioms first_bit
#print axioms clique_div
#print axioms more_bit
end OMA.S_half_connected_spanning_subgraphs.Colors
