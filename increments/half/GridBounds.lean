import LargeFans

/-! Choose a dense core with eight times the precision parameter and
tune the isolation product after compensating for one fixed degree. -/
namespace OMA.S_half_connected_spanning_subgraphs.Multi
open SimpleGraph Finset Stars FairStates Tune
open scoped Classical
variable {m s a b k : ℕ}

lemma dimensions (ha : a=2^s) (hs : 4 ≤ s) (hb : 2*s ≤ b) (hn : a*b=8*m) :
    16 ≤ a ∧ a ≤ m ∧ b ≤ m ∧ s ≤ a ∧ m+6 ≤ (a-1)*(b-1) := by
  have ha0 : 16 ≤ a := by rw [ha];exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hs
  have hm := Nat.mul_le_mul_left a (show 8 ≤ b by omega)
  rw [mul_comm a 8] at hm
  have hm' := Nat.mul_le_mul_right b (show 8 ≤ a by omega)
  have hw := Nat.lt_two_pow_self (n:=s)
  rw [Nat.sub_mul,Nat.mul_sub a b,one_mul,mul_one]
  omega

lemma small (hm : 16 ≤ m) : 8*m ≤ 2^(m-6) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    rw [show m+1-6=m-6+1 by omega,pow_succ]
    omega

theorem error (hm : 16 ≤ m) (hn : a*b=8*m) (hb : b ≤ m) :
    ((a*b:ℕ):ℝ)*(3/4:ℝ)^(a*b-2*b) ≤ step (m+6) := by
  have h1 : (3/4:ℝ)^(a*b-2*b) ≤ step (2*m) := by
    apply le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show 3*(2*m) ≤ a*b-2*b by omega))
    unfold step
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 : ((a*b:ℕ):ℝ) ≤ (2:ℝ)^(m-6) := by rw [hn];exact_mod_cast small hm
  apply le_trans (mul_le_mul h2 h1 (by positivity) (by positivity))
  have he : 2*m=(m-6)+(m+6) := by omega
  unfold step
  rw [he,pow_add,← mul_assoc,← mul_pow]
  norm_num

theorem target (hs : 4 ≤ s) (hsm : s ≤ m) (ha : 2 ≤ a) (y : ℝ)
    (hy : 1/3 < y) (hy' : y ≤ 3/4) :
    ∃ (k : ℕ) (d : ℕ → ℕ), k ≤ 2*2^s + 2*(m+6) ∧
      (∀ i < k, s ≤ d i ∧ d i ≤ m+6) ∧
      y ≤ keep a * cum d k ∧ keep a * cum d k < y + step (m+6) := by
  have hv : 3/4 ≤ keep a := by
    have ht := step_mono ha
    norm_num [step] at ht
    unfold keep step
    linarith
  have hp : 0 < keep a := by linarith
  obtain ⟨k,d,hn,h1,h2,h3⟩ := tune (show 2 ≤ s by omega) (show s ≤ m+6 by omega) (y/keep a)
    ((lt_div_iff₀ hp).mpr (by linarith [keep_le a])) ((div_le_one hp).mpr (hy'.trans hv))
  refine ⟨k,d,hn,h1,?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hp).mp h2
  have ht := mul_lt_mul_of_pos_left h3 hp
  rw [mul_add,mul_div_cancel₀ _ hp.ne'] at ht
  exact ht.trans_le (add_le_add le_rfl (mul_le_of_le_one_left
    (step_pos _).le (keep_le _)))

lemma value {T : Fans (a*b) k} {d : ℕ → ℕ} {D : Finset (Fin (a*b))}
    (ht : ∀ i, (T i).card = d i.val) (hd : D.card=a) :
    (∏ i, keep ((extend T D) i).card) = keep a * cum d k := by
  rw [Fin.prod_univ_succ]
  simp only [extend,Fin.cons_zero,hd,Fin.cons_succ,ht]
  unfold cum
  rw [← Fin.prod_univ_eq_prod_range (fun i => keep (d i)) k]

#print axioms dimensions
#print axioms error
#print axioms target
#print axioms value
end OMA.S_half_connected_spanning_subgraphs.Multi
