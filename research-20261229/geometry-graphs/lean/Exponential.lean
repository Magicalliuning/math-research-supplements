import ExpInduction
import ExpLate

/-! Exponential moments of all orders. The exponent constant is
uniform over the graph, its size, the open set and the free set. -/
noncomputable section
open Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower

theorem exponential_explicit {n M a : ℕ} {t : ℝ} (s : Fin n) (W R : Edges n)
    (ht : 0 ≤ t) (hM : 2*exp t ≤ M) (ha : 0 < a) (hd : 6*t ≤ (2:ℝ)^a)
    (hp : 2*wide (12*M+4)^2 ≤ (2:ℝ)^a) :
    avg R W (fun x => exp (t*components x)) ≤ exp ((2^a)^(12*M+1)*avg R W components) := by
  have hh : (2:ℝ) ≤ 2^a := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ a from ha)
  have hl : Late n (12*M) (2^a) t := fun W R hm => exp_late s W R ht hM ha hd hm
  exact exp_bound s hh hp hl W R

theorem uniform_exp {t : ℝ} (ht : 0 ≤ t) : ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ}, Fin n → ∀ W R : Edges n,
      avg R W (fun x => exp (t*components x)) ≤ exp (C*avg R W components) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2*exp t)
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (max 1 (max (6*t) (2*wide (12*M+4)^2)))
    (by norm_num : (1:ℝ) < 2)
  obtain ⟨ha,hd,hp⟩ := (max_lt_iff.mp ha).imp_right max_lt_iff.mp
  have hj : 0 < a := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at ha
    exact (lt_irrefl _ ha)
  refine ⟨(2^a)^(12*M+1),by positivity,?_⟩
  intro n s W R
  exact exponential_explicit s W R ht hM.le hj hd.le hp.le

theorem uniform_powers {q : ℝ} (hq : 1 ≤ q) : ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ}, Fin n → ∀ W R : Edges n,
      avg R W (fun x => q^(regions x).card) ≤ exp (C*avg R W components) := by
  obtain ⟨C,hc,h⟩ := uniform_exp (log_nonneg hq)
  refine ⟨C,hc,?_⟩
  intro n s W R
  have hh := h s W R
  have he (x : Edges n) : exp (log q*components x) = q^(regions x).card := by
    rw [components,mul_comm,exp_nat_mul,exp_log (by linarith)]
  simp_rw [he] at hh
  exact hh

theorem half_powers {q : ℝ} (hq : 1 ≤ q) : ∃ B : ℝ, 0 < B ∧
    ∀ {n : ℕ}, Fin n → ∀ G : Graph n, IsHalfConnected G →
      avg G.edgeSet.toFinset ∅ (fun x => q^(regions x).card) ≤ B := by
  obtain ⟨C,hc,h⟩ := uniform_powers hq
  refine ⟨exp (C*2^34),exp_pos _,?_⟩
  intro n s G hh
  have hm : avg G.edgeSet.toFinset ∅ components ≤ 2^34 := by
    have ha := (square_mean G.edgeSet.toFinset ∅ components).trans (half_second hh s).le
    have hq' := (region_law s).mean G.edgeSet.toFinset ∅
    apply (pow_le_pow_iff_left₀ (by linarith : 0 ≤ avg G.edgeSet.toFinset ∅ components)
      (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
    rw [← pow_mul]
    exact ha
  exact (h s _ _).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hc.le))

#print axioms exponential_explicit
#print axioms uniform_exp
#print axioms uniform_powers
#print axioms half_powers
end OMA.S_half_connected_spanning_subgraphs.CutFlower
