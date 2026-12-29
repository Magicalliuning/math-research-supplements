import Order

/-! This file uses the averaged split from LRC07 and adapts the assembly
of all_positive in reductions/oeis-a286297.R1.H2.R1.H1.R1.lean
(Apache-2.0). The ordering bound is supplied by RankWindows, Tail and Order.
-/
namespace Tri286.Ranks
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag OMA.R_oeis_a286297_R1_H2_R1_H1_R1
open scoped Classical

def Variation (x : ℕ → ℕ) : Prop :=
  let F (n : ℕ) := 2*(∑ i ∈ range n, (x i:ℝ))-Real.sqrt 2*n^2
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ,
    (∑ i ∈ range n, |F (i+1)-F i|) ≤ (C+ε*Nat.log 4 n)*n

def MomentTest : Prop := ∃ x : ℕ → ℕ, StrictMono x ∧
  (∀ s, (∃ i, x i=s) ↔ ∃ j : ℕ, V (s+j) (-(j:ℤ)) = 1) ∧
  Variation x ∧ TailBudget x

lemma late_square (x : ℕ → ℕ) (N i : ℕ) :
    ((Nat.log 4 N:ℝ)+1)*late x N i ≤
      3*((x i:ℝ)-Real.sqrt 2*i)^2 + 1 := by
  let u := (x i:ℝ)-Real.sqrt 2*i
  let k : ℝ := Nat.log 4 N
  have h : 0 ≤ k := Nat.cast_nonneg _
  change (k+1)*max 0 (u-k/8) ≤ 3*u^2+1
  rcases le_total 0 (u-k/8) with ha|ha
  · rw [max_eq_right ha]
    nlinarith [sq_nonneg (u-k/4),sq_nonneg (u-1/2)]
  rw [max_eq_left ha, mul_zero]
  positivity

lemma late_algebra (k n A E K ε : ℝ) (hk : 0≤k) (ha : 0≤A) (hK : 0≤K) (he : 0<ε)
    (h : (k+1)*A ≤ 3*E+n) (hs : E^2 ≤ (K+ε/18*k^3)*n^2) :
    A^2 ≤ (18*K+2+ε*k)*n^2 := by
  have hb : ((k+1)*A)^2 ≤ (3*E+n)^2 :=
    pow_le_pow_left₀ (by positivity) h _
  have h₁ : (18*K+2)*n^2 ≤ (18*K+2)*(k+1)^2*n^2 := by
    have h₂ : 1 ≤ (k+1)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (18*K+2)*n^2 by positivity)]
  apply (mul_le_mul_iff_right₀ (show 0 < (k+1)^2 by positivity)).mp
  linarith only [hb,hs,h₁,sq_nonneg (3*E-n),
    show 0 ≤ ε*k*(2*k+1)*n^2 by positivity]

theorem from_parent (h : OMA.R_oeis_a286297_R1_H2_R1_H1_R1.H2) : MomentTest := by
  obtain ⟨x,hx,listed,budget⟩ := h
  let E (n : ℕ) := ∑ i ∈ range n, ((x i:ℝ)-Real.sqrt 2*i)^2
  let F (n : ℕ) := 2*(∑ i ∈ range n, (x i:ℝ))-Real.sqrt 2*n^2
  refine ⟨x,hx,listed,variation_small x E F (fun _ => rfl) (fun _ => rfl) budget,?_⟩
  intro ε he
  obtain ⟨K,hK,h⟩ := budget (ε/18) (by positivity)
  refine ⟨18*K+2,by positivity,fun n => ?_⟩
  have hs := sum_le_sum (s:=range n) (fun i _ => late_square x n i)
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one] at hs
  exact late_algebra _ _ _ (E n) _ _ (Nat.cast_nonneg _) ((tail_mono x n).2 n) hK he hs (h n)

set_option maxHeartbeats 800000 in
lemma via_order (X : (ℕ → ℕ) → Prop)
    (h₁ : ∃ x : ℕ → ℕ, StrictMono x ∧
      (∀ s, (∃ i, x i=s) ↔ ∃ j : ℕ, V (s+j) (-(j:ℤ)) = 1) ∧ Variation x ∧ X x)
    (prices : ∀ (r : ℕ → ℕ)
    (_hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1)
    (x d : ℕ → ℕ) (_hx : StrictMono x) (_di : Function.Injective d)
    (_hd : ∀ i, r (x i)=x i+d i)
    (_listed : ∀ t, t ≤ r t → ∃ i, x i=t)
    (Q : ℕ → ℝ) (_hQ : ∀ n, Q n=2*(∑ i ∈ range n, (d i:ℝ))+n-(n:ℝ)^2)
    (_budget : X x),
    (∀ n, 0 ≤ Q n) ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, (∑ i ∈ range n, Q i) ≤ ε*n^2+C)
    (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1)
    (C : ℕ) (miss : ∀ t, r t+(C+1) ≠ t) : False := by
  obtain ⟨x,hx,hlist,variation,tailBudget⟩ := h₁
  let F (n : ℕ) := 2*(∑ i ∈ range n, (x i:ℝ))-Real.sqrt 2*n^2
  have hv := variation
  unfold Variation at hv
  dsimp only at hv
  let U (i : ℕ) := i ≤ r i
  let f (i : ℕ) := r i-i+(C+1)
  let d (i : ℕ) := r (x i)-x i
  have hu (s : ℕ) : U s ↔ ∃ i, x i=s := by
    rw [hlist]
    constructor
    · intro h
      change s ≤ r s at h
      refine ⟨r s-s,?_⟩
      rw [label_cell,Nat.add_sub_of_le h]
      exact (hr s).2
    rintro ⟨j,h⟩
    rw [label_cell] at h
    have := actual_left_injective (hr s).1 (by omega : s ≤ 2*(s+j))
      ((hr s).2.trans h.symm)
    change s ≤ r s
    omega
  have ux (i : ℕ) : U (x i) := (hu _).mpr ⟨i,rfl⟩
  have hf (i : ℕ) (h : U i) : i+f i=r i+(C+1) := by
    dsimp [U] at h
    dsimp [f]
    omega
  have fi : Set.InjOn f {i | U i} := by
    intro i hi j hj he
    have := hf i hi
    have := hf j hj
    exact projection_inj_Y r hr i j (Or.inl (by omega))
  have ci : Set.InjOn (fun i => i+f i) {i | U i} := by
    intro i hi j hj he
    have := hf i hi
    have := hf j hj
    dsimp at he
    exact row_inj_Y r hr (show r i=r j by omega)
  have vi : Set.InjOn (fun i => i+2*f i) {i | U i} := by
    intro i hi j hj he
    have := hf i hi
    have := hf j hj
    dsimp at he
    exact projection_inj_Y r hr i j (Or.inr (by omega))
  obtain ⟨H,tail⟩ := positive_tail r hr C miss U (fun _ => Iff.rfl) f hf
  rcases weight_alternative U f H C ci vi tail with ⟨B,h⟩|⟨B,h⟩
  · obtain ⟨K,_,budget⟩ := hv (1/8) (by norm_num)
    refine crowded_case C B U x f K ?_ hx.injective ux fi
      (fun i _ => by dsimp [f]; omega) h
    intro n
    exact ((le_abs_self _).trans (var_bound F (by simp [F]) n n le_rfl)).trans (budget n)
  have di : Function.Injective d := by
    intro i j he
    exact hx.injective (fi (ux i) (ux j) (congrArg (fun t => t+(C+1)) he))
  have hd (i : ℕ) : r (x i)=x i+d i := (Nat.add_sub_of_le (ux i)).symm
  let Q (n : ℕ) := 2*(∑ i ∈ range n, (d i:ℝ))+n-(n:ℝ)^2
  obtain ⟨hq,order⟩ := prices r hr x d hx di hd
    (fun i => (hu i).mp) Q (fun _ => rfl) tailBudget
  exact sparse_case C B x d f F Q (fun _ => rfl) (fun _ => rfl) hv
    (fun _ => rfl) hq order (sparse_prefix U f x hx hu C B h)

set_option maxHeartbeats 800000 in
lemma via_windows (h₀ : OMA.R_oeis_a286297_R1_H2_R1_H1_R1.H1) (h₁ : MomentTest) (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1)
    (C : ℕ) (miss : ∀ t, r t+(C+1) ≠ t) : False := by
  exact via_order TailBudget h₁ (total_order h₀) r hr C miss

theorem positive_ones : OMA.R_oeis_a286297_R1_H2_R1_H1_R1.H1 → MomentTest → OMA.R_oeis_a286297_R1_H2_R1.H1 := by
  intro h₀ h₁ c hc
  choose r hr using fun t => actual_left_rays t 1
  let C := c.toNat-1
  have hit : ∃ t, r t+(C+1)=t := by
    by_contra! miss
    exact via_windows h₀ h₁ r hr C miss
  obtain ⟨t,ht⟩ := hit
  exact occurs_at_Y r hr c t (by dsimp [C] at ht; omega)

end Tri286.Ranks
