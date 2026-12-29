import Tail

namespace Tri286.Ranks
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1_H1_R1

def TailBudget (x : ℕ → ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧
  ∀ n : ℕ, (tailSum x n n)^2 ≤ (K+ε*Nat.log 4 n)*n^2

lemma combine_prices (η D W ε K A k n C Q : ℝ)
    (hn : 1 ≤ n) (hk : 0≤k) (he : 0<ε) (hc : 0≤C)
    (hη : η=ε/16)
    (cost : (k/4+1)*Q ≤ 2*(5*A^2+W^2+n*W^2/(4*η))+4*η*(k/4+1)*n^2)
    (t : A^2 ≤ (K+ε/160*k)*n^2)
    (hw : W^2 ≤ D^2*n)
    (b : (10*K+2*D^2+D^2/(2*η))*n^2 ≤ (k/2+1)*(ε/4*n^2+C)) :
    Q ≤ ε*n^2+2*C := by
  have hη' : 0<η := by linarith
  have w : n*W^2/(4*η) ≤ D^2/(4*η)*n^2 := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ n by linarith)]
  have w' : W^2 ≤ D^2*n^2 := hw.trans (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg D))
  have e : D^2/(2*η) = 2*(D^2/(4*η)) := by field_simp; ring
  rw [e] at b
  rw [hη] at cost b w
  apply (mul_le_mul_iff_right₀ (show 0<k/4+1 by positivity)).mp
  linarith only [cost,t,w,w',b,hc,show 0 ≤ ε*n^2 by positivity]

lemma total_order (h₀ : H1) (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1)
    (x d : ℕ → ℕ) (hx : StrictMono x) (di : Function.Injective d)
    (hd : ∀ i, r (x i)=x i+d i)
    (listed : ∀ t, t ≤ r t → ∃ i, x i=t)
    (Q : ℕ → ℝ) (hQ : ∀ n, Q n=2*(∑ i ∈ range n, (d i:ℝ))+n-(n:ℝ)^2)
    (budget : TailBudget x) :
    (∀ n, 0 ≤ Q n) ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, (∑ i ∈ range n, Q i) ≤ ε*n^2+C := by
  obtain ⟨D,hD,cuts⟩ := local_tail h₀ r hr x d hx di hd listed Q hQ
  constructor
  · intro n
    obtain ⟨G,j,m,_,eq,_⟩ := cuts (n+1) n (by omega)
    rw [eq]
    exact mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  intro ε he
  let η := ε/16
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨K,hk,h⟩ := budget (ε/160) (by positivity)
  let R := 10*K+2*D^2+D^2/(2*η)
  obtain ⟨C,hc,hh⟩ := tiny_linear R (ε/4) (by dsimp [R]; positivity) (by positivity)
  refine ⟨2*C,by positivity,fun N => ?_⟩
  by_cases hz : N=0
  · simp [hz,hc]
  obtain ⟨hm,hnn⟩ := tail_mono x N
  let k := Nat.log 4 N
  have w : (D*2^k)^2 ≤ D^2*(N:ℝ) := by
    rw [mul_pow,← pow_mul,mul_comm k, pow_mul,show (2:ℝ)^2=4 by norm_num]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 4 hz) (sq_nonneg _)
  have b := rank_sum N (tailSum x N) Q hm hnn ((k:ℝ)/4+1) (D*2^k) η
    (by positivity) (by positivity) hη (cuts N)
  exact combine_prices η D _ ε K _ _ _ C _ (by exact_mod_cast (by omega : 1 ≤ N))
    (Nat.cast_nonneg k) he hc rfl b (h N) w (hh N)

end Tri286.Ranks
