import Harmonic
import LateOnes

/-! Vary the iteration count in the moving-window estimate. The parameter
M ≥ 2 trades the admissible zero error for the threshold on positive
deviations of ones. Local setup adapted from LRC07's localized_order in
reductions/oeis-a286297.R1.H2.R1.H1.R1.lean (Apache-2.0). -/

namespace Tri286.Ranks
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag OMA.R_oeis_a286297_R1_H2_R1_H1_R1
open scoped Classical

def ZeroFloor (M : ℕ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ j s : ℕ,
  V (s+j) (-(j:ℤ)) = 0 → Real.sqrt 2*j ≤ (s:ℝ)+C+(1-1/(M:ℝ))*Nat.log 4 j

def scale (M N : ℕ) := 4^(2*Nat.log 4 N/M)

lemma scale_log (M N : ℕ) : Nat.log 4 (scale M N) = 2*Nat.log 4 N/M := by
  unfold scale
  exact Nat.log_pow (by decide) _

def WideBudget (M : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧
    ∀ N : ℕ, (tailSum x (scale M N) N)^2 ≤ (K+ε*Nat.log 4 N)*N^2

lemma transfer_log (M k e : ℕ) (hm : 2 ≤ M) (he : e ≤ k+1) :
    2*(1-1/(M:ℝ))*e+(↑(2*k/M):ℝ)/2+2 ≤ 4+(↑(2*k-k/M):ℝ) := by
  have h₀ : (2:ℝ) ≤ M := by exact_mod_cast hm
  have h₁ : 0 < (M:ℝ) := by linarith
  have h₂ : (e:ℝ) ≤ k+1 := by exact_mod_cast he
  have h₃ : ((k/M:ℕ):ℝ)*M ≤ k := by exact_mod_cast Nat.div_mul_le_self k M
  have h₄ : ((2*k/M:ℕ):ℝ)*M ≤ 2*k := by exact_mod_cast Nat.div_mul_le_self (2*k) M
  rw [Nat.cast_sub (by have := Nat.div_le_self k M; omega)]
  push_cast
  field_simp
  nlinarith only [h₃,h₄,mul_le_mul_of_nonneg_left h₂ (show 0≤(M:ℝ)-1 by linarith)]

set_option maxHeartbeats 600000 in
lemma wide_local (M : ℕ) (hmM : 2 ≤ M) (h₀ : ZeroFloor M) (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1)
    (x d : ℕ → ℕ) (hx : StrictMono x) (di : Function.Injective d)
    (hd : ∀ i, r (x i)=x i+d i)
    (listed : ∀ t, t ≤ r t → ∃ i, x i=t)
    (Q : ℕ → ℝ) (hQ : ∀ n, Q n=2*(∑ i ∈ range n, (d i:ℝ))+n-(n:ℝ)^2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, ∀ n < N, ∃ (G : Finset ℕ) (j m : ℕ → ℕ),
      Set.InjOn j ↑G ∧ Q n = 2*(∑ t ∈ G, (m t:ℝ)) ∧
      ∀ t ∈ G, m t ≠ 0 → j t < 2*N ∧
        (m t:ℝ)*((Nat.log 4 (scale M N):ℝ)/4+1+j t+1) ≤
          2*(tailSum x (scale M N) n-tailSum x (scale M N) (n-m t))+D*2^(2*Nat.log 4 N-Nat.log 4 N/M) := by
  obtain ⟨C,hc,lower⟩ := h₀
  obtain ⟨D,hD,cost⟩ := passing_cost r hr x hx.injective (2*C+4) (by positivity)
  refine ⟨D,hD,fun N n hn => ?_⟩
  let k := 2*Nat.log 4 N-Nat.log 4 N/M
  obtain ⟨G,j,ji,_,gaps,heq⟩ := gaps_in_prefix d di n
  let I (t : ℕ) := (range n).filter (fun i => t<d i)
  let m (t : ℕ) := (I t).card
  refine ⟨G,j,m,ji,?_,?_⟩
  · change (∑ i ∈ range n, d i) = (∑ i ∈ range n, i)+∑ t ∈ G, m t at heq
    have h := congrArg (fun a : ℕ => (a:ℝ)) heq
    have hi := congrArg (fun a : ℕ => (a:ℝ)) (twice_tri_Q n)
    push_cast at h hi
    linarith only [hQ n,h,hi]
  intro t ht hm
  obtain ⟨miss,eq⟩ := gaps t ht
  have miss' (s : ℕ) (hs : s<x n) : r s≠s+t := by
    intro he'
    obtain ⟨i,rfl⟩ := listed s (by omega)
    have := hd i
    exact miss i (hx.lt_iff_lt.mp hs) (by omega)
  obtain ⟨z,hz,price⟩ := cost k t (x n) miss'
  have hsub (i : ℕ) (hi : i ∈ I t) : x i<x n ∧ x i+t<r (x i) := by
    obtain ⟨hn',ht'⟩ := mem_filter.mp hi
    exact ⟨hx (mem_range.mp hn'),by rw [hd]; omega⟩
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hm : 0<(I t).card)
  obtain ⟨hin,hid⟩ := mem_filter.mp hi
  have hip := mem_range.mp hin
  have hir := record_bound r hr x d hx hd listed i
  have hu : m t≤n := by simpa using card_le_card (show I t ⊆ range n from filter_subset _ _)
  change n+j t=t+m t at eq
  refine ⟨by omega,?_⟩
  have hg := log_of_gap (n:=N) (show t<2*N by omega)
  have hlow : 2*Real.sqrt 2*t+((Nat.log 4 (scale M N):ℝ)/2+2) ≤ 2*(z:ℝ)+(2*C+4)+k := by
    rw [scale_log]
    dsimp only [k]
    linarith only [lower t z hz, transfer_log M (Nat.log 4 N) (Nat.log 4 t) hmM hg]
  let J := Ico (n-m t) n
  have hc₀ : J.card=m t := by dsimp [J]; rw [Nat.card_Ico]; omega
  have hj₀ : J ⊆ range n := fun a ha => mem_range.mpr (mem_Ico.mp ha).2
  have hcost : Real.sqrt 2*J.card^2+(2*Real.sqrt 2*t+((Nat.log 4 (scale M N):ℝ)/2+2))*J.card ≤
      2*(∑ i ∈ J, (x i:ℝ))+D*2^k := by
    have hs := last_sum x hx n (I t) (filter_subset _ _)
    rw [hc₀]
    dsimp [J,m]
    linarith only [price (I t) hsub,hs,
      mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg (α:=ℝ) (I t).card)]
  have hw := last_price x (scale M N) n t (j t) J hj₀ (by rwa [hc₀]) (D*2^k) hcost
  rw [hc₀] at hw
  have he : tailSum x (scale M N) (n-m t)+(∑ i ∈ J, late x (scale M N) i) = tailSum x (scale M N) n :=
    sum_range_add_sum_Ico _ (Nat.sub_le n (m t))
  change _ ≤ _ + D*2^k
  linarith only [hw,he]


lemma scale_factor (M N : ℕ) (hm : 2≤M) :
    let k : ℝ := Nat.log 4 N
    let L : ℝ := Nat.log 4 (scale M N)/4+1
    k/2+1 ≤ M*L ∧ L ≤ k+1 := by
  dsimp
  rw [scale_log]
  let k := Nat.log 4 N
  have h₁ : 2*(k:ℝ) ≤ M*((↑(2*k/M):ℝ)+1) := by
    exact_mod_cast (by
      rw [mul_add,mul_one]
      have := Nat.mod_add_div (2*k) M
      have := Nat.mod_lt (2*k) (show 0<M by omega)
      omega : 2*k ≤ M*(2*k/M+1))
  have h₂ : (↑(2*k/M):ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast Nat.div_le_self (2*k) M
  have h₀ : (2:ℝ) ≤ M := by exact_mod_cast hm
  dsimp only [k] at h₁ h₂
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 4 N)]

lemma aggregate (M k ε K B n W A L Q C : ℝ) (hm : 2≤M) (he : 0<ε)
    (hk : 0≤k) (hn : 0≤n) (hw : 0≤W) (hc : 0≤C) (hl : 0<L)
    (hlo : k/2+1 ≤ M*L) (hhi : L≤k+1)
    (raw : L*Q ≤ 2*(5*A^2+W^2)+2*L*n*W*(2*k+4))
    (tail : A^2 ≤ (K+ε/(40*M)*k)*n^2)
    (price : (k+1)^2*W ≤ B*n)
    (tiny : M*(10*K+2*B^2+8*B)*n^2 ≤ (k/2+1)*(ε/2*n^2+C)) :
    Q ≤ ε*n^2+C := by
  have e₀ : 0<M := by linarith
  have h₁ : W ≤ B*n := by
    linarith [mul_le_mul_of_nonneg_right (show 1≤(k+1)^2 by nlinarith) hw]
  have h₂ : W^2 ≤ B^2*n^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hw h₁ _
  have h₃ : 2*L*n*W*(2*k+4) ≤ 8*B*n^2 := by
    have h : L*(2*k+4) ≤ 4*(k+1)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hhi (show 0≤2*k+4 by positivity),hk,sq_nonneg k]
    linarith only [mul_le_mul_of_nonneg_right h (show 0≤n*W by positivity),
      mul_le_mul_of_nonneg_left price hn]
  have h₄ : 10*(ε/(40*M)*k) ≤ ε/2*L := by
    field_simp
    linarith only [hlo]
  have h₅ : (10*K+2*B^2+8*B)*n^2 ≤ L*(ε/2*n^2+C) := by
    apply (mul_le_mul_iff_right₀ e₀).mp
    linarith only [tiny,mul_le_mul_of_nonneg_right hlo (show 0≤ε/2*n^2+C by positivity)]
  apply (mul_le_mul_iff_right₀ hl).mp
  linarith only [raw,tail,h₂,h₃,h₅,mul_le_mul_of_nonneg_right h₄ (sq_nonneg n)]

lemma wide_total (M : ℕ) (hm : 2≤M) (h₀ : ZeroFloor M) (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1)
    (x d : ℕ → ℕ) (hx : StrictMono x) (di : Function.Injective d)
    (hd : ∀ i, r (x i)=x i+d i)
    (listed : ∀ t, t ≤ r t → ∃ i, x i=t)
    (Q : ℕ → ℝ) (hQ : ∀ n, Q n=2*(∑ i ∈ range n, (d i:ℝ))+n-(n:ℝ)^2)
    (budget : WideBudget M x) :
    (∀ n, 0 ≤ Q n) ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, (∑ i ∈ range n, Q i) ≤ ε*n^2+C := by
  obtain ⟨D,hD,cuts⟩ := wide_local M hm h₀ r hr x d hx di hd listed Q hQ
  constructor
  · intro n
    obtain ⟨G,j,m,_,eq,_⟩ := cuts (n+1) n (by omega)
    rw [eq]
    exact mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  intro ε he
  have hm' : (2:ℝ)≤M := by exact_mod_cast hm
  have hm₀ : (0:ℝ)<M := by linarith
  obtain ⟨K,hk,h⟩ := budget (ε/(40*M)) (by positivity)
  let B := D*4*(M:ℝ)^2
  have hb : 0≤B := by dsimp [B]; positivity
  obtain ⟨C,hc,hh⟩ := tiny_linear (M*(10*K+2*B^2+8*B)) (ε/2) (by positivity) (by positivity)
  refine ⟨C,hc,fun N => ?_⟩
  by_cases hz : N=0
  · simpa [hz] using hc
  obtain ⟨mono,hnn⟩ := tail_mono x (scale M N)
  let k := Nat.log 4 N
  let W := D*2^(2*k-k/M)
  let L := (Nat.log 4 (scale M N):ℝ)/4+1
  have hw : 0 ≤ W := by dsimp [W]; positivity
  have hl : 0 < L := by dsimp [L]; positivity
  have w : ((k:ℝ)+1)^2*W ≤ B*N := by
    have it : ((k:ℝ)+1)^2 * 2^(2*k-k/M) ≤ 4*M^2*(N:ℝ) := iter_bound M N hm hz
    dsimp only [B,W]
    linarith only [mul_le_mul_of_nonneg_left it hD]
  have b := harmonic_ranks N (tailSum x (scale M N)) Q mono hnn L W hl hw (cuts N)
  obtain ⟨l,u⟩ := scale_factor M N hm
  exact aggregate _ _ _ _ _ _ _ _ _ _ _ hm' he (Nat.cast_nonneg k) (Nat.cast_nonneg N)
    hw hc hl l u b (h N) w (hh N)


def WideTest (M : ℕ) : Prop := ∃ x : ℕ → ℕ, StrictMono x ∧
  (∀ s, (∃ i, x i=s) ↔ ∃ j : ℕ, V (s+j) (-(j:ℤ)) = 1) ∧
    Variation x ∧ WideBudget M x

theorem wide_ones (M : ℕ) (hm : 2 ≤ M) (z : ZeroFloor M) (mom : WideTest M) :
    OMA.R_oeis_a286297_R1_H2_R1.H1 := by
  intro c hc
  choose r hr using fun t => actual_left_rays t 1
  let C := c.toNat-1
  have hit : ∃ t, r t+(C+1)=t := by
    by_contra! miss
    exact via_order (WideBudget M) mom (wide_total M hm z) r hr C miss
  obtain ⟨t,ht⟩ := hit
  exact occurs_at_Y r hr c t (by dsimp [C] at ht; omega)

theorem twice_zero (z : ZeroFloor 2) (mom : MomentTest) :
    OMA.R_oeis_a286297_R1_H2_R1.H1 := by
  apply wide_ones 2 le_rfl z
  obtain ⟨x,hx,listed,hv,budget⟩ := mom
  refine ⟨x,hx,listed,hv,?_⟩
  have eq (n : ℕ) : tailSum x (scale 2 n) n=tailSum x n n := by
    simp [tailSum,late,scale_log]
  simpa only [WideBudget,TailBudget,eq] using (show TailBudget x from budget)


lemma scale_ratio (M n : ℕ) (hm : 2 ≤ M) :
    (Nat.log 4 n:ℝ)+1 ≤ M*((Nat.log 4 (scale M n):ℝ)+1) := by
  rw [scale_log]
  let k := Nat.log 4 n
  exact_mod_cast (by
    rw [mul_add,mul_one]
    have := Nat.mod_add_div (2*k) M
    have := Nat.mod_lt (2*k) (show 0<M by omega)
    omega : k+1 ≤ M*(2*k/M+1))

theorem wide_from_parent (M : ℕ) (hm : 2 ≤ M)
    (h : OMA.R_oeis_a286297_R1_H2_R1_H1_R1.H2) : WideTest M := by
  obtain ⟨x,hx,listed,budget⟩ := h
  let E (n : ℕ) := ∑ i ∈ range n, ((x i:ℝ)-Real.sqrt 2*i)^2
  let F (n : ℕ) := 2*(∑ i ∈ range n, (x i:ℝ))-Real.sqrt 2*n^2
  refine ⟨x,hx,listed,variation_small x E F (fun _ => rfl) (fun _ => rfl) budget,?_⟩
  intro ε he
  have hm₀ : (0:ℝ)<M := by exact_mod_cast (by omega : 0<M)
  obtain ⟨K,hK,h⟩ := budget (ε/M^2/18) (by positivity)
  refine ⟨M^2*(18*K+2),by positivity,fun n => ?_⟩
  let A := tailSum x (scale M n) n
  have ha : 0 ≤ A := (tail_mono x (scale M n)).2 n
  have hs := sum_le_sum (s:=range n) (fun i _ => late_square x (scale M n) i)
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one] at hs
  change ((Nat.log 4 (scale M n):ℝ)+1)*A ≤ 3*E n+n at hs
  have hA : ((Nat.log 4 n:ℝ)+1)*(A/M) ≤ 3*E n+n := by
    rw [← mul_div_assoc,div_le_iff₀ hm₀]
    linarith only [mul_le_mul_of_nonneg_right (scale_ratio M n hm) ha,
      mul_le_mul_of_nonneg_left hs hm₀.le]
  have hp := late_algebra _ _ _ (E n) _ (ε/M^2) (Nat.cast_nonneg _)
    (div_nonneg ha hm₀.le) hK (by positivity) hA (h n)
  rw [div_pow,div_le_iff₀ (by positivity : 0<(M:ℝ)^2)] at hp
  apply hp.trans
  apply le_of_eq
  field_simp

theorem zero_relaxation (M : ℕ) (hm : 2 ≤ M)
    (h : OMA.R_oeis_a286297_R1_H2_R1_H1_R1.H1) : ZeroFloor M := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun j s hs => ?_⟩
  have hm' : (2:ℝ) ≤ M := by exact_mod_cast hm
  have hq : 1/(M:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hm'
  linarith [h j s hs,mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α:=ℝ) (Nat.log 4 j)),
    Nat.cast_nonneg (α:=ℝ) (Nat.log 4 j)]

end Tri286.Ranks
