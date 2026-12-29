import Streams

/-! The same signed sum at cut zero detects an omission at any cut.
A strictly positive integer is forced even if there is a single omission. -/
namespace Tri286.Offset
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

variable {v : ℕ} {r : ℕ → ℕ}

lemma change_cut (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (J C : ℕ) :
    ∃ q B : ℤ, ∀ n : ℕ,
      |flux r 0 0 n+((C:ℤ)-J)*tilt r n-flux r J C n-q*n| ≤ B := by
  obtain ⟨H,h⟩ := align hr J C
  obtain ⟨a,A,ha⟩ := move_eventual _ _ (src_le r J C) (src_le r 0 0) 0 0 H
    (by intro i hi; exact (h i hi).1)
  obtain ⟨b,B,hb⟩ := move_eventual _ _ (mid_le r J C) (mid_le r 0 0) C J H
    (fun i hi => (h i hi).2.1)
  obtain ⟨c,D,hc⟩ := move_eventual _ _ (far_le r J C) (far_le r 0 0) (2*C) (2*J) H
    (fun i hi => (h i hi).2.2)
  refine ⟨b+c-a-(C-J),A+B+D,fun n => ?_⟩
  have u := abs_le.mp (ha n).2
  have m := abs_le.mp (hb n).2
  have y := abs_le.mp (hc n).2
  have z := congrArg (fun z : ℤ => ((C:ℤ)-J)*z) (at_center hr n)
  rw [cone_identity hr 0 0,cone_identity hr J C,abs_le]
  push_cast at u m y
  constructor <;> linarith only [u.1,u.2,m.1,m.2,y.1,y.2,z]

theorem line_at_zero (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (miss : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v) :
    ∃ q B : ℤ, ∀ n : ℕ, |flux r 0 0 n + c*tilt r n - q*n| ≤ B := by
  let J := (-c).toNat
  let C := c.toNat
  have hm (i : ℕ) : r i+C ≠ i+J := by
    intro e
    exact miss (occurs_at_Y r hr c i (by dsimp [J,C] at e;omega))
  obtain ⟨p,A,h⟩ := change_cut hr J C
  have he : (C:ℤ)-J=c := by dsimp [J,C];omega
  rw [he] at h
  obtain ⟨m,b,H,hH⟩ := flux_affine r hr J C hm
  let R (n : ℕ) := |flux r 0 0 n + c*tilt r n - (m+p)*n|
  let S := ∑ i ∈ range H, R i
  have ha : 0≤A := (abs_nonneg _).trans (h 0)
  have hs : 0≤S := sum_nonneg (fun i _ => abs_nonneg _)
  refine ⟨m+p,S+A+|b|,fun n => ?_⟩
  rcases lt_or_ge n H with hl|hl
  · have h₀ : R n ≤ S := single_le_sum (f:=R) (fun i _ => abs_nonneg _) (mem_range.mpr hl)
    exact h₀.trans (by linarith [abs_nonneg b])
  have hp := h n
  rw [hH n hl,abs_le] at hp
  rw [abs_le]
  constructor <;> linarith only [hp.1,hp.2,neg_le_abs b,le_abs_self b,hs]

lemma sublinear_tilt (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (miss : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v) (δ : ℝ) (hd : 0<δ) :
    ∃ D : ℝ, ∀ n : ℕ, |(tilt r n:ℝ)| ≤ δ*n+D := by
  have hm (i : ℕ) : r i+c.toNat ≠ i+(-c).toNat := by
    intro e
    exact miss (occurs_at_Y r hr c i (by omega))
  obtain ⟨K,hK⟩ := upper_missing r hr _ _ hm
  exact small_tilt r hr K hK δ hd

def Slope (r : ℕ → ℕ) (q : ℤ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ H : ℕ, ∀ n ≥ H, |(flux r 0 0 n:ℝ)-q*n| ≤ ε*n

lemma line_limit (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (miss : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v) (q B : ℤ)
    (line : ∀ n : ℕ, |flux r 0 0 n+c*tilt r n-q*n| ≤ B) : Slope r q := by
  intro ε he
  let δ := ε/(2*(|(c:ℝ)|+1))
  have hd : 0<δ := by dsimp [δ];positivity
  have hδ : δ*(2*(|(c:ℝ)|+1))=ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨D,hD⟩ := sublinear_tilt hr c miss δ hd
  obtain ⟨N,hN⟩ := exists_nat_gt (((B:ℝ)+|(c:ℝ)| * D)/(ε/2))
  refine ⟨N,fun n hn => ?_⟩
  have h₁ : (B:ℝ)+|(c:ℝ)| * D < n*(ε/2) :=
    (div_lt_iff₀ (by positivity : 0<ε/2)).mp (hN.trans_le (by exact_mod_cast hn))
  have h₂ := mul_le_mul_of_nonneg_left (hD n) (abs_nonneg (c:ℝ))
  have h₃ : |(flux r 0 0 n:ℝ)+c*(tilt r n:ℝ)-q*n| ≤ (B:ℝ) := by exact_mod_cast line n
  have h₄ := congrArg (fun t : ℝ => t*n) hδ
  have h₅ : 0 ≤ δ*n := by positivity
  rw [← abs_mul] at h₂
  rw [abs_le] at h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂.1,h₂.2,h₃.1,h₃.2,h₄,h₅]

theorem integer_slope (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (miss : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v) :
    ∃ q : ℤ, 1 ≤ q ∧ Slope r q ∧
      ∃ B : ℤ, ∀ n : ℕ, |flux r 0 0 n + c*tilt r n - q*n| ≤ B := by
  obtain ⟨q,B,h⟩ := line_at_zero hr c miss
  have limit := line_limit hr c miss q B h
  refine ⟨q,?_,limit,B,h⟩
  by_contra! hq
  obtain ⟨N,hN⟩ := limit (1/2) (by norm_num)
  apply miss
  apply single_test r hr _ c
  refine ⟨1/2,by norm_num,fun H => ⟨H+N,by omega,?_⟩⟩
  have qn : (q:ℝ) ≤ 0 := by exact_mod_cast (by omega : q ≤ 0)
  linarith only [(abs_le.mp (hN (H+N) (by omega))).2,
    mul_nonpos_of_nonpos_of_nonneg qn (Nat.cast_nonneg (α:=ℝ) (H+N))]

lemma unique_slope {p q : ℤ} (hp : Slope r p) (hq : Slope r q) : p=q := by
  obtain ⟨P,hP⟩ := hp (1/4) (by norm_num)
  obtain ⟨Q,hQ⟩ := hq (1/4) (by norm_num)
  let n := P+Q+1
  have h₁ := abs_le.mp (hP n (by dsimp [n];omega))
  have h₂ := abs_le.mp (hQ n (by dsimp [n];omega))
  have hn : (0:ℝ)<n := by exact_mod_cast (by dsimp [n];omega : 0<n)
  by_contra he
  rcases lt_or_gt_of_ne he with h|h
  · have h' : (p:ℝ)+1 ≤ q := by exact_mod_cast (by omega : p+1 ≤ q)
    linarith [mul_le_mul_of_nonneg_right h' hn.le]
  have h' : (q:ℝ)+1 ≤ p := by exact_mod_cast (by omega : q+1 ≤ p)
  linarith [mul_le_mul_of_nonneg_right h' hn.le]

theorem two_lines (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c d : ℤ) (ne : c ≠ d)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v)
    (md : ¬ ∃ n : ℕ, |d| ≤ n ∧ V n d=v) :
    ∃ q : ℤ, 1 ≤ q ∧ ∃ K : ℤ, ∀ n : ℕ,
      |tilt r n| ≤ K ∧ |flux r 0 0 n-q*n| ≤ K := by
  obtain ⟨p,hp,lp,A,a⟩ := integer_slope hr c mc
  obtain ⟨q,_,lq,B,b⟩ := integer_slope hr d md
  have he := unique_slope lp lq
  subst q
  have ha : 0≤A := (abs_nonneg _).trans (a 0)
  have hb : 0≤B := (abs_nonneg _).trans (b 0)
  refine ⟨p,hp,A+B+A+|c| * (A+B),fun n => ?_⟩
  have a' := abs_le.mp (a n)
  have b' := abs_le.mp (b n)
  have hh : |(c-d)*tilt r n| ≤ A+B := by rw [abs_le];constructor <;> linarith
  have ht : |tilt r n| ≤ A+B := by
    rw [abs_mul] at hh
    have hcd : (1:ℤ) ≤ |c-d| := by have := abs_pos.mpr (sub_ne_zero.mpr ne);omega
    exact le_trans (le_mul_of_one_le_left (abs_nonneg _) hcd) hh
  have hc := mul_le_mul_of_nonneg_left ht (abs_nonneg c)
  rw [← abs_mul] at hc
  refine ⟨by linarith [mul_nonneg (abs_nonneg c) (show 0≤A+B by omega)],?_⟩
  rw [abs_le] at hc ⊢
  constructor <;> linarith
end Tri286.Offset
