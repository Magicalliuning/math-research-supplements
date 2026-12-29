import RankWindows

/-!
Adapted from LRC07, reductions/oeis-a286297.R1.H2.R1.H1.R1.lean,
in particular the setup of localized_order and cost_of_order (Apache-2.0).
The estimates below use a one-sided first moment, with a moving threshold
and a rank-dependent window, in place of the full squared error.
-/
namespace Tri286.Ranks
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag OMA.R_oeis_a286297_R1_H2_R1_H1_R1
open scoped Classical

noncomputable def late (x : ℕ → ℕ) (N i : ℕ) : ℝ :=
  max 0 ((x i:ℝ)-Real.sqrt 2*i-(Nat.log 4 N:ℝ)/8)

noncomputable def tailSum (x : ℕ → ℕ) (N n : ℕ) : ℝ :=
  ∑ i ∈ range n, late x N i

lemma tail_mono (x : ℕ → ℕ) (N : ℕ) :
    Monotone (tailSum x N) ∧ ∀ n, 0 ≤ tailSum x N n := by
  have h (i : ℕ) : 0 ≤ late x N i := le_max_left _ _
  exact ⟨fun _ _ he => sum_le_sum_of_subset_of_nonneg (range_mono he) (fun i _ _ => h i),
    fun _ => sum_nonneg (fun i _ => h i)⟩

lemma last_price (x : ℕ → ℕ) (N n d j : ℕ) (I : Finset ℕ)
    (hi : I ⊆ range n) (eq : n+j=d+I.card) (B : ℝ)
    (cost : Real.sqrt 2*I.card^2+(2*Real.sqrt 2*d+((Nat.log 4 N:ℝ)/2+2))*I.card ≤
      2*(∑ i ∈ I, (x i:ℝ))+B) :
    (I.card:ℝ)*((Nat.log 4 N:ℝ)/4+1+j+1) ≤ 2*(∑ i ∈ I, late x N i)+B := by
  let s := Real.sqrt 2
  let k : ℝ := Nat.log 4 N
  have a : (∑ i ∈ I, (x i:ℝ)) ≤ ∑ i ∈ I, (late x N i + s*i + k/8) := by
    apply sum_le_sum
    intro i _
    have hm : (x i:ℝ)-s*i-k/8 ≤ late x N i := le_max_right _ _
    linarith
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at a
  have hs : 7/5<s := sqrt_bounds_Q.1
  have hp := mul_le_mul_of_nonneg_left (upper_indices n I hi) (show 0≤s by linarith)
  have he : (n:ℝ)+j=(d:ℝ)+I.card := by exact_mod_cast eq
  have hj : (j:ℝ)*I.card ≤ 2*s*j*I.card := by
    have h : 0 ≤ (j:ℝ)*I.card := by positivity
    linarith only [h,mul_le_mul_of_nonneg_right hs.le h]
  change s*I.card^2+(2*s*d+(k/2+2))*I.card ≤ _ at cost
  change (I.card:ℝ)*(k/4+1+j+1) ≤ _
  linarith only [a,hp,congrArg (fun y => 2*s*y*I.card) he,hj,cost]

set_option maxHeartbeats 600000 in
lemma local_tail (h₀ : OMA.R_oeis_a286297_R1_H2_R1_H1_R1.H1) (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1)
    (x d : ℕ → ℕ) (hx : StrictMono x) (di : Function.Injective d)
    (hd : ∀ i, r (x i)=x i+d i)
    (listed : ∀ t, t ≤ r t → ∃ i, x i=t)
    (Q : ℕ → ℝ) (hQ : ∀ n, Q n=2*(∑ i ∈ range n, (d i:ℝ))+n-(n:ℝ)^2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, ∀ n < N, ∃ (G : Finset ℕ) (j m : ℕ → ℕ),
      Set.InjOn j ↑G ∧ Q n = 2*(∑ t ∈ G, (m t:ℝ)) ∧
      ∀ t ∈ G, m t ≠ 0 → j t < 2*N ∧
        (m t:ℝ)*((Nat.log 4 N:ℝ)/4+1+j t+1) ≤
          2*(tailSum x N n-tailSum x N (n-m t))+D*2^(Nat.log 4 N) := by
  obtain ⟨C,hc,lower⟩ := h₀
  obtain ⟨D,hD,cost⟩ := passing_cost r hr x hx.injective (2*C+3) (by positivity)
  refine ⟨D,hD,fun N n hn => ?_⟩
  let k := Nat.log 4 N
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
  have hg : (Nat.log 4 t:ℝ) ≤ (k:ℝ)+1 := by
    exact_mod_cast log_of_gap (n:=N) (show t<2*N by omega)
  have hlow : 2*Real.sqrt 2*t+((k:ℝ)/2+2) ≤ 2*(z:ℝ)+(2*C+3)+k := by
    linarith only [lower t z hz,hg]
  let J := Ico (n-m t) n
  have hc₀ : J.card=m t := by dsimp [J]; rw [Nat.card_Ico]; omega
  have hj₀ : J ⊆ range n := fun a ha => mem_range.mpr (mem_Ico.mp ha).2
  have hcost : Real.sqrt 2*J.card^2+(2*Real.sqrt 2*t+((k:ℝ)/2+2))*J.card ≤
      2*(∑ i ∈ J, (x i:ℝ))+D*2^k := by
    have hs := last_sum x hx n (I t) (filter_subset _ _)
    rw [hc₀]
    dsimp [J,m]
    linarith only [price (I t) hsub,hs,
      mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg (α:=ℝ) (I t).card)]
  have hw := last_price x N n t (j t) J hj₀ (by rwa [hc₀]) (D*2^k) hcost
  rw [hc₀] at hw
  have he : tailSum x N (n-m t)+(∑ i ∈ J, late x N i) = tailSum x N n :=
    sum_range_add_sum_Ico _ (Nat.sub_le n (m t))
  change _ ≤ _ + D*2^k
  linarith only [hw,he]

end Tri286.Ranks
