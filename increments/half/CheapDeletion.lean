import Chunks
import Mathlib.Algebra.Order.Archimedean.Basic

/-! A maximal disjoint packing of high-degree independent sets contains
a group with arbitrarily low probability of destroying a successful
percolation state. -/
namespace OMA.S_half_connected_spanning_subgraphs.Dom
open Finset SimpleGraph Cuts Retain Decompose FairStates
open scoped Classical
variable {n d k L r : ℕ} {G : SimpleGraph (Fin n)} {B : Family n} {ε : ℝ}

theorem sum_risk (hp : Packed G d k B) (hL : 0<L) (hd : cutoff L ≤ d)
    (hrem : LocalBound G (univ \ pile B) r) (hr : 0<r) :
    (L:ℝ)*(∑ J ∈ B, pr G (risk J)) ≤
      9*(B.card:ℝ)*k + 2*L*2^(8*r) := by
  have hh (v : Fin n) (hv : v∈pile B) : cutoff L ≤ G.degree v := by
    obtain ⟨J,hj,hv⟩ := mem_biUnion.mp hv
    exact hd.trans ((hp.good J hj).2.2 _ hv).le
  have hw := mean_risk G hL hp.dis (fun J hj => belongs J hj)
  have hl := mean_low G hh
  have hc := mean_cuts hrem hr
  rw [pile_big hp,Nat.cast_mul] at hw hl
  linarith only [hw,hl,mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*(L:ℝ) by positivity)]

theorem select_group (hp : Packed G d k B) (hL : 0<L) (hd : cutoff L ≤ d)
    (hrem : LocalBound G (univ \ pile B) r) (hr : 0<r)
    (he : 9*(k:ℝ)+1 < L*ε) (hb : 2*L*2^(8*r)<B.card) :
    ∃ J ∈ B, pr G (risk J) < ε := by
  by_contra! hn
  have h₁ := card_nsmul_le_sum B (fun J => pr G (risk J)) ε hn
  rw [nsmul_eq_mul] at h₁
  have h₂ := sum_risk hp hL hd hrem hr
  have h₃ : 2*(L:ℝ)*2^(8*r) < (B.card:ℝ) := by exact_mod_cast hb
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg L),
    mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg B.card),h₂,h₃]

lemma small_risk (hg : IsHalfConnected G) (hn : 2≤n)
    (hL : 0<L) (hd : cutoff L ≤ d) (hk : 0<k)
    (he : 9*(k:ℝ)+1 < L*ε) (hrem : r=k+2*2^d)
    (hi : ∃ J, Stable G J ∧ 2*L*2^(8*r)*k+r < J.card) :
    ∃ J, Good G d k J ∧ pr G (risk J) < ε := by
  obtain ⟨B,hB,hc⟩ := remainder hn hg hk d
  rw [← hrem] at hc
  have hr : 0<r := by omega
  have hb : 2*L*2^(8*r)<B.card := by
    by_contra! hh
    have hm := (limit_union (k:=k) hc).resolve_right (not_not.mpr (pile_big hB))
    obtain ⟨J,hj,hcard⟩ := hi
    have hv := hm J hj
    have := Nat.mul_le_mul_right k hh
    omega
  obtain ⟨J,hj,hq⟩ := select_group hB hL hd hc hr he hb
  exact ⟨J,hB.good J hj,hq⟩

theorem cheap (h : {n : ℕ | ∃ G : SimpleGraph (Fin n), IsHalfConnected G}.Infinite)
    (hk : 0<k) (d : ℕ) (hε : 0<ε) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (J : Finset (Fin n)), k<n ∧
      IsHalfConnected G ∧ Good G d k J ∧ pr G (risk J) < ε := by
  obtain ⟨L,hL⟩ := exists_nat_gt ((9*(k:ℝ)+1)/ε)
  have he := (div_lt_iff₀ hε).mp hL
  have hl : 0<L := by
    by_contra! hn
    rw [show L=0 by omega,Nat.cast_zero,zero_mul] at he
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  let D := cutoff L+d
  let r := k+2*2^D
  let B := 2*L*2^(8*r)*k+r
  obtain ⟨n,G,I,hg,hi,hcard⟩ := unbounded_stable_iff.mp h (B+k+1)
  have hn := card_le_univ I
  rw [Fintype.card_fin] at hn
  obtain ⟨J,hj,hq⟩ := small_risk (d:=D) (r:=r) hg (by omega) hl (Nat.le_add_right _ _) hk he
    rfl ⟨I,hi,lt_of_le_of_lt (show B ≤ B+k+1 by omega) hcard⟩
  exact ⟨n,G,J,by omega,hg,⟨hj.1,hj.2.1,fun x hx =>
    lt_of_le_of_lt (Nat.le_add_left _ _) (hj.2.2 x hx)⟩,hq⟩

lemma risk_down {I J : Finset (Fin n)} (hs : Stable G I) (hj : J ⊆ I) :
    pr G (risk J) ≤ pr G (risk I) := by
  apply pr_mono
  intro F hf hh
  have hi : Stable F I := fun _ hx _ hy he => hs _ hx _ hy (hf he)
  exact ⟨hh.1,fun hc => hh.2 (joined_down hh.1 hi hc hj)⟩

theorem uniform_risk_iff :
    {n : ℕ | ∃ G : SimpleGraph (Fin n), IsHalfConnected G}.Infinite ↔
    ∀ k d : ℕ, 0 < k → ∀ ε : ℝ, 0<ε →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (I : Finset (Fin n)), k<n ∧
      IsHalfConnected G ∧ Good G d k I ∧ ∀ J ⊆ I, pr G (risk J) < ε := by
  constructor
  · intro h k d hk ε he
    obtain ⟨n,G,I,hn,hg,hi,hq⟩ := cheap h hk d he
    exact ⟨n,G,I,hn,hg,hi,fun J hj => (risk_down hi.1 hj).trans_lt hq⟩
  intro h hf
  obtain ⟨b,hb⟩ := hf.bddAbove
  obtain ⟨n,G,_,hn,hg,_⟩ := h (b+1) 0 (by omega) 1 (by norm_num)
  have := hb (show n ∈ {m | ∃ F : SimpleGraph (Fin m), IsHalfConnected F} from ⟨G,hg⟩)
  omega

#check uniform_risk_iff
#print axioms sum_risk
#print axioms cheap
#print axioms uniform_risk_iff
end OMA.S_half_connected_spanning_subgraphs.Dom
