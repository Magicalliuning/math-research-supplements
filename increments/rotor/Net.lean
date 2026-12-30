import Variation
import Trajectory

/-!
A two-time estimate for the full south-first trajectory.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorDual
open Finset RotorCycles OMA.S_oeis_a402155

variable {R : ℤ} {i j : ℕ}

def correction (i j : ℕ) (e : Edge) :=
  flow j e - flow i e - baseCurrent ((j:ℤ)-i) e

def stream (R : ℤ) (i j : ℕ) := sheet R (correction i j)

theorem divergence_shift (n : ℕ) (x y : ℤ) (hy : 0 ≤ y) :
    flow n (false,x+1,y) - flow n (false,x,y)
      + flow n (true,x,y) - flow n (true,x,y+1) = baseCurrent n (true,x,y) := by
  have eq := divergence n (x+1) (y+1) (by omega)
  simp only [add_sub_cancel_right] at eq
  rw [eq]
  unfold injection baseCurrent direct
  simp [show x+1=0 ↔ x = -1 by omega]

lemma top_flow (b : Fits R i) (x : ℤ) : flow i (true,x,R) = 0 := by
  have z (v : Pt) (h : R ≤ v.2) : U i v = 0 := by
    by_contra ne
    exact (b.2 v ne).2.2.2.not_ge h
  rw [flow,southJ,z _ (by simp),z _ le_rfl]
  decide

lemma side_flow (b : Fits R i) (x y : ℤ) (h : x = -R ∨ x = R) :
    flow i (false,x,y) = 0 := by
  have z (v : Pt) (a : v.1 ≤ 1-R ∨ R ≤ v.1) : U i v = 0 := by
    by_contra ne
    have := b.2 v ne
    omega
  rw [flow,eastJ,z _ (by simp only; omega),z _ (by simp only; omega)]
  decide

lemma close (bi : Fits R i) (bj : Fits R j) : Closed R (correction i j) := by
  have hR := bi.1
  constructor
  · intro x y hy
    have z (k x : ℤ) : baseCurrent k (false,x,y) = 0 := rfl
    have z' (k : ℤ) : baseCurrent k (true,x,y+1) = 0 := by
      simp [baseCurrent,direct,show y+1 ≠ 0 by omega]
    have linear : baseCurrent ((j:ℤ)-i) (true,x,y) =
        baseCurrent j (true,x,y) - baseCurrent i (true,x,y) := by
      unfold baseCurrent; split <;> ring
    simp only [correction,z,z',linear]
    linarith only [divergence_shift j x y hy,divergence_shift i x y hy]
  · constructor
    · intro x
      simp [correction,top_flow bi,top_flow bj,baseCurrent,direct,show R ≠ 0 by omega]
    · intro x y h
      simp [correction,side_flow bi _ _ h,side_flow bj _ _ h,baseCurrent,direct]

theorem connect (bi : Fits R i) (bj : Fits R j) :
    Connects R (flow i) (flow j) ((j:ℤ)-i) (stream R i j) :=
  ⟨vanish_sheet (close bi bj),integrating (close bi bj)⟩

theorem direct_flow (i : ℕ) : flow i direct = (c i 0:ℤ) := by
  simpa [direct] using floor_flow i 0

theorem two_time (bi : Fits R i) (bj : Fits R j) {r s : Pt}
    (hr : r ∈ faces R) (hs : s ∈ faces R) :
    2*((j:ℤ)-i)*c j 0 - ((j:ℤ)-i)^2 + 2*stream R i j r + excess R (stream R i j)
      ≤ energy R (flow j) - energy R (flow i) ∧
    energy R (flow j) - energy R (flow i)
      ≤ 2*((j:ℤ)-i)*c i 0 + ((j:ℤ)-i)^2 + 2*stream R i j s - excess R (stream R i j) := by
  have v := variation (show 1 ≤ R from le_trans (by decide) bi.1)
    (fits_support bi) (fits_support bj) (ordered i R) (ordered j R) (connect bi bj) hr hs
  rw [← direct_flow,← direct_flow]
  exact v

theorem oscillation (bi : Fits R i) (bj : Fits R j) {r s : Pt}
    (hr : r ∈ faces R) (hs : s ∈ faces R) :
    stream R i j r - stream R i j s + excess R (stream R i j) ≤
      ((j:ℤ)-i) * ((j:ℤ)-i-((c j 0:ℤ)-c i 0)) := by
  obtain ⟨u,v⟩ := two_time bi bj hr hs
  linarith only [u,v]

theorem landing_step (n : ℕ) (x : ℤ) :
    (c (n+1) x:ℤ) - c n x = if a (n+1)=x then 1 else 0 := by
  have u : c (n+1) x = c n x + if a (n+1)=x then 1 else 0 := by
    simp only [c,card_filter]
    rw [sum_Icc_succ_top (by omega)]
  rw [u]
  split <;> simp

theorem floor_change (bi : Fits R i) (bj : Fits R (i+1)) (x : ℤ)
    (hl : -R ≤ x) (hr : x < R) :
    stream R i (i+1) (x+1,0) - stream R i (i+1) (x,0) =
      (if a (i+1)=x+1 then (1:ℤ) else 0) - if x+1=0 then 1 else 0 := by
  have m : (true,x,(0:ℤ)) ∈ edges R := by
    have := bi.1
    simp [edges,hedges,vedges]
    omega
  have z (n : ℕ) : flow n (true,x,0) = (c n (x+1):ℤ) := by
    simpa using floor_flow n (x+1)
  have eq := (connect bi bj).2 _ m
  rw [z,z,landing_step] at eq
  change stream R i (i+1) (x+1,0) - stream R i (i+1) (x,0) = _ at eq
  rw [eq]
  simp [baseCurrent,direct,show x+1=0 ↔ x=-1 by omega]

end RotorDual
end
#print axioms RotorDual.oscillation
#print axioms RotorDual.floor_change
