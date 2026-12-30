import Cascade
import Mathlib.Tactic.IntervalCases
namespace Block
open Shadow Lens
noncomputable section

structure Books : Prop where
  r0 : HasBook 0 (-1250) 1 13
  r1 : HasBook 1 (-990) 2 13
  l2 : HasBook 2 (-750) 1 2
  r2 : HasBook 2 (-750) 3 13
  l3 : HasBook 3 (-590) 1 3
  r3 : HasBook 3 (-590) 4 13
  l4 : HasBook 4 (-425) 1 4
  r4 : HasBook 4 (-425) 5 13
  l5 : HasBook 5 (-250) 1 5
  r5 : HasBook 5 (-250) 6 13
  l6 : HasBook 6 (-80) 1 6
  r6 : HasBook 6 (-80) 7 13

def tilt (k : ℕ) := (plan k).slope

variable {k n j : ℕ} {X : ℝ} {p : ℕ → P}

theorem schedule (b : Books) (hk : k ≤ 6) (l : 0<j) (u : j<14)
    (miss : k=1 → j≠1) : ∃ lo hi, lo≤j ∧ j≤hi ∧ HasBook k (tilt k) lo hi := by
  interval_cases k
  · exact ⟨1,13,l,by omega,b.r0⟩
  · exact ⟨2,13,by specialize miss rfl;omega,by omega,b.r1⟩
  · by_cases h : j≤2
    · exact ⟨1,2,l,h,b.l2⟩
    exact ⟨3,13,by omega,by omega,b.r2⟩
  · by_cases h : j≤3
    · exact ⟨1,3,l,h,b.l3⟩
    exact ⟨4,13,by omega,by omega,b.r3⟩
  · by_cases h : j≤4
    · exact ⟨1,4,l,h,b.l4⟩
    exact ⟨5,13,by omega,by omega,b.r4⟩
  · by_cases h : j≤5
    · exact ⟨1,5,l,h,b.l5⟩
    exact ⟨6,13,by omega,by omega,b.r5⟩
  · by_cases h : j≤6
    · exact ⟨1,6,l,h,b.l6⟩
    exact ⟨7,13,by omega,by omega,b.r6⟩

theorem missFirst (start : p 0=rootV) (h : feasible p 1 n X)
    (l : 0<n) (e : X=linear (tilt 1) (p 1)) : False := by
  have w := (h 0 l).left (by decide)
  have low := (h 0 l).lower
  rw [start] at w
  rw [e] at low
  simp only [rootV,zero_mul,neg_one_mul,add_zero,Nat.zero_add] at w
  change 1/3 ≤ (p 1).x + (↑(-990:ℤ):ℝ)/1000*(p 1).y at low
  push_cast at low
  nlinarith only [w,low,sq_nonneg (p 1).x,sq_nonneg ((p 1).y+99/200)]

def pad (p : ℕ → P) (n i : ℕ) := if i≤n then p i else rootV

theorem padded (hk : k<n) (last : p n=rootV) (ok : feasible p k n X) :
    feasible (pad p n) k 14 X := by
  intro i _
  by_cases t : i<n
  · simpa only [pad,if_pos t.le,if_pos (show i+1≤n by omega)] using ok i t
  have r : pad p n i=rootV := by
    unfold pad;split
    · rw [show i=n by omega,last]
    rfl
  have s : pad p n (i+1)=rootV := if_neg (by omega)
  rw [r,s]
  have m := ok 0 (by omega)
  constructor <;> norm_num [rootV] <;> first | exact m.lower | exact m.upper

theorem padSum (z : ℤ) (small : n≤14) (last : p n=rootV) :
    (∑ i ∈ Finset.range 14, charge (pad p n) z X i) =
    ∑ i ∈ Finset.range n, charge p z X i := by
  rw [show 14=n+(14-n) by omega,Finset.sum_range_add]
  have e : (∑ i ∈ Finset.range (14-n), charge (pad p n) z X (n+i))=0 := by
    apply Finset.sum_eq_zero
    intro i _
    have l (m : ℕ) (h : n≤m) : pad p n m=rootV := by
      unfold pad;split
      · rw [show m=n by omega,last]
      rfl
    simp [charge,l _ (show n≤n+i by omega),l _ (show n≤n+i+1 by omega),Shadow.turn,mul_comm]
  rw [e,add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have t := Finset.mem_range.mp hi
  simp only [charge,pad,if_pos t.le,if_pos (show i+1≤n by omega)]

theorem eliminate (b : Books) (small : n≤14) (hk : k<n) (short : k≤6)
    (start : p 0=rootV) (last : p n=rootV) (ok : feasible p k n X)
    (l : 0<j) (u : j<n) (e : X=linear (tilt k) (p j))
    (good : 0≤∑ i ∈ Finset.range n, charge p (tilt k) X i) : False := by
  have miss : k=1 → j≠1 := by
    rintro rfl rfl
    exact missFirst start ok (by omega) e
  obtain ⟨lo,hi,hl,hh,w⟩ := schedule b short l (by omega : j<14) miss
  apply cascade w (pad p n) _ _ hl hh l (by omega) _ (padded hk last ok)
  · rwa [padSum _ small last]
  · simp [pad,start]
  · simp only [pad];split
    · exact (show n=14 by omega) ▸ last
    rfl
  · simpa [pad,u.le] using e

end
end Block
