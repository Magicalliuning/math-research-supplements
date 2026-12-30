import Period
import Finite

namespace Words6

def roll (B : ℕ) (x : Col) : Track :=
  fun k => (x ((k%3).toNat) : ℤ) + k/3 * B

variable {B : ℕ} {x y : Col}

theorem cycle_roll (B : ℕ) (x : Col) : Cycle B (roll B x) := by
  intro k j
  unfold roll
  rw [Int.add_mul_emod_self_right,Int.add_mul_ediv_right _ _ (by decide : (3:ℤ) ≠ 0),
    Int.add_mul,Int.add_assoc]

theorem roll_val (B : ℕ) (x : Col) (i : I3) : roll B x i.val = x i.val := by
  have m : ((i.val:ℤ)%3).toNat = i.val := by omega
  have d : (i.val:ℤ)/3 = 0 := by omega
  simp [roll,m,d]

theorem roll_step (B : ℕ) (x : Col) (i : I3) (h : i.val+1<3) :
    roll B x (i.val+1) = x (i.val+1) := by
  have a := roll_val B x ⟨i.val+1,h⟩
  simpa using a

theorem Runs.between (h : Runs 3 B x) (i j : I3) (ij : i.val < j.val) :
    x i.val < x j.val := by
  have a := (h 0).2 (by decide)
  have b := (h 1).2 (by decide)
  change x 0 < x 1 at a
  change x 1 < x 2 at b
  fin_cases i <;> fin_cases j <;> simp_all
  exact lt_trans a b

theorem roll_sep (a : Runs 3 B x) (i j : ℤ) (h : i/3 < j/3) :
    roll B x i < roll B y j := by
  have le := Int.mul_le_mul_of_nonneg_right (show i/3+1 ≤ j/3 by omega) (Int.natCast_nonneg B)
  rw [Int.add_mul,Int.one_mul] at le
  have hi : x ((i%3).toNat) < B := (a (ix i)).1
  unfold roll
  omega

theorem roll_mono (a : Runs 3 B x) : StrictMono (roll B x) := by
  intro i j h
  by_cases d : i/3 < j/3
  · exact roll_sep a i j d
  have v : (ix i).val < (ix j).val := by
    change (i%3).toNat < (j%3).toNat
    omega
  have lt : x ((i%3).toNat) < x ((j%3).toNat) := a.between _ _ v
  unfold roll
  rw [show i/3 = j/3 by omega]
  omega

theorem roll_apart (a : Runs 3 B x) (b : Runs 3 B y) (h : Apart 3 x y)
    (i j : ℤ) : roll B x i ≠ roll B y j := by
  rcases lt_trichotomy (i/3) (j/3) with g | g | g
  · exact ne_of_lt (roll_sep a i j g)
  · have e : x ((i%3).toNat) ≠ y ((j%3).toNat) := h (ix i) (ix j)
    unfold roll
    rw [g]
    omega
  exact ne_of_gt (roll_sep b j i g)

def Leads (x y : Track) := ∀ k, x k < y k ∧ y k < x (k+1)

theorem rolls_lead (b : Runs 3 B y) :
    Leads (roll B x) (roll B y) ↔ Starts 3 x y := by
  constructor
  · intro h i
    obtain ⟨p,q⟩ := h i.val
    rw [roll_val,roll_val] at p
    refine ⟨by omega,fun hi => ?_⟩
    rw [roll_val,roll_step _ _ _ hi] at q
    omega
  · intro h k
    have p := (cycle_roll B x).cmp (cycle_roll B y) k
    have q := (cycle_roll B y).cmp ((cycle_roll B x).move 1) k
    rw [roll_val,roll_val] at p
    simp only [sh,roll_val] at q
    have l := h (ix k)
    refine ⟨p.mpr (by omega),q.mpr ?_⟩
    by_cases hi : (ix k).val+1 < 3
    · rw [roll_step _ _ _ hi]
      omega
    have last : (ix k).val = 2 := by omega
    have hy := (b (ix k)).1
    have endpt : roll B x (2+1) = (x 0 : ℤ) + B := by
      change (x 0 : ℤ) + 1 * (B:ℤ) = _
      rw [Int.one_mul]
    rw [last] at hy ⊢
    change (y 2:ℤ) < roll B x (2+1)
    rw [endpt]
    omega

theorem roll_alt (a : Runs 3 B x) (b : Runs 3 B y) :
    Alt (roll B x) (roll B y) ↔ Alternates 3 x y := by
  unfold Alternates
  rw [← rolls_lead b,← rolls_lead a]
  constructor
  · rintro ⟨u,h⟩
    have h0 : 0 ≤ u := by
      by_contra! e
      exact lt_asymm (h 0).2 (roll_sep a (0+u) 0 (by omega))
    have h1 : u ≤ 1 := by
      by_contra! e
      exact lt_asymm (h 2).1 (roll_sep b 2 (2-1+u) (by omega))
    rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
    · right
      rw [sh_zero] at h
      intro k
      have g := (h (k+1)).1
      rw [show k+1-1=k by omega] at g
      exact ⟨(h k).2,g⟩
    · left
      exact fun k => by simpa only [sh,sub_add_cancel] using h k
  · rintro (h|h)
    · exact ⟨1,fun k => by simpa only [sh,sub_add_cancel] using h k⟩
    · refine ⟨0,?_⟩
      rw [sh_zero]
      intro k
      exact ⟨by simpa only [sub_add_cancel] using (h (k-1)).2,(h k).1⟩

theorem no_three : ¬ Rep edge 3 := by
  rintro ⟨B,X,Y,A,D,E⟩
  apply exclude_tracks (X := fun i => roll B (X i)) (Y := fun r => roll B (Y r))
    (p := B) (fun i => cycle_roll B (X i)) (fun r => cycle_roll B (Y r))
    (fun i => roll_mono (A.1 i))
  · exact fun i j h => roll_apart (A.1 i) (A.1 j) (A.2 i j h).1
  · exact fun i r => roll_apart (A.1 i) (D.1 r) (E i r).1
  · exact fun i j h l => (A.2 i j h).2 ((roll_alt (A.1 i) (A.1 j)).mp l)
  · exact fun i j h l => (D.2 i j h).2 ((roll_alt (D.1 i) (D.1 j)).mp l)
  exact fun i r => (E i r).2.trans (roll_alt (A.1 i) (D.1 r)).symm

#print axioms roll_alt
#print axioms no_three
end Words6
