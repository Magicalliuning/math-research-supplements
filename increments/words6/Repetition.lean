import Alignment
import Blowup
import Mathlib.Algebra.Order.Ring.Int

/-! Periodic extension for arbitrary positive multiplicity. -/

namespace Words6.EvenSide

variable {k B : ℕ} {p : ℤ} {x y : Track}

def Regular (k : ℕ) (p : ℤ) (x : Track) : Prop :=
  ∀ i j : ℤ, x (i+j*k) = x i + j*p

def phase (hk : 0 < k) (t : ℤ) : Fin k :=
  ⟨(t%k).toNat, by have := Int.emod_lt_of_pos t (show (0 : ℤ) < k by omega); omega⟩

theorem phase_split (hk : 0 < k) (t : ℤ) :
    (↑(phase hk t).val : ℤ) + t/k * k = t := by
  change (↑(t % k).toNat : ℤ) + _ = _
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_add_ediv_mul]

theorem Regular.move (h : Regular k p x) (s : ℤ) : Regular k p (sh x s) := by
  intro i j
  unfold sh
  rw [show i+j*k+s=i+s+j*k by omega,h]

theorem Regular.reduce (h : Regular k p x) (hk : 0 < k) (t : ℤ) :
    x t = x (phase hk t).val + t/k*p := by
  rw [← h,phase_split hk]

theorem Regular.cmp (a : Regular k p x) (b : Regular k p y)
    (hk : 0 < k) (t : ℤ) :
    x t < y t ↔ x (phase hk t).val < y (phase hk t).val := by
  rw [a.reduce hk t,b.reduce hk t]
  omega

def repeatCol (k B : ℕ) (x : Col) : Track :=
  fun t => (x ((t%k).toNat) : ℤ) + t/k*B

variable {a b : Col}

theorem regular (hk : 0 < k) (B : ℕ) (a : Col) : Regular k B (repeatCol k B a) := by
  intro i j
  unfold repeatCol
  rw [Int.add_mul_emod_self_right,Int.add_mul_ediv_right _ _ (by omega : (k:ℤ) ≠ 0),
    Int.add_mul, Int.add_assoc]

theorem at_val (B : ℕ) (a : Col) (i : Fin k) : repeatCol k B a i.val = a i.val := by
  have lt : (i.val : ℤ) < k := by omega
  unfold repeatCol
  rw [Int.emod_eq_of_lt (by omega) lt, Int.ediv_eq_zero_of_lt (by omega) lt]
  simp

theorem next_val (B : ℕ) (a : Col) (i : Fin k) (hi : i.val+1 < k) :
    repeatCol k B a (i.val+1) = a (i.val+1) := by
  simpa using at_val B a (⟨i.val+1,hi⟩ : Fin k)

theorem end_val (hk : 0 < k) (B : ℕ) (a : Col) :
    repeatCol k B a k = (a 0 : ℤ) + B := by
  simp [repeatCol,Int.ediv_self (show (k:ℤ) ≠ 0 by omega)]

theorem across (hk : 0 < k) (ha : Runs k B a) {i j : ℤ} (lt : i/k < j/k) :
    repeatCol k B a i < repeatCol k B b j := by
  have le := Int.mul_le_mul_of_nonneg_right (show i/k+1 ≤ j/k by omega) (Int.natCast_nonneg B)
  rw [Int.add_mul,Int.one_mul] at le
  have hi : a ((i%k).toNat) < B := (ha (phase hk i)).1
  unfold repeatCol
  omega

theorem increasing (hk : 0 < k) (ha : Runs k B a) : StrictMono (repeatCol k B a) := by
  intro i j h
  by_cases d : i/k < j/k
  · exact across hk ha d
  have eq : i/k = j/k := le_antisymm (Int.ediv_le_ediv (by omega) h.le) (le_of_not_gt d)
  have hi := phase_split hk i
  have hj := phase_split hk j
  rw [eq] at hi
  have lt : (phase hk i).val < (phase hk j).val := by omega
  have l : a ((i%k).toNat) < a ((j%k).toNat) := ha.strict lt (phase hk j).isLt
  unfold repeatCol
  rw [eq]
  omega

theorem separate (hk : 0 < k) (ha : Runs k B a) (hb : Runs k B b) (h : Apart k a b)
    (i j : ℤ) : repeatCol k B a i ≠ repeatCol k B b j := by
  rcases lt_trichotomy (i/k) (j/k) with g | g | g
  · exact ne_of_lt (across hk ha g)
  · have e : a ((i%k).toNat) ≠ b ((j%k).toNat) := h (phase hk i) (phase hk j)
    unfold repeatCol
    rw [g]
    omega
  exact ne_of_gt (across hk hb g)

def Leads (x y : Track) : Prop := ∀ t, x t < y t ∧ y t < x (t+1)

theorem leads (hk : 0 < k) (hb : Runs k B b) :
    Leads (repeatCol k B a) (repeatCol k B b) ↔ Starts k a b := by
  constructor
  · intro h i
    obtain ⟨f,g⟩ := h i.val
    rw [at_val,at_val] at f
    refine ⟨by omega,fun hi => ?_⟩
    rw [at_val,next_val _ _ _ hi] at g
    omega
  · intro h t
    have f := (regular hk B a).cmp (regular hk B b) hk t
    have g := (regular hk B b).cmp ((regular hk B a).move 1) hk t
    rw [at_val,at_val] at f
    simp only [sh,at_val] at g
    have l := h (phase hk t)
    refine ⟨f.mpr (by omega),g.mpr ?_⟩
    by_cases hi : (phase hk t).val+1 < k
    · rw [next_val _ _ _ hi]
      omega
    have hy := (hb (phase hk t)).1
    rw [show ((phase hk t).val:ℤ)+1=k by omega, end_val hk]
    omega

theorem alt_iff (hk : 0 < k) (ha : Runs k B a) (hb : Runs k B b) :
    Alt (repeatCol k B a) (repeatCol k B b) ↔ Alternates k a b := by
  unfold Alternates
  rw [← leads hk hb, ← leads hk ha]
  constructor
  · rintro ⟨u,h⟩
    have pos : (0:ℤ) < k := by omega
    have low : 0 ≤ u := by
      by_contra! e
      apply lt_asymm (h 0).2
      apply across hk ha
      rw [Int.zero_ediv]
      exact Int.ediv_neg_of_neg_of_pos (by omega) pos
    have high : u ≤ 1 := by
      by_contra! e
      apply lt_asymm (h (k-1)).1
      apply across hk hb
      rw [Int.ediv_eq_zero_of_lt (show 0 ≤ (k:ℤ)-1 by omega) (by omega)]
      have : (1:ℤ) ≤ ((k:ℤ)-1-1+u)/k := (Int.le_ediv_iff_mul_le pos).mpr (by omega)
      omega
    rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
    · right
      rw [sh_zero] at h
      intro t
      have g := (h (t+1)).1
      rw [show t+1-1=t by omega] at g
      exact ⟨(h t).2,g⟩
    · left
      exact fun t => by simpa only [sh,sub_add_cancel] using h t
  · rintro (h|h)
    · exact ⟨1,fun t => by simpa only [sh,sub_add_cancel] using h t⟩
    refine ⟨0,?_⟩
    rw [sh_zero]
    intro t
    exact ⟨by simpa only [sub_add_cancel] using (h (t-1)).2,(h t).1⟩

theorem raise_to {A D : Type} {E : A → D → Prop} {j : ℕ}
    (r : Rep E j) (pos : 0 < j) (le : j ≤ k) : Rep E k := by
  induction k,le using Nat.le_induction with
  | base => exact r
  | succ n h ih => exact ih.more (by omega)

#print axioms alt_iff
#print axioms increasing
#print axioms separate
#print axioms raise_to
end Words6.EvenSide
