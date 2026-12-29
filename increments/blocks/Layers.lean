import Positive

/-!
Layer scan for positive groups. Liuning Peng with OpenAI Codex, after
@Alex-Bouchet, Left to Solve parent note 3261366. The only external
mathematical premise is stated explicitly. It is a restricted version of
Chen, Fu, Wang and Zhou, Theorem 1.1, Taiwanese J. Math. 9 (2005).
https://doi.org/10.11650/twjm/1500407887
-/

open Finset
namespace PositiveBlocks

def row (l : ℕ) : Bag := ∑ i ∈ range l, ({i+1} : Bag)

def tri (l : ℕ) := (row l).sum

theorem tri_step (l : ℕ) : tri (l+1) = tri l + (l+1) := by
  simp [tri,row,sum_range_succ]

theorem tri_twice (l : ℕ) : 2*tri l = l*(l+1) := by
  induction l with
  | zero => simp [tri,row]
  | succ l ih => rw [tri_step]; nlinarith

theorem tri_le {l j : ℕ} (h : l ≤ j) : tri l ≤ tri j := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [tri_step]; omega

theorem tri_low (l : ℕ) : 2*l ≤ tri l + 1 := by
  have e := tri_twice l
  rcases l with _|l
  · omega
  · rcases l with _|l
    · omega
    · nlinarith

theorem tri_big {l c : ℕ} (hw : 2*l < c) (large : c+2 ≤ tri l) :
    5 ≤ l ∧ 3*l ≤ tri l := by
  have e := tri_twice l
  have h : 5 ≤ l := by
    by_contra! bad
    have := Nat.mul_le_mul_right l bad
    nlinarith
  exact ⟨h,by nlinarith⟩

def little (l x : ℕ) : ℕ := if 0 < x ∧ x < l then 1 else 0

/-- Single layer realization. Zero demands denote empty pieces and are ignored
in the count of positive small demands. The other q pieces have sum c. -/
def OneLayer : Prop :=
  ∀ l c a b d e q : ℕ, 1 ≤ l → 2*l < c →
    tri l = a+b+d+e+c*q →
    little l a + little l b + little l d + little l e ≤ 1 →
    ∃ A B D E X : Bag, A.sum = a ∧ B.sum = b ∧ D.sum = d ∧ E.sum = e ∧
      (a=0 → A=0) ∧ (b=0 → B=0) ∧ (d=0 → D=0) ∧ (e=0 → E=0) ∧
      Pack c X ∧ row l = A+B+D+E+X

def Ready (l a b : ℕ) : Prop :=
  little l a + little l b ≤ 1 ∧
    (b ≠ 0 → a+b ≤ tri l ∧
      (0 < little l a + little l b → a+b+l ≤ tri l))

def need (c v : ℕ) := if v = 0 then 0 else c-v

lemma one_ready (l a : ℕ) : Ready l a 0 := by
  simp only [Ready,little]; split_ifs <;> omega

/-- If a short end conflicts with a short beginning, one full bin can be
split with the end. This produces two requests for the next layer. -/
lemma repair {l j c r : ℕ} (lj : l ≤ j) (h : 2*j < c)
    (big : c+2 ≤ tri l) (pr : 0 < r) (rl : r < l) :
    ∃ d e : ℕ, d+e = c+r ∧ l ≤ d ∧ l ≤ e ∧ d < c ∧ e < c ∧
      Ready j (need c d) (need c e) := by
  have ge := tri_le lj
  have high := (tri_big h (by omega)).2
  by_cases fit : 2*j ≤ c-r
  · refine ⟨c-j,j+r,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [Ready,need,need,if_neg (by omega),if_neg (by omega)]
    have z1 : little j (c-(c-j)) = 0 := if_neg (by omega)
    have z2 : little j (c-(j+r)) = 0 := if_neg (by omega)
    rw [z1,z2]
    omega
  · refine ⟨l,c+r-l,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [Ready,need,need,if_neg (by omega),if_neg (by omega)]
    have z1 : little j (c-l) = 0 := if_neg (by omega)
    have z2 : little j (c-(c+r-l)) = 1 := if_pos (by omega)
    rw [z1,z2]
    omega

lemma conflict {l a b c q r : ℕ} (go : Ready l a b)
    (eq : tri l = a+b+r+c*q) (bad : 1 < little l a + little l b + little l r) :
    0 < q ∧ 0 < r ∧ r < l ∧ c+2 ≤ tri l := by
  have h := tri_low l
  obtain ⟨ready,room⟩ := go
  have ca : little l a + little l b = 1 := by unfold little at *; split_ifs at * <;> omega
  have cr : 0 < r ∧ r < l := by unfold little at *; split_ifs at * <;> omega
  have ab : 0 < a+b := by unfold little at ca; split_ifs at ca <;> omega
  have pq : 0 < q := by
    by_contra! bh
    rw [show q=0 by omega,mul_zero] at eq
    by_cases bz : b=0
    · subst b
      unfold little at ca
      split_ifs at ca <;> omega
    · have := (room bz).2 (by omega)
      omega
  have le : c ≤ c*q := by simpa using Nat.mul_le_mul_left c pq
  exact ⟨pq,cr.1,cr.2,by omega⟩

def Pending (c a : ℕ) (X : Bag) : Prop :=
  (a=0 ∧ X=0) ∨ (0 < a ∧ 0 < X.sum ∧ X.sum + a = c)

lemma Pending.close {c a : ℕ} {X A : Bag} (hp : Pending c a X)
    (ha : A.sum = a) (hz : a=0 → A=0) : Pack c (X+A) := by
  rcases hp with ⟨h,e⟩|⟨_,_,e⟩
  · rw [e,hz h,add_zero]; exact .empty
  · exact Pack.single (by rw [Multiset.sum_add,ha,e])

lemma Pending.start {c a : ℕ} {A : Bag} (ac : a < c)
    (ha : A.sum = a) (hz : a=0 → A=0) : Pending c (need c a) A := by
  unfold need
  split
  next h => exact Or.inl ⟨rfl,hz h⟩
  next => exact Or.inr ⟨by omega,by omega,by omega⟩

def rows : List ℕ → Bag
  | [] => 0
  | l :: ls => row l + rows ls

lemma divisible {c : ℕ} {A B T : Bag} (h : c ∣ A.sum) (eq : A = B+T) (hb : Pack c B) :
    c ∣ T.sum := by
  rw [eq,Multiset.sum_add] at h
  exact (Nat.dvd_add_iff_right hb.divides).mpr h
end PositiveBlocks
