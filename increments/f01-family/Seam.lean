import Family

/-!
A single snapshot per region, plus finite checks on directed interfaces.
The periods need not divide each other. All tests read the unmodified orbit.
-/
namespace F01.Seam
open OMA.S_oeis_a284024 (cell)
open OMA.R_oeis_a284024_R2 (H3)

lemma multiples (f : ℕ → Bool) (q t : ℕ) (m : ℕ)
    (h : ∀ k, t ≤ k → k+q ≤ t+q*m → f (k+q) = f k) :
    f (t+q*m) = f t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    rw [h (t+q*m) (by omega) (by rw [Nat.mul_succ]; omega)]
    exact ih (fun k lo hi => h k lo (by rw [Nat.mul_succ]; omega))

/-- To feed a consumer of lag p from a producer of lag q, only the
initial strip and at most one cycle of q have to be examined. -/
lemma transfer (f : ℕ → Bool) (a b p q : ℕ) (hq : 0 < q)
    (t : ℕ) (ha : a ≤ t)
    (prev : ∀ k, b ≤ k → k+q ≤ t+p → f (k+q) = f k)
    (test : ∀ k, a ≤ k → k ≤ t → k < max a b + q →
      (k < b ∨ ¬ q ∣ p) → f (k+p) = f k) :
    f (t+p) = f t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases easy : b ≤ t ∧ q ∣ p
    · obtain ⟨hb,m,rfl⟩ := easy
      exact multiples f q t m (fun k lo => prev k (by omega))
    by_cases first : t < max a b + q
    · apply test t ha le_rfl first
      by_cases ht : t < b
      · exact .inl ht
      · exact .inr (fun h => easy ⟨by omega,h⟩)
    have h := ih (t-q) (by omega) (by omega)
      (fun k lo hi => prev k lo (by omega)) (fun k lo hi => test k lo (by omega))
    have e := prev (t-q+p) (by omega) (by omega)
    have g := prev (t-q) (by omega) (by omega)
    rw [show t-q+p+q=t+p by omega] at e
    rw [show t-q+q=t by omega] at g
    exact e.trans (h.trans g.symm)

abbrev Site := ℤ × ℤ

def C (t : ℕ) (x : Site) := cell 782 t x.1 x.2

def radius (x : Site) := x.1.natAbs + x.2.natAbs

def Near (x y : Site) :=
  y = (x.1+1,x.2) ∨ y = (x.1-1,x.2) ∨ y = (x.1,x.2+1) ∨ y = (x.1,x.2-1)

lemma move (x y : Site) (h : Near x y) : radius y ≤ radius x + 1 := by
  rcases h with rfl|rfl|rfl|rfl <;> simp only [radius] <;> omega

lemma step (u v : ℕ) (x : Site) (self : C u x = C v x)
    (near : ∀ y, Near x y → C u y = C v y) : C (u+1) x = C (v+1) x := by
  have e := near _ (.inl rfl)
  have w := near _ (.inr (.inl rfl))
  have n := near _ (.inr (.inr (.inl rfl)))
  have s := near _ (.inr (.inr (.inr rfl)))
  simp only [C] at self e w n s ⊢
  simp only [cell, self, e, w, n, s]

def Snapshot (a p : Site → ℕ) (D : ℕ) : Prop :=
  ∀ x, a x + p x + radius x ≤ D → C (a x+p x) x = C (a x) x

/-- The first site's lag is the requested lag. The second site supplies the bit.
No edge inside a region of constant start and period is tested. -/
def Seams (a p : Site → ℕ) (D : ℕ) : Prop :=
  ∀ x y, Near x y → ∀ t, a x ≤ t → t+p x+radius y ≤ D →
    t < max (a x) (a y) + p y → (t < a y ∨ ¬ p y ∣ p x) →
    C (t+p x) y = C t y

theorem close (a p : Site → ℕ) (positive : ∀ x, 0 < p x)
    (D : ℕ) (start : Snapshot a p D) (join : Seams a p D) :
    ∀ n x, n+radius x ≤ D → ∀ t, a x ≤ t → t+p x = n → C n x = C t x := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x bound t lo later
    by_cases base : t = a x
    · subst t n
      exact start x bound
    cases t with
    | zero => omega
    | succ t =>
      have prev := ih (t+p x) (by omega) x (by omega) t (by omega) rfl
      rw [show n = (t+p x)+1 by omega]
      apply step _ _ x prev
      intro y hy
      have r := move x y hy
      apply transfer (fun k => C k y) (a x) (a y) (p x) (p y) (positive y) t (by omega)
      · intro k low hi
        exact ih (k+p y) (by omega) y (by omega) k low rfl
      · intro k low hi
        exact join x y hy k low (by omega)

def core : Site := (1,0)

/-- A miss at time T forces a failed snapshot or a failed directed seam at a
space-time point (s,x) satisfying s + |x|₁ ≤ T+1. -/
theorem sample (a p : Site → ℕ) (positive : ∀ x, 0 < p x)
    (seed : 22 ≤ a core) (last : a core+p core ≤ 2047) (phase4 : 4 ∣ p core)
    (k : ℕ) (start : Snapshot a p (2045+8*k+1)) (join : Seams a p (2045+8*k+1)) :
    cell 782 (2045+8*k) 1 0 = true := by
  have claim : ∀ t, a core ≤ t → t ≤ 2045+8*k → t%4 = 1 → C t core = true := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro lo hi ht
      by_cases initial : t < a core+p core
      · change cell 782 t 1 0 = true
        rw [seeded t (by omega) (by omega)]
        simp [phase,ht]
      have q := positive core
      rw [close a p positive _ start join t core
        (by change t+1 ≤ _; omega) (t-p core) (by omega) (by omega)]
      exact ih _ (by omega) (by omega) (by omega) (by omega)
  have split : 2045+8*k < a core ∨ a core ≤ 2045+8*k := lt_or_ge _ _
  rcases split with small|big
  · rw [seeded _ (by omega) (by omega)]
    simp [phase,show (2045+8*k)%4=1 by omega]
  exact claim _ big le_rfl (by omega)

theorem sufficient (a p : Site → ℕ) (positive : ∀ x, 0 < p x)
    (seed : 22 ≤ a core) (last : a core+p core ≤ 2047) (phase4 : 4 ∣ p core)
    (start : ∀ D, Snapshot a p D) (join : ∀ D, Seams a p D) : H3 :=
  fun k => sample a p positive seed last phase4 k (start _) (join _)

end F01.Seam
#print axioms F01.Seam.transfer
#print axioms F01.Seam.close
#print axioms F01.Seam.sample
#print axioms F01.Seam.sufficient
