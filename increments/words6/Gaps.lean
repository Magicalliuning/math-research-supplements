import Paired

/-! The right letters have a first copy in reverse order of their second
copies. All other positions are selected by the two incidence bits of
one left pair. -/
namespace Words6.EvenSide.Construction
open scoped Classical

variable {R : Type} {k N : ℕ} (E : Port k → R → Prop) (lab : R → ℕ)

noncomputable def gap (r : R) (i : Fin k) : ℕ :=
  if E (true,i) r then (if E (false,i) r then 4 else 2)
  else if E (false,i) r then 6 else 0

noncomputable def levelR (r : R) (t : ℕ) : ℕ :=
  10*t + if h : t-1 < k then gap E r ⟨t-1,h⟩ else 0

noncomputable def raw (N : ℕ) (r : R) (t : ℕ) : ℕ :=
  stamp N (levelR E r t) (lab r)

noncomputable def locR (N : ℕ) (r : R) : Col := fun t =>
  if t = 0 then 17*N - raw E lab N r 1 else raw E lab N r t

theorem r_range (r : R) (t : ℕ) :
    10*t ≤ levelR E r t ∧ levelR E r t ≤ 10*t+6 := by
  unfold levelR gap
  split_ifs <;> omega

theorem r_active (r : R) (i : Fin k) :
    levelR E r (i.val+1) = 10*(i.val+1) + gap E r i := by
  simp [levelR,i.isLt]

theorem r_low (N : ℕ) (r : R) (t : ℕ) : (10*t)*N ≤ raw E lab N r t := by
  have h := Nat.mul_le_mul_right N (r_range E r t).1
  unfold raw stamp
  omega

theorem zero_low (N : ℕ) (r : R) : locR E lab N r 0 ≤ 7*N := by
  have h : 10*N ≤ raw E lab N r 1 := r_low E lab N r 1
  rw [show locR E lab N r 0 = 17*N - raw E lab N r 1 from if_pos rfl]
  omega

theorem zero_first (lt : ∀ r, lab r < N) (r s : R) (t : ℕ) (ht : 0 < t) :
    locR E lab N r 0 < locR E lab N s t := by
  have a := zero_low E lab N r
  have b := r_low E lab N s t
  have c := Nat.mul_le_mul_right N (show 10 ≤ 10*t by omega)
  have pos := lt r
  rw [show locR E lab N s t = raw E lab N s t from if_neg (by omega)]
  omega

theorem runsR (lt : ∀ r, lab r < N) (r : R) :
    Runs (k+1) (bound k N) (locR E lab N r) := by
  intro i
  constructor
  · have top : levelR E r i.val < 10*k+14 := by have := r_range E r i.val; omega
    by_cases z : i.val = 0
    · rw [z]
      have pos := lt r
      have b := zero_low E lab N r
      have c := Nat.mul_le_mul_right N (show 14 ≤ 10*k+14 by omega)
      unfold bound
      omega
    rw [show locR E lab N r i.val = raw E lab N r i.val from if_neg z]
    exact under (lt r) top
  · intro hi
    by_cases z : i.val = 0
    · rw [z]; exact zero_first E lab lt r r 1 (by decide)
    simp only [locR,z,Nat.succ_ne_zero,↓reduceIte,raw]
    apply before (lt r)
    have := r_range E r i.val
    have := r_range E r (i.val+1)
    omega

theorem raw_cap (lt : ∀ r, lab r < N) (r : R) : raw E lab N r 1 < 17*N :=
  under (lt r) (by have := r_range E r 1; omega)

theorem raw_diff (lt : ∀ r, lab r < N) (inj : Function.Injective lab)
    {r s : R} (ne : r ≠ s) (i j : ℕ) : raw E lab N r i ≠ raw E lab N s j :=
  fun e => ne (inj (stamp_inj (lt r) (lt s) e).2)

theorem right_apart (lt : ∀ r, lab r < N) (inj : Function.Injective lab)
    {r s : R} (ne : r ≠ s) : Apart (k+1) (locR E lab N r) (locR E lab N s) := by
  intro i j
  by_cases a : i.val = 0
  · rw [a]
    by_cases b : j.val = 0
    · rw [b]
      have := raw_cap E lab lt r
      have := raw_cap E lab lt s
      have := raw_diff E lab lt inj ne 1 1
      simp only [locR,↓reduceIte]
      omega
    exact ne_of_lt (zero_first E lab lt r s _ (by omega))
  by_cases b : j.val = 0
  · rw [b]; exact ne_of_gt (zero_first E lab lt s r _ (by omega))
  simp only [locR,a,b,↓reduceIte]
  exact raw_diff E lab lt inj ne _ _

theorem not_first (hk : 2 ≤ k) (lt : ∀ r, lab r < N) (r s : R) :
    ¬ Starts (k+1) (locR E lab N r) (locR E lab N s) := by
  intro h
  have e : 17*N - raw E lab N r 1 < 17*N - raw E lab N s 1 :=
    (h ⟨0,by omega⟩).1
  have d : raw E lab N r 1 < raw E lab N s 1 := (h ⟨1,by omega⟩).1
  have := raw_cap E lab lt s
  omega

theorem independentR (hk : 2 ≤ k) (lt : ∀ r, lab r < N) (inj : Function.Injective lab) :
    Independent (k+1) (bound k N) (locR E lab N) :=
  ⟨runsR E lab lt,fun _ _ ne => ⟨right_apart E lab lt inj ne,
    fun h => h.elim (not_first E lab hk lt _ _) (not_first E lab hk lt _ _)⟩⟩

#print axioms independentR
end Words6.EvenSide.Construction
