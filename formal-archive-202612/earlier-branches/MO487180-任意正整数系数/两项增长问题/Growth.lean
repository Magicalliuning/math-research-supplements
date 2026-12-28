import Tied

/-! Selected lemmas for the extremal-cost and primitive-count note.
The hypotheses separate finite comparisons from analytic counting. -/
namespace FloorGrowth

open TiedFamilies

/-- Nondecreasing rows with disjoint minimizing sets at distinct probes
must have strictly increasing minimum levels. -/
theorem price_lower {m M : ℕ} {R : Type} (f : Fin m → R → ℕ) (x : Fin m → R)
    (win : ∀ i y, f i (x i) ≤ f i y)
    (cost : ∀ i, f i (x i) < M)
    (mono : ∀ y, Monotone fun i => f i y)
    (apart : ∀ i j, i < j → f i (x i) ≠ f i (x j)) :
    m ≤ M := by
  let g : Fin m → Fin M := fun i => ⟨f i (x i), cost i⟩
  have inc : StrictMono g := by
    intro i j hij
    change f i (x i) < f j (x j)
    have h := lt_of_le_of_ne (win i (x j)) (apart i j hij)
    exact lt_of_lt_of_le h (mono (x j) hij.le)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g inc.injective

/-- An integer gap of one suffices to dominate a smaller perturbation. -/
theorem gap {x y T p q : ℤ} (h : x < y) (ht : 0 < T) (hp : p - q < T) :
    T*x + p < T*y + q := by
  have hxy : x+1 ≤ y := by omega
  have hz := mul_le_mul_of_nonneg_left hxy ht.le
  rw [mul_add, mul_one] at hz
  omega

/-- Each strict win in the old system survives at some refined probe.
If all winners still have a mate on the full family, minimality follows.
Extra probes may occur in the refined system. -/
theorem refine_minimal {I J R : Type} (f : I → R → ℤ) (g : J → R → ℤ)
    (S : Finset R) (hm : Minimal f S)
    (refine : ∀ i, ∃ j, ∀ x ∈ S, ∀ y ∈ S, f i x < f i y → g j x < g j y)
    (mate : ∀ j, ∀ x ∈ S, ∃ y ∈ S, y ≠ x ∧ g j y ≤ g j x) : Minimal g S := by
  constructor
  · refine ⟨hm.1.1, ?_⟩
    rintro ⟨x, hx, j, hs⟩
    obtain ⟨y, hy, ne, le⟩ := mate j x hx
    exact (not_lt_of_ge le) (hs y hy ne)
  · intro T sub tied
    apply hm.2 T sub
    refine ⟨tied.1, ?_⟩
    rintro ⟨x, hx, i, hs⟩
    obtain ⟨j, hj⟩ := refine i
    exact tied.2 ⟨x, hx, j, fun y hy ne => hj x (sub hx) y (sub hy) (hs y hy ne)⟩

/-- Two repeated extrema, before and after reflection.
The first two entries have maximal length and the last two have
nonnegative length deficits c,d. -/
def Repeat (u v w c d : ℤ) : Prop :=
  (¬ (0 < u ∧ 0 < v ∧ 0 < w)) ∧
  (¬ (u < 0 ∧ u < v ∧ u < w)) ∧
  (¬ (v < 0 ∧ v < u ∧ v < w)) ∧
  (¬ (w < 0 ∧ w < u ∧ w < v)) ∧
  (¬ (u < 0 ∧ v-c < 0 ∧ w-d < 0)) ∧
  (¬ (0 < u ∧ v-c < u ∧ w-d < u)) ∧
  (¬ (0 < v-c ∧ u < v-c ∧ w-d < v-c)) ∧
  (¬ (0 < w-d ∧ u < w-d ∧ v-c < w-d))

theorem two_states {u v w c d : ℤ} (pos : 0 < u) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : Repeat u v w c d) :
    (v = 0 ∧ w = u+d) ∨ (v = u+c ∧ w = 0) := by
  unfold Repeat at h
  omega

theorem exterior {v w c d : ℤ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : Repeat 0 v w c d) : -d ≤ v-w ∧ v-w ≤ c := by
  unfold Repeat at h
  omega

/-- An interior jump repeated in the exterior is necessarily zero. -/
theorem no_switch {u v w v' w' a b a' b' c d : ℤ} (pos : 0 < u)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : Repeat u v w c d) (h' : Repeat u v' w' c d)
    (g : Repeat 0 a b c d) (g' : Repeat 0 a' b' c d)
    (jv : v'-v = a'-a) (jw : w'-w = b'-b) :
    v' = v ∧ w' = w := by
  have s := two_states pos hc hd h
  have t := two_states pos hc hd h'
  have p := exterior hc hd g
  have q := exterior hc hd g'
  clear h h' g g'
  omega

#print axioms price_lower
#print axioms gap
#print axioms refine_minimal
#print axioms two_states
#print axioms exterior
#print axioms no_switch
end FloorGrowth
