import Single

/-!
The actual extremal stream and a simultaneous integer response estimate.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
This extends the free-sink variational principle of Ho2ru (Left to Solve
note 2743439) with a canonical choice and a response to arbitrary edge data.
-/
noncomputable section
namespace RotorDual
open Finset Compass OMA.S_oeis_a402155

variable {R : ℤ} {n : ℕ} {z : Pt → ℤ} {w : Edge → ℤ}

def candidate (n : ℕ) (w : Edge → ℤ) (z : Pt → ℤ) (e : Edge) :=
  baseCurrent n e + w e + diff z e

def values (R : ℤ) (n : ℕ) (w : Edge → ℤ) : Set ℤ :=
  {p | ∃ z : Pt → ℤ, Vanish R z ∧ energy R (candidate n w z) = p}

def price (R : ℤ) (n : ℕ) (w : Edge → ℤ) := sInf (values R n w)
def linearCost (R : ℤ) (n : ℕ) (w : Edge → ℤ) :=
  ∑ e ∈ edges R, (2 * flow n e - bias e) * w e
def quad (R : ℤ) (w : Edge → ℤ) := ∑ e ∈ edges R, w e ^ 2

lemma nonempty (R : ℤ) (n : ℕ) (w : Edge → ℤ) : (values R n w).Nonempty :=
  ⟨_,0,fun _ _ _ => rfl,rfl⟩

lemma lower_zero (R : ℤ) (n : ℕ) (w : Edge → ℤ) :
    0 ∈ lowerBounds (values R n w) := by
  rintro _ ⟨z,_,rfl⟩
  apply sum_nonneg
  intro e _
  generalize candidate n w z e = t
  unfold bias
  split
  · simpa using sq_nonneg t
  · have h := slack_nonneg t
    unfold slack at h
    linarith only [h,le_abs_self t]

lemma price_le (n : ℕ) (w : Edge → ℤ) (hz : Vanish R z) :
    price R n w ≤ energy R (candidate n w z) := by
  exact csInf_le (s := values R n w) ⟨0,lower_zero _ _ _⟩ ⟨z,hz,rfl⟩

lemma price_bound {p : ℤ}
    (h : ∀ z, Vanish R z → p ≤ energy R (candidate n w z)) : p ≤ price R n w := by
  apply le_csInf (nonempty _ _ _)
  rintro _ ⟨z,hz,rfl⟩
  exact h z hz

lemma vacant (v : Pt) : U 0 v = 0 := by
  simp [U,RotorCycles.row,RotorOdometer.stopTime,RotorDepartures.dep]

lemma vacant_flow (e : Edge) : flow 0 e = 0 := by
  simp [flow,J,stake,vacant,paid]

def canonical (R : ℤ) (n : ℕ) := stream R 0 n

lemma baseline (b : Fits R n) :
    Vanish R (canonical R n) ∧ ∀ e ∈ edges R,
      diff (canonical R n) e = flow n e - baseCurrent n e := by
  have a : Fits R 0 := ⟨b.1,by simp [vacant]⟩
  have f := connect a b
  exact ⟨f.1,fun e he => by simpa only [canonical,vacant_flow,sub_zero,Nat.cast_zero] using f.2 e he⟩

lemma canonical_energy (b : Fits R n) :
    energy R (candidate n 0 (canonical R n)) = energy R (flow n) := by
  apply sum_congr rfl
  intro e he
  have a : candidate n 0 (canonical R n) e = flow n e := by
    simp only [candidate,(baseline b).2 _ he,Pi.zero_apply]
    ring
  rw [a]

lemma diff_sub (x y : Pt → ℤ) (e : Edge) :
    diff (x-y) e = diff x e - diff y e := by
  simp only [diff,Pi.sub_apply]
  ring

theorem root_inequality (b : Fits R n) (hz : Vanish R z) {r : Pt} (hr : r ∈ faces R) :
    energy R (flow n) + 2 * (z r - canonical R n r) +
      excess R (z - canonical R n) ≤ energy R (candidate n 0 z) := by
  have v : Vanish R (z - canonical R n) := by
    intro f hf side
    simp only [Pi.sub_apply,hz _ hf side,(baseline b).1 _ hf side,sub_zero]
  have g := actual_gain (le_trans (by decide) b.1) (fits_support b) v hr
  have eq : energy R (candidate n 0 z) - energy R (flow n) =
      gain R (flow n) (z-canonical R n) := by
    unfold energy gain
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro e he
    rw [diff_sub,(baseline b).2 e he,candidate,Pi.zero_apply]
    ring
  simp only [Pi.sub_apply] at g
  linarith only [eq,g]

lemma top_face (h : 2 ≤ R) : ((0,R):Pt) ∈ faces R := by simp [faces]; omega

theorem optimal (b : Fits R n) : price R n 0 = energy R (flow n) := by
  apply le_antisymm
  · exact (price_le n 0 (baseline b).1).trans_eq (canonical_energy b)
  apply price_bound
  intro z hz
  have t := top_face b.1
  have u := root_inequality b hz t
  rw [hz _ t (Or.inr (Or.inr rfl)),(baseline b).1 _ t (Or.inr (Or.inr rfl))] at u
  have := excess_nonneg R (z - canonical R n)
  omega

/-- The source stream is pointwise greatest among the minimizing streams.
All minimizing currents differ from the true one by at most a unit per edge. -/
theorem greatest (b : Fits R n) (hz : Vanish R z)
    (he : energy R (candidate n 0 z) = price R n 0) :
    (∀ r ∈ faces R, z r ≤ canonical R n r) ∧
    (∀ e ∈ edges R, |candidate n 0 z e - flow n e| ≤ 1) := by
  rw [optimal b] at he
  have all := fun {r} (hr : r ∈ faces R) => root_inequality b hz hr
  have t := top_face b.1
  have u := all t
  rw [hz _ t (Or.inr (Or.inr rfl)),(baseline b).1 _ t (Or.inr (Or.inr rfl))] at u
  have pos := excess_nonneg R (z - canonical R n)
  constructor
  · intro r hr
    have := all hr
    omega
  · intro e hm
    have lim : slack (diff (z-canonical R n) e) ≤ excess R (z-canonical R n) :=
      single_le_sum (f := fun a => slack (diff (z-canonical R n) a))
        (fun _ _ => slack_nonneg _) hm
    have eq : diff (z-canonical R n) e = candidate n 0 z e - flow n e := by
      rw [diff_sub,(baseline b).2 _ hm,candidate,Pi.zero_apply]
      ring
    rw [eq] at lim
    have s : slack (candidate n 0 z e - flow n e) ≤ 0 := by omega
    generalize candidate n 0 z e - flow n e = k at *
    unfold slack at s
    rw [← sq_abs] at s
    nlinarith [abs_nonneg k]

/-- Integrality is needed for this scalar inequality. -/
lemma scalar (d a : ℤ) : 0 ≤ slack d + 2*d*a + 2*a^2 := by
  have x := slack_nonneg (d+a)
  have y := slack_nonneg a
  have z := abs_sub (d+a) a
  rw [add_sub_cancel_right] at z
  unfold slack at *
  linarith only [x,y,z]

theorem response (b : Fits R n) (w : Edge → ℤ) :
    |price R n w - price R n 0 - linearCost R n w| ≤ quad R w := by
  rw [optimal b,abs_le]
  constructor
  · have lower : energy R (flow n) + linearCost R n w - quad R w ≤ price R n w := by
      apply price_bound
      intro z hz
      let g := z - canonical R n
      have v : Vanish R g := by
        intro f hf side
        simp only [g,Pi.sub_apply,hz _ hf side,(baseline b).1 _ hf side,sub_zero]
      have t := top_face b.1
      have a := actual_gain (le_trans (by decide) b.1) (fits_support b) v t
      rw [v _ t (Or.inr (Or.inr rfl))] at a
      have cmp : energy R (flow n) + linearCost R n w - quad R w +
          (gain R (flow n) g - excess R g) ≤ energy R (candidate n w z) := by
        simp only [energy,linearCost,quad,gain,excess,← sum_add_distrib,← sum_sub_distrib]
        apply sum_le_sum
        intro e he
        have q : candidate n w z e = flow n e + diff g e + w e := by
          unfold g
          rw [candidate,diff_sub,(baseline b).2 _ he]
          ring
        rw [q]
        linarith only [scalar (diff g e) (w e)]
      linarith only [a,cmp]
    omega
  · have eq : energy R (candidate n w (canonical R n)) =
        energy R (flow n) + linearCost R n w + quad R w := by
      simp only [energy,linearCost,quad,← sum_add_distrib]
      apply sum_congr rfl
      intro e he
      rw [candidate,(baseline b).2 e he]
      ring
    have := price_le n w (baseline b).1
    omega

end RotorDual
end
#print axioms RotorDual.optimal
#print axioms RotorDual.greatest
#print axioms RotorDual.response
