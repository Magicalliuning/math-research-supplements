import Mathlib.Tactic

namespace Erdos564RobustFork
open Finset
noncomputable section

/-- Saturated-resource packing lemma. The extension hypothesis is checked
    from the two deletion budgets in the text. -/
def load {I J : Type*} [Fintype I] [DecidableEq J] (uses : I → Finset J)
    (p : I → ℝ) (j : J) : ℝ := ∑ i, if j ∈ uses i then p i else 0

theorem pack {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (uses : I → Finset J) (cap : J → ℝ) (hc : ∀ j, 0 ≤ cap j)
    (extend : ∀ p : I → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) < 1 →
      (∀ j, load uses p j ≤ cap j) →
        ∃ i, ∀ j ∈ uses i, load uses p j < cap j) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      ∀ j, load uses p j ≤ cap j := by
  classical
  let slack (p : I → ℝ) := univ.filter (fun j => load uses p j < cap j)
  suffices aux : ∀ n : ℕ, ∀ p : I → ℝ, (slack p).card ≤ n →
      (∀ i, 0 ≤ p i) → (∑ i, p i) ≤ 1 → (∀ j, load uses p j ≤ cap j) →
      ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        ∀ j, load uses w j ≤ cap j by
    exact aux _ (fun _ => 0) le_rfl (by simp) (by simp) (by simpa [load] using hc)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hn hp hm hl
    rcases hm.eq_or_lt with done | lt
    · exact ⟨p,hp,done,hl⟩
    obtain ⟨i, free⟩ := extend p hp lt hl
    let cost (j : J) := cap j - load uses p j
    let steps := insert (1 - ∑ k, p k) ((uses i).image cost)
    have ne : steps.Nonempty := ⟨_, mem_insert_self _ _⟩
    let t := steps.min' ne
    have tm : t ∈ steps := min'_mem _ _
    have tp : 0 < t := by
      rcases mem_insert.mp tm with eq | inSet
      · exact eq.symm ▸ sub_pos.mpr lt
      obtain ⟨j,hj,eq⟩ := mem_image.mp inSet
      exact eq ▸ (show 0 < cost j from sub_pos.mpr (free j hj))
    have tb : t ≤ 1 - ∑ k, p k := min'_le _ _ (mem_insert_self _ _)
    have bound (j) (hj : j ∈ uses i) : t ≤ cost j :=
      min'_le steps _ (mem_insert_of_mem (mem_image_of_mem cost hj))
    let w := fun k => p k + if k = i then t else 0
    have wp : ∀ k, 0 ≤ w k := by
      intro k
      exact add_nonneg (hp k) (by split <;> linarith)
    have ws : ∑ k, w k = (∑ k, p k) + t := by simp [w,sum_add_distrib]
    have wl (j) : load uses w j =
        load uses p j + if j ∈ uses i then t else 0 := by
      have eq (k) : (if j ∈ uses k then w k else 0) =
          (if j ∈ uses k then p k else 0) +
            if k = i then (if j ∈ uses i then t else 0) else 0 := by
        by_cases hki : k = i
        · subst k
          by_cases hji : j ∈ uses i <;> simp [w,hji]
        · simp [w,hki]
      unfold load
      simp_rw [eq, sum_add_distrib]
      simp
    have wc (j) : load uses w j ≤ cap j := by
      rw [wl]
      split
      · rename_i hj
        have h := bound j hj
        unfold cost at h
        linarith
      · simpa using hl j
    rcases mem_insert.mp tm with eq | inSet
    · exact ⟨w,wp,by linarith,wc⟩
    obtain ⟨j,hj,eq⟩ := mem_image.mp inSet
    have strict : slack w ⊂ slack p := by
      constructor
      · intro k hk
        have h := (mem_filter.mp hk).2
        rw [wl] at h
        exact mem_filter.mpr ⟨mem_univ _, by split at h <;> linarith⟩
      · intro sub
        have h := (mem_filter.mp (sub (show j ∈ slack p from
          mem_filter.mpr ⟨mem_univ _, free _ hj⟩))).2
        rw [wl, if_pos hj] at h
        unfold cost at eq
        linarith
    exact ih _ (lt_of_lt_of_le (card_lt_card strict) hn) w le_rfl wp (by linarith) wc

theorem fullMass {J : Type*} (S : Finset J) (used capacity : J → ℝ)
    {k C : ℝ} (pos : 0 < C) (cost : ∑ j ∈ S, used j ≤ k)
    (full : ∀ j ∈ S, C * capacity j ≤ used j) : ∑ j ∈ S, capacity j ≤ k/C := by
  rw [le_div_iff₀ pos, mul_comm, mul_sum]
  exact (sum_le_sum full).trans cost

theorem crossPrice {p t u v m n : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t)
    (pb : p ≤ u*m) (tb : t ≤ v*n) : p*t ≤ u*v*(m*n) := by
  calc
    _ ≤ u*m*(v*n) := mul_le_mul pb tb ht (hp.trans pb)
    _ = _ := by ring

def score (a b : ℝ) := 16*(a-1/2)*(b-1/2)

theorem smallBranch {a b x y z : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hx : x ≤ 1/16) (hy : y ≤ score a b) (hz : z ≤ 1+(x+y)/2) :
    z ≤ score a b := by
  have hs : 4 ≤ score a b := by
    unfold score
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  linarith

theorem merge {a b q x y r s t w z e : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (qa : a ≤ q) (qb : b ≤ q) (he : 0 ≤ e)
    (hx : x ≤ score r b + score a s + 1/4)
    (hy : y ≤ score t b + score a w + 1/4)
    (red : r+t ≤ a+e) (blue : s+w ≤ b+e)
    (hz : z ≤ 1+(x+y)/2-16*q*e) : z ≤ score a b := by
  have hr := mul_le_mul_of_nonneg_right red (show 0 ≤ b-1/2 by linarith)
  have hb' := mul_le_mul_of_nonneg_left blue (show 0 ≤ a-1/2 by linarith)
  have hq := mul_le_mul_of_nonneg_right (show a+b-1 ≤ 2*q by linarith) he
  unfold score at *
  linarith

theorem pay {q u v p e : ℝ} (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 0 ≤ p) (he : 0 ≤ e) :
    16*q*(u^2*p+2*u*v*e) ≤ (64*q*u^2)*p + (64*q*u*v)*e := by
  linarith [show 0 ≤ q*u^2*p by positivity, show 0 ≤ q*u*v*e by positivity]

theorem majority {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : min p (1-p) ≤ 2*p*(1-p) := by
  rcases le_total p (1-p) with hp|hp
  · rw [min_eq_left hp]
    nlinarith
  · rw [min_eq_right hp]
    nlinarith

theorem finalCost {h : ℝ} (hh : 128 ≤ h) :
    h^11 * (h + 27*h^2) * (1/h^24) < 1 := by
  have hp : 1 ≤ h := by linarith
  have a : h ≤ h^2 := by nlinarith
  have b : h^14 ≤ h^24 := pow_le_pow_right₀ hp (by decide)
  rw [← mul_div_assoc, mul_one, div_lt_one (by positivity)]
  linarith [mul_le_mul_of_nonneg_left a (show 0 ≤ h^11 by positivity),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ h^13 by positivity),
    show 0 < h^13 by positivity]

#print axioms pack
#print axioms fullMass
#print axioms crossPrice
#print axioms smallBranch
#print axioms merge
#print axioms pay
#print axioms majority
#print axioms finalCost
end
end Erdos564RobustFork
