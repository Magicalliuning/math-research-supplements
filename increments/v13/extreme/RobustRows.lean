import RowMotion
import Conditioned

/-! A margin test at one list controls every list in a raw coordinate box.
Both the edge and the volume centroid are recomputed throughout. -/

open V13.Orbit.Extreme
noncomputable section
namespace V13.Orbit.Motion
variable {ι : Type} [Fintype ι] {v w : ι → E} {r : ι} {δ : ℝ}

def dotLoss (v : ι → E) (p : ι → ι) (i : ι) := inner ℝ (spoke v i) (v i-v (p i))

theorem dotBound (bv : box v r) (bw : box w r) (q : close v w δ)
    (p : ι → ι) (i : ι) :
    |dotLoss v p i - dotLoss w p i| ≤ 225*δ := by
  have hn : 0 ≤ δ := (abs_nonneg _).trans (q i 0)
  have cent : ‖spoke v i-spoke w i‖^2 ≤ 3*(36*δ)^2 :=
    squared fun k => centered bv bw q i k
  have edge : ‖(v i-v (p i))-(w i-w (p i))‖^2 ≤ 3*(2*δ)^2 := by
    apply squared
    intro k
    change |(v i k-v (p i) k)-(w i k-w (p i) k)| ≤ _
    rw [sub_sub_sub_comm]
    refine (abs_sub _ _).trans ?_
    linarith only [q i k,q (p i) k]
  have first : |inner ℝ (spoke v i-spoke w i) (v i-v (p i))| ≤ 216*δ := by
    apply (abs_real_inner_le_norm _ _).trans
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (mul_le_mul cent (diameterSq bv i (p i)) (sq_nonneg _)
      (by positivity)).trans_eq (by ring)
  have second : |inner ℝ (spoke w i) ((v i-v (p i))-(w i-w (p i)))| ≤ 9*δ := by
    apply (abs_real_inner_le_norm _ _).trans
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (mul_le_mul (show ‖spoke w i‖^2 ≤ 27/4 by linarith only [radiusSq bw i])
      edge (sq_nonneg _) (by norm_num)).trans_eq (by ring)
  have e : dotLoss v p i - dotLoss w p i =
      inner ℝ (spoke v i-spoke w i) (v i-v (p i)) +
      inner ℝ (spoke w i) ((v i-v (p i))-(w i-w (p i))) := by
    rw [inner_sub_left,inner_sub_right _ (v i-v (p i))]
    unfold dotLoss;ring
  rw [e]
  exact (abs_add_le _ _).trans ((add_le_add first second).trans_eq (by ring))

def cost (k : ℕ) := 225*((k:ℝ)+1)

theorem rowBound (bv : box v r) (bw : box w r) (q : close v w δ)
    (p : ι → ι) (k : ℕ) (i : ι) (u : E) :
    rowK v p k i (projCoord u) - rowK w p k i (projCoord u) ≤ cost k * δ * ‖u‖^2 := by
  have a := mul_le_mul_of_nonneg_left (abs_le.mp (lossBound bv bw q p i u)).2
    (Nat.cast_nonneg (α:=ℝ) k)
  have b := mul_le_mul_of_nonneg_left (abs_le.mp (dotBound bv bw q p i)).2 (sq_nonneg ‖u‖)
  unfold dotLoss at b
  rw [rowK_eval,rowK_eval]
  unfold cost
  linarith only [a,b]

def checkAt (v : ι → E) (r : ι) (p : ι → ι) (k : ℕ) (δ : ℝ) :=
  ∃ (t : Finset ι) (q : ι → ℝ) (m : ℝ), t.card ≤ 6 ∧ (∀ i ∈ t, i ≠ r ∧ 0 ≤ q i) ∧
    (∑ i ∈ t, q i) * cost k * δ < m ∧
    ∀ u : E, m*‖u‖^2 ≤ ∑ i ∈ t, q i * rowK v p k i (projCoord u)

variable {p : ι → ι} {k : ℕ}

theorem excludesNear (bv : box v r) (bw : box w r) (q : close v w δ)
    (cert : checkAt v r p k δ) : ¬conditioned w r p k := by
  classical
  obtain ⟨t,c,m,sz,act,gap,lb⟩ := cert
  apply (noConditioned k).mpr
  refine ⟨t,fun i h => Finset.mem_erase.mpr ⟨(act i h).1,Finset.mem_univ _⟩,sz,c,
    m-(∑ i ∈ t, c i)*cost k*δ,sub_pos.mpr gap,fun i h => (act i h).2,fun u => ?_⟩
  have each (i) (hi : i ∈ t) :
      c i * rowK v p k i (projCoord u) - c i * rowK w p k i (projCoord u) ≤
      c i * (cost k * δ * ‖u‖^2) := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (rowBound bv bw q p k i u) (act i hi).2
  have le := Finset.sum_le_sum each
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at le
  linarith only [le,lb u]

theorem localCheck (bv : box v r) : ¬conditioned v r p k ↔ ∃ δ > 0, checkAt v r p k δ := by
  classical
  constructor
  · intro no
    obtain ⟨t,sub,sz,c,m,pos,nn,lb⟩ := (noConditioned k).mp no
    let A := (∑ i ∈ t, c i) * cost k
    have non : 0 ≤ A := mul_nonneg (Finset.sum_nonneg nn) (by unfold cost;positivity)
    have ap : 0 < A+1 := by linarith
    refine ⟨m/(A+1),div_pos pos ap,t,c,m,sz,fun i h =>
      ⟨(Finset.mem_erase.mp (sub h)).1,nn i h⟩,?_,lb⟩
    change A*(m/(A+1)) < m
    rw [← mul_div_assoc,div_lt_iff₀ ap]
    linarith only [pos]
  rintro ⟨d,dp,test⟩
  exact excludesNear bv bv (fun _ _ => by simpa using dp.le) test

end V13.Orbit.Motion

#print axioms V13.Orbit.Motion.dotBound
#print axioms V13.Orbit.Motion.rowBound
#print axioms V13.Orbit.Motion.excludesNear
#print axioms V13.Orbit.Motion.localCheck
