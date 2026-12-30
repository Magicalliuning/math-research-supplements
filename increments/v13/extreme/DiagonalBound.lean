import NearestGrid

/-!
One successful diagonal test excludes even singular metrics on the entire
continuous domain. No promise about conditioning of a witness is required.
-/
open Set V13.Orbit.Extreme
noncomputable section
namespace V13.Orbit.Motion

variable {n N : ℕ} {ι : Type} [Fintype ι] {v w : ι → E} {r : ι} {p : ι → ι}

def closedPass (v : ι → E) (r : ι) (p : ι → ι) :=
  ∃ z ∈ unitPSD, V13.Orbit.Extreme.valid v r p z

def closedFree (n : ℕ) :=
  ∀ (r : Fin n) (p : Fin n → Fin n), rooted r p → ∀ v, box v r → ¬closedPass v r p

open scoped Classical in
theorem closedPass_iff :
    ¬closedPass v r p ↔ uniform (Finset.univ.erase r) (testRow v p) := by
  rw [← uniform_iff]
  apply not_congr
  unfold closedPass V13.Orbit.Extreme.valid Halfspace.accepts
  simp only [Finset.mem_erase,Finset.mem_univ,and_true]

theorem absRow (bv : box v r) (p : ι → ι) (i : ι) (u : E) :
    |dotLoss v p i| ≤ 9 ∧ |loss v p u i| ≤ 9*‖u‖^2 := by
  have r2 : ‖spoke v i‖^2 ≤ 27/4 := by linarith only [radiusSq bv i]
  have h : ‖spoke v i‖^2 * ‖v i-v (p i)‖^2 ≤ (9:ℝ)^2 :=
    (mul_le_mul r2 (diameterSq bv i (p i)) (sq_nonneg _) (by norm_num)).trans (by norm_num)
  exact ⟨(abs_real_inner_le_norm _ _).trans
    (le_of_sq_le_sq (by rw [mul_pow];exact h) (by norm_num)),
    productBound u _ _ (by norm_num) h⟩

omit [Fintype ι] in
theorem sumCoefficients {s : Finset ι} (sz : s.card ≤ 6) (q : ι → Fin (N+1)) :
    (∑ i ∈ s, ((q i).val:ℝ)) ≤ 6*(N:ℝ) := by
  calc
    _ ≤ ∑ _i ∈ s, (N:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact_mod_cast Nat.le_of_lt_succ (q i).isLt
    _ = (s.card:ℝ)*N := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast sz) (Nat.cast_nonneg _)

theorem diagonalCost (np : 0 < N) (bw : box w r) (bv : box v r)
    (near : close w v (1/(2*N))) (p : ι → ι) (i : ι) (u : E) :
    rowK w p N i (projCoord u) - N * loss v p u i ≤ (243/2)*‖u‖^2 := by
  have pos : (0:ℝ) < N := by exact_mod_cast np
  have q := mul_le_mul_of_nonneg_left (abs_le.mp (lossBound bw bv near p i u)).2 pos.le
  have d := mul_le_mul_of_nonneg_left (abs_le.mp (absRow bw p i u).1).2 (sq_nonneg ‖u‖)
  rw [show (N:ℝ)*(225*(1/(2*N))*‖u‖^2) = 225/2*‖u‖^2 by field_simp] at q
  rw [rowK_eval]
  unfold dotLoss at d
  linarith only [q,d]

theorem excludesClosed (np : 0 < N) (bw : box w r) (bv : box v r)
    (near : close w v (1/(2*N))) (cert : integerTest w r p N N) :
    ¬closedPass v r p := by
  classical
  obtain ⟨s,q,sz,allowed,lb⟩ := cert
  apply closedPass_iff.mpr
  refine ⟨s,fun i hi => Finset.mem_erase.mpr ⟨allowed i hi,Finset.mem_univ _⟩,sz,
    fun i => ((q i).val:ℝ)*N,1,one_pos,fun i _ => by positivity,fun u => ?_⟩
  have step (i) (_hi : i ∈ s) :
      ((q i).val:ℝ) * rowK w p N i (projCoord u) -
      (((q i).val:ℝ)*N) * testRow v p i (projCoord u) ≤
      ((q i).val:ℝ) * (243/2*‖u‖^2) := by
    rw [mul_assoc ((q i).val:ℝ) (N:ℝ),← mul_sub,testRow,evalProj]
    exact mul_le_mul_of_nonneg_left (diagonalCost np bw bv near p i u) (Nat.cast_nonneg _)
  have su := Finset.sum_le_sum step
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at su
  have up := su.trans (mul_le_mul_of_nonneg_right (sumCoefficients sz q) (by positivity))
  have h := lb u
  unfold target cost at h
  linarith only [up,h,sq_nonneg ‖u‖,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sq_nonneg ‖u‖)]

theorem diagonalFree (np : 0 < N) (test : allI n N N = true) : closedFree n := by
  intro r p t v bv
  obtain ⟨a,bw,near⟩ := halfGrid np bv
  exact excludesClosed np bw bv near ((allI_iff np).mp test r p t a bw)

theorem genuineLower (free : closedFree n) : n < minimum := by
  apply (through n).mpr
  intro r p t v bv
  by_contra pass
  obtain ⟨z,pos,h⟩ := failMetric pass
  have yes := V13.Orbit.Extreme.normalize pos (show V13.Orbit.Extreme.valid v r p z from h)
  exact free r p t v bv ⟨_,⟨yes.1,yes.2.1⟩,yes.2.2⟩

theorem certify14 (np : 0 < N) (test : allI 13 N N = true) : minimum = 14 := by
  have h := genuineLower (diagonalFree np test)
  have b := interval.2
  omega

end V13.Orbit.Motion
#print axioms V13.Orbit.Motion.closedPass_iff
#print axioms V13.Orbit.Motion.diagonalCost
#print axioms V13.Orbit.Motion.excludesClosed
#print axioms V13.Orbit.Motion.diagonalFree
#print axioms V13.Orbit.Motion.certify14
