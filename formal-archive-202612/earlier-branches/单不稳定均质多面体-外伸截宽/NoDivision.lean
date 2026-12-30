import ChordBound

namespace Chord
open Shadow Border
open Lens (O)
noncomputable section

variable {u : ℕ → P} {m k : ℕ}

theorem step (u : ℕ → P) (i : ℕ) :
    D u i b = D u i a + z (u (i+1))-z (u i) := by
  simp only [D,Shadow.turn,a,b,z];ring

theorem za : z a=0 := by norm_num [z,a]
theorem zb : z b=0 := by norm_num [z,b]

/-- A prefix potential. It starts at zero, even for an empty rear
region. There is no division by its area. -/
theorem Data.prefix (s : Data u m k) (j : ℕ) (h : j≤m) :
    mass u j a z + z (u j)^2 ≤ (area u j a+z (u j))^2 := by
  induction j with
  | zero => simp [mass,area,s.first,za]
  | succ i ih =>
    have ih' := ih (by omega)
    have h0 : 0 ≤ area u i a := Finset.sum_nonneg fun t ht =>
      s.atA t (by have := Finset.mem_range.mp ht;omega)
    have up := s.atB i (by omega)
    have v := s.atA i (by omega)
    have dx := step u i
    have w : 0 ≤ D u i a+z (u (i+1))-z (u i) := dx ▸ up
    have ew : 0 ≤ 2*area u i a+D u i a := by linarith only [h0,v]
    rw [mass,Finset.sum_range_succ,area,Finset.sum_range_succ,za,zero_add]
    unfold mass area at ih' ew
    rw [za] at ih'
    linarith only [ih',mul_nonneg w ew]

theorem Data.rearBound (s : Data u m k) :
    0 ≤ mass u m a z ∧ mass u m a z ≤ (area u m a)^2 := by
  constructor
  · apply Finset.sum_nonneg
    intro i hi
    have := Finset.mem_range.mp hi
    rw [za,zero_add]
    exact mul_nonneg (s.atA i (by omega)) (add_nonneg (s.high i (by omega)) (s.high _ this))
  · simpa [s.contact,zb] using s.prefix m le_rfl

theorem Data.frontBound (s : Data u m k) : mass u (m+k) a z ≤ mass u m a z := by
  unfold mass
  rw [Finset.sum_range_add]
  apply add_le_of_nonpos_right
  apply Finset.sum_nonpos
  intro i hi
  have := Finset.mem_range.mp hi
  rw [za,zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos (s.atA _ (by omega))
    (add_nonpos (s.low _ (by omega) (by omega)) (s.low _ (by omega) (by omega)))

theorem ratio {R K U V x y : ℝ} (h : 0 ≤ R) (p : 0 < K) (g : R ≤ K)
    (v : V ≤ U) (lo : 0 ≤ U) (up : U ≤ R^2)
    (xk : 3*K*x=V) (yq : 3*(R+1)*y=U-1) : 3*(x-y) ≤ 1 := by
  apply le_of_mul_le_mul_left _ (mul_pos p (add_pos_of_nonneg_of_pos h one_pos))
  linarith only [congrArg (fun t => t*(R+1)) xk,congrArg (fun t => t*K) yq,
    mul_le_mul_of_nonneg_left v (add_nonneg h zero_le_one),
    mul_le_mul_of_nonneg_left g h, mul_le_mul_of_nonneg_right g lo,up]

theorem Data.sumBound (s : Data u m k) (p : 0 < area u (m+k) a) :
    3*(mean u (m+k) z-mean (hull u m) (m+2) z) ≤ 1 := by
  refine ratio s.back p s.part s.frontBound s.rearBound.1 s.rearBound.2 (eqMean p z) ?_
  have t := eqMean s.hpos z
  rw [s.harea,s.hmass a _ (Or.inl rfl),za,zb,show z O= -1 by norm_num [z,O]] at t
  linarith only [t]

theorem meanZ {n : ℕ} (p : 0 < area u n a) :
    mean u n z=mean u n P.x+mean u n P.y-1 := by
  apply mul_left_cancel₀ (show 3*area u n a≠0 by positivity)
  rw [mul_sub,mul_add,mul_one,eqMean p,eqMean p,eqMean p]
  unfold mass area
  rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro _ _
  unfold z;ring

theorem Data.transfer (s : Data u m k) (p : 0 < area u (m+k) a) :
    let dx := mean u (m+k) P.x-mean (hull u m) (m+2) P.x
    let dy := mean u (m+k) P.y-mean (hull u m) (m+2) P.y
    0 ≤ dx ∧ 0 ≤ dy ∧ 3*(dx+dy) ≤ 1 := by
  have e := s.sumBound p
  rw [meanZ p,meanZ s.hpos] at e
  exact ⟨sub_nonneg.mpr (s.x p),sub_nonneg.mpr (s.y p),by linarith only [e]⟩

end
end Chord
