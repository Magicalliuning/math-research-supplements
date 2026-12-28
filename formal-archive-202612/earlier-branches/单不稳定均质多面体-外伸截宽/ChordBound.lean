import ArcMass

namespace Chord
open Shadow Border
open Lens (O)
noncomputable section

variable {u : ℕ → P} {m k : ℕ}

def mean (u : ℕ → P) (n : ℕ) (f : P → ℝ) :=
  mass u n a f/(3*area u n a)

theorem eqMean {n : ℕ} (p : 0 < area u n a) (f : P → ℝ) :
    3*area u n a*mean u n f=mass u n a f :=
  mul_div_cancel₀ _ (by positivity)

theorem Data.back (s : Data u m k) : 0 ≤ area u m a :=
  Finset.sum_nonneg fun i hi => s.atA i (by have := Finset.mem_range.mp hi;omega)

theorem Data.part (s : Data u m k) : area u m a ≤ area u (m+k) a := by
  unfold area
  rw [Finset.sum_range_add]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i hi =>
    s.atA _ (by have := Finset.mem_range.mp hi;omega))

theorem Data.hpos (s : Data u m k) : 0 < area (hull u m) (m+2) a := by
  rw [s.harea];exact add_pos_of_nonneg_of_pos s.back one_pos

theorem Data.axis (s : Data u m k) (p : 0 < area u (m+k) a) (F : Form)
    (c : P) (e : c=a ∨ c=b) (atC : F.eval c=1)
    (xy : F.eval a+F.eval b+F.eval O=1)
    (nn : ∀ i, i≤m+k → 0 ≤ F.eval (u i)) :
    mean (hull u m) (m+2) F.eval ≤ mean u (m+k) F.eval := by
  let g (i : ℕ) := D u i c*(F.eval (u i)+F.eval (u (i+1)))
  let G (j : ℕ) := ∑ i ∈ Finset.range j, g i
  have ng (i : ℕ) (h : i<m+k) : 0 ≤ g i := by
    apply mul_nonneg _ (add_nonneg (nn i h.le) (nn _ h))
    rcases e with rfl|rfl
    · exact s.atA i h
    · exact s.atB i h
  have h0 : 0 ≤ G m := Finset.sum_nonneg fun i hi =>
    ng i (by have := Finset.mem_range.mp hi;omega)
  have h1 : G m ≤ G (m+k) := by
    unfold G;rw [Finset.sum_range_add]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i hi =>
      ng _ (by have := Finset.mem_range.mp hi;omega))
  have split (j : ℕ) : mass u j c F.eval = area u j c+G j := by
    unfold mass G g area
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _;rw [atC];ring
  have hk := eqMean p F.eval
  rw [massShift s.closed a c,split,areaShift s.closed c a] at hk
  have hq := eqMean s.hpos F.eval
  have ext : area (hull u m) (m+2) c=area u m c+1 := by
    unfold area D
    rw [replaceArc u m (fun v w => Shadow.turn c v w),s.contact]
    rcases e with rfl|rfl <;> norm_num [Shadow.turn,a,b,O]
  rw [massShift s.hclosed a c,s.hmass c _ e,xy,split,
    add_right_comm _ (G m),← ext,areaShift s.hclosed c a] at hq
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (by norm_num : (0:ℝ)<3) p) s.hpos)
  linarith only [congrArg (fun t : ℝ => t*area (hull u m) (m+2) a) hk,
    congrArg (fun t : ℝ => t*area u (m+k) a) hq,
    mul_le_mul_of_nonneg_right s.inclusion h0,mul_le_mul_of_nonneg_left h1 s.hpos.le]

theorem Data.x (s : Data u m k) (p : 0 < area u (m+k) a) :
    mean (hull u m) (m+2) P.x ≤ mean u (m+k) P.x := by
  have f : (Form.mk 1 0 0).eval=P.x := by funext v;simp [Form.eval]
  rw [← f]
  exact s.axis p _ a (Or.inl rfl) (by rw [f];rfl) (by norm_num [Form.eval,a,b,O])
    (fun i h => by rw [f];exact (s.quad i h).1)

theorem Data.y (s : Data u m k) (p : 0 < area u (m+k) a) :
    mean (hull u m) (m+2) P.y ≤ mean u (m+k) P.y := by
  have f : (Form.mk 0 1 0).eval=P.y := by funext v;simp [Form.eval]
  rw [← f]
  exact s.axis p _ b (Or.inr rfl) (by rw [f];rfl) (by norm_num [Form.eval,a,b,O])
    (fun i h => by rw [f];exact (s.quad i h).2)

end
end Chord
