import TriIntegral

/-! Pushforwards of a uniform barycentric triangle computed by a second
primitive of an arbitrary continuous test, including repeated vertices. -/
noncomputable section
open Set MeasureTheory SquareFan
namespace RadialTriangle

def avg (f : ℝ → ℝ) (a b c : ℝ) := tri (fun u v w => f (a*u+b*v+c*w))

def prim (f : ℝ → ℝ) (x : ℝ) := ∫ r in (0:ℝ)..x, f r

variable {f : ℝ → ℝ}

lemma prim_cont (hf : Continuous f) : Continuous (prim f) :=
  intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable _ _) _

lemma prim_diff (hf : Continuous f) (a b : ℝ) :
    prim f b - prim f a = ∫ r in a..b, f r := by
  exact sub_eq_iff_eq_add'.mpr
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm

def line (f : ℝ → ℝ) (a b : ℝ) := ∫ r in (0:ℝ)..1, f (a+(b-a)*r)
def dd (f : ℝ → ℝ) (a b : ℝ) :=
  if b = a then prim f a else (prim (prim f) b - prim (prim f) a) / (b-a)

lemma line_prim (hf : Continuous f) (a b : ℝ) :
    line (prim f) a b = dd f a b := by
  unfold line dd
  split_ifs with h
  · simp [h]
  apply (eq_div_iff (sub_ne_zero.mpr h)).mpr
  rw [prim_diff (prim_cont hf),mul_comm,scale_interval]
  simp

lemma avg_flip (hf : Continuous f) (a b c : ℝ) : avg f a b c = avg f a c b := by
  unfold avg
  rw [← tri_back (f := fun u v w => f (a*u+b*v+c*w)) (by unfold Reg3; fun_prop)]
  apply tri_congr
  intros
  congr 1
  ring

lemma avg_prim (hf : Continuous f) (a b c : ℝ) (hab : a ≠ b) :
    avg f a b c = 2*(dd f c a-dd f c b)/(a-b) := by
  have eq (s : ℝ) :
      (a-b)*(∫ r in (0:ℝ)..s, f (a*r+b*(s-r)+c*(1-s))) =
        prim f (c+(a-c)*s) - prim f (c+(b-c)*s) := by
    rw [prim_diff hf,show c+(a-c)*s = c+(b-c)*s+(a-b)*s by ring,
      ← scale_interval]
    congr 1
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    congr 1
    ring
  have h (t : ℝ) : Continuous (fun s => prim f (c+(t-c)*s)) :=
    (prim_cont hf).comp (by fun_prop)
  rw [← line_prim hf,← line_prim hf]
  apply (eq_div_iff (sub_ne_zero.mpr hab)).mpr
  unfold avg tri line
  rw [mul_comm _ (a-b),mul_left_comm (a-b),← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((h a).intervalIntegrable _ _)
        ((h b).intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  exact fun s _ => eq s

theorem beta (f : ℝ → ℝ) (a : ℝ) :
    avg f a a 0 = 2*(∫ t in (0:ℝ)..1, t*f (a*t)) := by
  unfold avg tri
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  have h : ∀ t : ℝ, a*t+a*(s-t)+0*(1-s)=a*s := fun _ => by ring
  simp_rw [h]
  simp

#print axioms avg_prim
#print axioms beta
end RadialTriangle
