import SpectralMatrix
namespace Wave.Cube
noncomputable section
open Matrix
open scoped ComplexOrder
abbrev Arr := I3 → I3 → I3 → ℂ

def ip (x y : ℂ) : ℝ := (star x * y).re
theorem ip_sym (x y : ℂ) : ip x y = ip y x := by
  simp [ip, Complex.mul_re]
  ring
theorem ip_pos (x : ℂ) : 0 ≤ ip x x := by
  simp [ip,Complex.mul_re]
  nlinarith [sq_nonneg x.re, sq_nonneg x.im]
theorem ip_add (x y z : ℂ) : ip (x + y) z = ip x z + ip y z := by
  simp [ip,add_mul]
theorem ip_sub (x y z : ℂ) : ip (x - y) z = ip x z - ip y z := by
  simp [ip,sub_mul]

def cv (V : Arr) (a : I3) := ∑ b, V a b b
def energy (V : Arr) := ∑ a, ∑ b, ∑ c, ip (V a b c) (V a b c)
def exchange (V : Arr) := ∑ a, ∑ b, ∑ c, ip (V a b c) (V c b a)
def traceNorm (V : Arr) := ∑ a, ip (cv V a) (cv V a)
def rise (V : Arr) : Arr := fun a b c => if b = c then cv V a else 0
def quad (V W : Arr) := ∑ a, ∑ b, ∑ c, ip (V a b c) (W a b c)
def rev (V : Arr) : Arr := fun a b c => V c b a

theorem energy_rev (V : Arr) : energy (rev V) = energy V := by
  unfold energy rev
  rw [Finset.sum_comm, Finset.sum_comm (f:=fun a b => ∑ c, ip (V a b c) (V a b c))]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]

theorem quad_sym (V W : Arr) : quad V W = quad W V := by
  unfold quad
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ip_sym _ _

theorem quad_rev (V W : Arr) : quad (rev V) (rev W) = quad V W := by
  unfold quad rev
  rw [Finset.sum_comm, Finset.sum_comm (f:=fun a b => ∑ c, ip (V a b c) (W a b c))]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]

@[simp] theorem ip_zero (x : ℂ) : ip x 0 = 0 := by simp [ip]
@[simp] theorem zero_ip (x : ℂ) : ip 0 x = 0 := by simp [ip]
theorem ip_sum {α : Type} [Fintype α] (x : α → ℂ) (y : ℂ) :
    (∑ i, ip (x i) y) = ip (∑ i, x i) y := by
  simp only [ip,star_sum,Finset.sum_mul,Complex.re_sum]
theorem ip_if (x y : ℂ) (p : Prop) [Decidable p] :
    ip x (if p then y else 0) = if p then ip x y else 0 := by split <;> simp
theorem if_ip (x y : ℂ) (p : Prop) [Decidable p] :
    ip (if p then x else 0) y = if p then ip x y else 0 := by split <;> simp

theorem lift_energy (V : Arr) : energy (rise V) = 3 * traceNorm V := by
  simp [energy,rise,traceNorm,ip_if,Finset.mul_sum,I3]

theorem lift_swap (V : Arr) : exchange (rise V) = traceNorm V := by
  simp [exchange,rise,traceNorm,if_ip,ip_if]

theorem quad_rise (V : Arr) : quad V (rise V) = traceNorm V := by
  simp [quad,rise,traceNorm,ip_if,ip_sum,cv]

theorem quad_zero {V : Arr} (h : ∀ c, ∑ a, V a a c = 0) :
    quad (rev V) (rise V) = 0 := by
  simp [quad,rev,rise,ip_if,ip_sum,h]

theorem add_energy (A B : Arr) : energy (A+B) = energy A + energy B + 2*quad A B := by
  simp only [energy,quad,Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  simp only [ip,star_add,add_mul,mul_add,Complex.add_re]
  have h := ip_sym (A a b c) (B a b c)
  unfold ip at h
  linarith

theorem sub_energy (A B : Arr) : energy (A-B) = energy A + energy B - 2*quad A B := by
  simp only [energy,quad,Pi.sub_apply,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  simp only [ip,star_sub,sub_mul,mul_sub,Complex.sub_re]
  have h := ip_sym (A a b c) (B a b c)
  unfold ip at h
  linarith

theorem pair_add (A B C : Arr) : quad (A+B) C = quad A C + quad B C := by
  simp only [quad,Pi.add_apply,ip_add,Finset.sum_add_distrib]
theorem pair_sub (A B C : Arr) : quad (A-B) C = quad A C - quad B C := by
  simp only [quad,Pi.sub_apply,ip_sub,Finset.sum_sub_distrib]
theorem positive_energy (V : Arr) : 0 ≤ energy V :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => ip_pos _
theorem norm_trace_nonneg (V : Arr) : 0 ≤ traceNorm V :=
  Finset.sum_nonneg fun _ _ => ip_pos _
theorem twice (V : Arr) : energy (V+V) = 4*energy V := by
  rw [add_energy,show quad V V=energy V from rfl]
  ring
theorem crossed {V : Arr} (h : ∀ c, ∑ a, V a a c = 0) :
    quad V (rev (rise V)) = 0 := by
  rw [← quad_rev, show rev (rev (rise V))=rise V from rfl, quad_zero h]
theorem pair_add' (A B C : Arr) : quad A (B+C) = quad A B + quad A C := by
  rw [quad_sym,pair_add,quad_sym B,quad_sym C]
theorem pair_sub' (A B C : Arr) : quad A (B-C) = quad A B - quad A C := by
  rw [quad_sym,pair_sub,quad_sym B,quad_sym C]

/-- Sharp trace bounds after splitting the first/third-index swap.
The lift subtraction is an exact completion of squares. -/
theorem trace_minus {V : Arr} (h : ∀ c, ∑ a, V a a c = 0) :
    traceNorm V ≤ 2 * (energy V - exchange V) := by
  have hh := positive_energy ((V-rev V)+(V-rev V) - (rise V - rev (rise V)))
  rw [sub_energy,twice,sub_energy,sub_energy,energy_rev,energy_rev,lift_energy,
    show quad V (rev V) = exchange V from rfl,
    show quad (rise V) (rev (rise V)) = exchange (rise V) from rfl,lift_swap,
    pair_add,pair_sub,pair_sub',pair_sub',quad_rev,quad_rise,quad_zero h,crossed h] at hh
  linarith

theorem trace_plus {V : Arr} (h : ∀ c, ∑ a, V a a c = 0) :
    traceNorm V ≤ 4 * (energy V + exchange V) := by
  let A := V + rev V
  have hh := positive_energy ((A+A)+(A+A) - (rise V + rev (rise V)))
  dsimp only [A] at hh
  rw [sub_energy,twice,twice,add_energy,add_energy,energy_rev,energy_rev,lift_energy,
    show quad V (rev V) = exchange V from rfl,
    show quad (rise V) (rev (rise V)) = exchange (rise V) from rfl,lift_swap,
    pair_add,pair_add,pair_add,pair_add',pair_add',quad_rev,quad_rise,quad_zero h,crossed h] at hh
  linarith

theorem trace_combined {V : Arr} (h : ∀ c, ∑ a, V a a c = 0) :
    121 * traceNorm V ≤ 8 * (36 * energy V - 13 * exchange V) := by
  linarith only [trace_plus h,trace_minus h]
end
end Wave.Cube
#print axioms Wave.Cube.trace_combined

