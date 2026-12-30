import Homogeneous
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

variable {α β : Type}
def LS (l : List α) (f : α → ℝ) := (l.map f).sum
@[simp] theorem LS_nil (f : α → ℝ) : LS [] f=0 := rfl
@[simp] theorem LS_cons (a : α) (l : List α) (f : α → ℝ) : LS (a::l) f=f a+LS l f := by
  simp [LS]
theorem LS_ext {l : List α} {f g : α → ℝ} (h : ∀ a ∈ l, f a=g a) : LS l f=LS l g := by
  rw [LS,LS,List.map_congr_left h]
theorem LS0 (l : List α) : LS l (fun _ => 0)=0 := by
  induction l <;> simp [*]
theorem LSp (l : List α) (f g : α → ℝ) :
    LS l (fun x => f x + g x) = LS l f + LS l g := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [LS_cons,ih]; ring
theorem LSc (l : List α) (f : α → ℝ) (r : ℝ) :
    LS l (fun x => r * f x) = r * LS l f := List.sum_map_mul_left _ _ _
theorem LSd (l : List α) (f : α → ℝ) (r : ℝ) :
    LS l (fun x => f x * r) = LS l f * r := List.sum_map_mul_right _ _ _
theorem LSswap (l : List α) (s : List β) (f : α → β → ℝ) :
    LS l (fun x => LS s (f x)) = LS s (fun y => LS l (fun x => f x y)) := by
  induction l with
  | nil => simp only [LS_nil,LS0]
  | cons a l ih => simp only [LS_cons,ih,LSp]
theorem LSpos {l : List α} {f : α → ℝ} (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ LS l f := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    rw [LS_cons]
    exact add_nonneg h.1 (ih h.2)

abbrev PT := Triple × List ℤ
def beam (n : ℕ) (f : RF) (p : PT) :=
  LS (p.2.zip (pts n)) fun w => (w.1:ℝ)*f (lift3 w.2)
def rebuild (n : ℕ) (f : RF) (x : Shape) :=
    LS (beams n) fun p => ipR x (lift3 p.1)^n * beam n f p
theorem rebuild_family (n : ℕ) :
    LinearFamily (fun f => ∀ x, rebuild n f x = (scaleN n:ℝ)*f x) := by
  constructor
  · intro x
    simp only [rebuild,beam,mul_zero,LS0]
  · intro f g hf hg x
    rw [mul_add,← hf,← hg]
    simp only [rebuild,beam,mul_add,LSp]
  · intro r f hf x
    rw [mul_left_comm (scaleN n:ℝ) r,← hf,rebuild,rebuild,← LSc]
    refine LS_ext fun p _ => ?_
    rw [mul_left_comm r]
    congr 1
    rw [beam,beam,← LSc]
    exact LS_ext fun w _ => mul_left_comm _ _ _

end
end Wave.SOS

#print axioms Wave.SOS.rebuild_family
