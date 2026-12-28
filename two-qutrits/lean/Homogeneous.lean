import CoreBeams
import Gate
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

def power (e : Powers) (x : Shape) : ℝ := x 0 ^ e.1 * x 1 ^ e.2.1 * x 2 ^ e.2.2
theorem powerZ (b : Z3) (e : Powers) : (ipow b e:ℝ) = power e (lift3 b) := by
  simp only [ipow,power,lift3,Int.cast_mul,Int.cast_pow]

abbrev RF := Shape → ℝ
structure LinearFamily (P : RF → Prop) : Prop where
  zero : P (fun _ => 0)
  add : ∀ {f g : RF}, P f → P g → P (fun x => f x + g x)
  mul : ∀ (r : ℝ) {f : RF}, P f → P (fun x => r*f x)

def Hom (n : ℕ) (f : RF) : Prop :=
  ∀ P : RF → Prop, LinearFamily P → (∀ e : Powers, total e=n → P (power e)) → P f
namespace Hom
variable {m n : ℕ} {f g : RF}
theorem zero (n : ℕ) : Hom n (fun _ => 0) := fun _ h _ => h.zero
theorem add (hf : Hom n f) (hg : Hom n g) : Hom n (fun x => f x + g x) :=
  fun P h e => h.add (hf P h e) (hg P h e)
theorem scale (r : ℝ) (hf : Hom n f) : Hom n (fun x => r * f x) :=
  fun P h e => h.mul _ (hf P h e)
theorem right (hf : Hom n f) (r : ℝ) : Hom n (fun x => f x * r) := by
  simpa only [mul_comm r] using scale r hf
theorem neg (hf : Hom n f) : Hom n (fun x => - f x) := by
  simpa only [neg_one_mul] using scale (-1) hf
theorem sub (hf : Hom n f) (hg : Hom n g) : Hom n (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem of_power (e : Powers) : Hom (total e) (power e) := fun _ _ h => h e rfl
theorem coord (i : I3) : Hom 1 (fun x => x i) := by
  fin_cases i
  · have h := of_power (1,0,0)
    rw [show power (1,0,0) = (fun x : Shape => x 0) by funext x; simp [power]] at h
    exact h
  · have h := of_power (0,1,0)
    rw [show power (0,1,0) = (fun x : Shape => x 1) by funext x; simp [power]] at h
    exact h
  · have h := of_power (0,0,1)
    rw [show power (0,0,1) = (fun x : Shape => x 2) by funext x; simp [power]] at h
    exact h
theorem const (c : ℝ) : Hom 0 (fun _ => c) := by
  simpa [total,power] using scale c (of_power (0,0,0))

theorem left_mul {P : RF → Prop} (h : LinearFamily P) (g : RF) :
    LinearFamily (fun f => P (fun x => f x * g x)) := by
  constructor
  · simpa only [zero_mul] using h.zero
  · intro f f' hf hf'
    simpa only [add_mul] using h.add hf hf'
  · intro r f hf
    simpa only [mul_assoc] using h.mul r hf

theorem mul (hf : Hom m f) (hg : Hom n g) : Hom (m+n) (fun x => f x*g x) := by
  intro P h hh
  apply hf _ (left_mul h g)
  intro e he
  simp only [mul_comm (power e _)]
  apply hg _ (left_mul h (power e))
  intro d hd
  let s : Powers := (d.1+e.1,d.2.1+e.2.1,d.2.2+e.2.2)
  have hs : total s=m+n := by simp only [s,total] at *; omega
  have eq : (fun x => power d x*power e x) = power s := by
    funext x
    simp only [power,s,pow_add]
    ring
  exact eq.symm ▸ hh _ hs

theorem sum {α : Type} (S : Finset α) {g : α → RF} (h : ∀ i ∈ S, Hom n (g i)) :
    Hom n (fun x => ∑ i ∈ S, g i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero n
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi]
    exact h.1.add (ih h.2)
theorem list {α : Type} (S : List α) {g : α → RF} (h : ∀ i ∈ S, Hom n (g i)) :
    Hom n (fun x => (S.map fun i => g i x).sum) := by
  induction S with
  | nil => exact zero n
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    simp only [List.map_cons,List.sum_cons]
    exact h.1.add (ih h.2)
theorem norm : Hom 2 (fun x => ipR x x) := by
  exact sum Finset.univ (g:=fun i x => x i*x i) fun i _ => (coord i).mul (coord i)
end Hom

end
end Wave.SOS

#print axioms Wave.SOS.Hom.mul
#print axioms Wave.SOS.Hom.norm
