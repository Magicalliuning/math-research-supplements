import TwistRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A bundle contributes x possible states, exactly one of which is closed.
Multiplying adjacent x's merges two runs. Splitting a path closes the old
run and requires at least one open anchor in it. -/
namespace OMA.S_half_connected_spanning_subgraphs.Twist
open Matrix

def chain (u : ℤ) : List ℤ → ℤ
  | [] => u - 1
  | x :: xs => chain (u*x) xs + (u*x-1)*chain 1 xs

def circle (u : ℤ) : List ℤ → ℤ
  | [] => u - 1
  | x :: xs => circle (u*x) xs + chain 1 (xs ++ [u*x])

def spool (u : ℤ) : M := !![u,u-1;0,1]
def slit : M := !![0,0;1,0]
def layer (x : ℤ) := spool x + spool x * slit
def layers (xs : List ℤ) : M := (xs.map layer).prod

@[simp] lemma spool_one : spool 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spool]
@[simp] lemma layers_nil : layers [] = 1 := by simp [layers]
@[simp] lemma layers_cons (x : ℤ) (xs : List ℤ) :
    layers (x :: xs) = layer x * layers xs := by simp [layers]
lemma layers_append (x y : List ℤ) : layers (x++y) = layers x * layers y := by
  simp [layers]
lemma merge (x y : ℤ) : spool x * spool y = spool (x*y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spool]
  ring

lemma slit_zero : slit * slit = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slit]

lemma slit_trace (x : ℤ) (A : M) :
    (spool x * slit * A * slit).trace = (x-1) * (A * slit).trace := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  simp [spool,slit]

lemma layer_mul (u x : ℤ) (a : M) :
    spool u * (layer x * a) = spool (u*x)*a + spool (u*x)*slit*a := by
  rw [← mul_assoc,layer,mul_add,← mul_assoc,merge,add_mul]

theorem chain_eq (u : ℤ) (xs : List ℤ) :
    chain u xs = (spool u * layers xs * slit).trace := by
  induction xs generalizing u with
  | nil => simp [chain,Matrix.trace_fin_two,spool,slit]
  | cons x xs ih =>
    rw [chain,ih,ih,layers_cons,layer_mul,add_mul,Matrix.trace_add,slit_trace,spool_one,one_mul]

theorem circle_eq (u : ℤ) (xs : List ℤ) :
    circle u xs = (spool u * layers xs).trace - 2 := by
  induction xs generalizing u with
  | nil => simp [circle,Matrix.trace_fin_two,spool]; ring
  | cons x xs ih =>
    rw [circle,ih,chain_eq,layers_append,layers_cons,layers_nil,mul_one,spool_one,
      one_mul,mul_assoc,layer,add_mul,mul_assoc,slit_zero,mul_zero,add_zero,
      layers_cons,layer_mul,Matrix.trace_add,Matrix.trace_mul_comm (layers xs) (spool (u*x)*slit)]
    ring

theorem layer_matrix (x : ℤ) : layer x = !![2*x-1,x-1;1,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [layer,spool,slit]
  ring

theorem det_layers (xs : List ℤ) : (layers xs).det = xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : (layer x).det = x := by
      rw [layer_matrix, Matrix.det_fin_two]
      simp
      ring
    rw [layers_cons,Matrix.det_mul,ih,hx,List.prod_cons]

lemma trace_square (A : M) : (A*A).trace = A.trace^2-2*A.det := by
  simp [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two]
  ring

/-- Twisted double ring versus two separate rings, with arbitrary bundles. -/
theorem double_gain (xs : List ℤ) :
    circle 1 (xs++xs) - circle 1 xs ^ 2 = 4 * circle 1 xs + 2 - 2*xs.prod := by
  rw [circle_eq,circle_eq,spool_one,one_mul,one_mul,layers_append,trace_square,det_layers]
  ring

#print axioms chain_eq
#print axioms circle_eq
#print axioms double_gain
end OMA.S_half_connected_spanning_subgraphs.Twist
