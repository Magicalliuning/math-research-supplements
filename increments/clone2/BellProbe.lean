import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Same proper marginals and same endpoint vectors, different simultaneous Bell scores.
The response unitaries are all identities. -/
noncomputable section
namespace Clone2.Probe
open Matrix
open scoped ComplexOrder

abbrev Bit := Fin 2
abbrev Word := Bit × Bit
abbrev Reg (A : Type) := Bit × Bit × A
abbrev Idx (A B : Type) := Word × Reg A × Reg B
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (a : A) (b : B)

def u : Idx A B := ((0,0),(0,0,a),(0,0,b))
def v : Idx A B := ((1,1),(1,0,a),(0,1,b))

def phase (p : Bool) : ℂ := if p then 1 else -1
def psi (p : Bool) (i : Idx A B) : ℂ :=
  (if i = u a b then 1 else 0) + if i = v a b then phase p else 0

def rho (p : Bool) : Matrix (Idx A B) (Idx A B) ℂ :=
  (1/2:ℝ) • vecMulVec (psi a b p) (star (psi a b p))

def control (x : Word) (i : Idx A B) : Word :=
  (if x.1 = 0 then i.2.1.1 else i.2.2.1, if x.2 = 0 then i.2.1.2.1 else i.2.2.2.1)

def idle (x : Word) (i : Idx A B) : Word :=
  (if x.1 = 0 then i.2.2.1 else i.2.1.1, if x.2 = 0 then i.2.2.2.1 else i.2.1.2.1)

def test (x : Word) : Matrix (Idx A B) (Idx A B) ℂ :=
  fun i k => if i.1 = control x i ∧ k.1 = control x k ∧ idle x i = idle x k ∧
    i.2.1.2.2 = k.2.1.2.2 ∧ i.2.2.2.2 = k.2.2.2.2 then 1/4 else 0

def win (p : Bool) : ℂ :=
  (1/4) * ∑ x : Word, (test x * rho a b p).trace

theorem positive (p : Bool) : (rho a b p).PosSemidef := by
  exact (posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℝ) ≤ 1/2)

theorem on_psi (T : Matrix (Idx A B) (Idx A B) ℂ) (p : Bool) (i : Idx A B) :
    (T *ᵥ psi a b p) i = T i (u a b) + T i (v a b)*phase p := by
  simp [mulVec,dotProduct,psi,mul_add,mul_ite,Finset.sum_add_distrib]

theorem trace_pair (T : Matrix (Idx A B) (Idx A B) ℂ) (p : Bool) :
    (T * rho a b p).trace =
      ((T (u a b) (u a b) + T (u a b) (v a b)*phase p) +
        (T (v a b) (u a b) + T (v a b) (v a b)*phase p)*phase p) / 2 := by
  rw [rho,Matrix.mul_smul,mul_vecMulVec,trace_smul,trace_vecMulVec]
  simp only [dotProduct,on_psi,Pi.star_apply]
  cases p <;> simp [psi,phase,apply_ite star,mul_add,mul_ite,Finset.sum_add_distrib,
    Complex.real_smul] <;> ring

theorem trace_one (p : Bool) : (rho a b p).trace = 1 := by
  have h := trace_pair a b 1 p
  cases p <;> simpa [one_apply,phase,u,v] using h

omit [Fintype A] [Fintype B] in
theorem common_entry (i j : Idx A B)
    (h : i.1 = j.1 ∨ i.2.1 = j.2.1 ∨ i.2.2 = j.2.2) :
    rho a b true i j = rho a b false i j := by
  have h1 : i = u a b → j ≠ v a b := by
    rintro rfl rfl
    simp [u,v] at h
  have h2 : i = v a b → j ≠ u a b := by
    rintro rfl rfl
    simp [u,v] at h
  simp only [rho,Matrix.smul_apply,vecMulVec_apply,Pi.star_apply,psi,phase]
  split_ifs <;> simp_all

theorem endpoints (x : Word) (hx : x = (0,0) ∨ x = (1,1)) :
    test x *ᵥ psi a b true = test x *ᵥ psi a b false := by
  funext i
  rw [on_psi,on_psi]
  rcases hx with rfl|rfl <;> simp [test,v,control]

theorem outcomes (x : Word) (p : Bool) :
    (test x * rho a b p).trace =
      if x = (0,1) then (if p then 1/2 else 0) else 1/8 := by
  rw [trace_pair]
  obtain ⟨i,j⟩ := x
  fin_cases i <;> fin_cases j <;> cases p <;> norm_num [test,control,idle,u,v,phase]

theorem different : win a b true = 7/32 ∧ win a b false = 3/32 := by
  norm_num [win,outcomes,Fintype.sum_prod_type,Fin.sum_univ_two]

end Clone2.Probe

noncomputable section
namespace Clone2.Probe
open Matrix
open scoped ComplexOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (a : A) (b : B)

/-- Each of the three possible two-party reductions is identical. -/
theorem same_marginals :
    (∀ (r s : Word) (i j : Reg A), (∑ k : Reg B, rho a b true (r,i,k) (s,j,k)) =
      ∑ k : Reg B, rho a b false (r,i,k) (s,j,k)) ∧
    (∀ (r s : Word) (i j : Reg B), (∑ k : Reg A, rho a b true (r,k,i) (s,k,j)) =
      ∑ k : Reg A, rho a b false (r,k,i) (s,k,j)) ∧
    (∀ (i j : Reg A) (k l : Reg B), (∑ r : Word, rho a b true (r,i,k) (r,j,l)) =
      ∑ r : Word, rho a b false (r,i,k) (r,j,l)) := by
  refine ⟨fun _ _ _ _ => Finset.sum_congr rfl (fun k _ => common_entry a b _ _ (.inr (.inr rfl))),
    fun _ _ _ _ => Finset.sum_congr rfl (fun k _ => common_entry a b _ _ (.inr (.inl rfl))),
    fun _ _ _ _ => Finset.sum_congr rfl (fun r _ => common_entry a b _ _ (.inl rfl))⟩

omit [Fintype A] [Fintype B] in
theorem coherence : rho a b true (u a b) (v a b) = 1/2 ∧
    rho a b false (u a b) (v a b) = -1/2 := by
  norm_num [rho,vecMulVec_apply,psi,u,v,phase,Complex.real_smul]

omit [Fintype A] [Fintype B] in
theorem joint_entry : test (0,1) (u a b) (v a b) = 1/4 :=
  by simp [test,control,idle,u,v]

/-- Any statistic computed solely from these two vectors agrees at the two inputs. -/
theorem endpoint_statistic {T : Type} (f : (Idx A B → ℂ) → (Idx A B → ℂ) → T) :
    f (test (0,0) *ᵥ psi a b true) (test (1,1) *ᵥ psi a b true) =
    f (test (0,0) *ᵥ psi a b false) (test (1,1) *ᵥ psi a b false) := by
  rw [endpoints a b (0,0) (Or.inl rfl),endpoints a b (1,1) (Or.inr rfl)]

end Clone2.Probe
