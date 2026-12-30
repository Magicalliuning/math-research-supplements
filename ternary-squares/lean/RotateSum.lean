import InverseZero

namespace HalfRuns
namespace Cyclic
open Inverse

def value (X : ℕ) (i : ℕ) := X/3^i%3

theorem value_repr (X u : ℕ) : Inverse.repr (value X) u=X%3^u := by
  induction u with
  | zero => simp [Inverse.repr,Nat.mod_one]
  | succ u ih =>
    rw [Inverse.repr,ih,two_chunks]
    rfl

theorem glue (f : ℕ → ℕ) (t u : ℕ) :
    Inverse.repr f (t+u)=Inverse.repr f t+3^t*Inverse.repr (fun i => f (i+t)) u := by
  induction u with
  | zero => simp [Inverse.repr]
  | succ u ih =>
    rw [← add_assoc,Inverse.repr,ih,pow_add,Inverse.repr,add_comm t u]
    ring

theorem weighted {f g : ℕ → ℕ} {u : ℕ} (h : ∀ i<u, f i=g i) :
    Inverse.repr f u=Inverse.repr g u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [Inverse.repr,Inverse.repr,ih (fun i hi => h i (by omega)),h u (by omega)]

theorem add (f g : ℕ → ℕ) (u : ℕ) :
    Inverse.repr (fun i => f i+g i) u=Inverse.repr f u+Inverse.repr g u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [Inverse.repr,Inverse.repr,Inverse.repr,ih,mul_add]
    omega

theorem unit (j u : ℕ) : Inverse.repr (Cross.one j) u=if j<u then 3^j else 0 := by
  induction u with
  | zero => rw [Inverse.repr,if_neg (by omega)]
  | succ u ih =>
    rw [Inverse.repr,ih,show Cross.one j u=(if u=j then 1 else 0) by rfl]
    split_ifs <;> first | omega | subst u;simp

theorem geom (u : ℕ) : 2*Inverse.repr (fun _ => 1) u+1=3^u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [Inverse.repr,mul_one,pow_succ]
    omega

theorem rotate {f : ℕ → ℕ} {t u : ℕ} (hg : ∀ i<t, f (i+u)=f i) :
    3^t*Inverse.repr (fun i => f (i+t)) u ≡ Inverse.repr f u [MOD 3^u-1] := by
  have he := weighted (f:=fun i => f (i+u)) (g:=f) hg
  have h1 := glue f t u
  have h2 := glue f u t
  rw [add_comm u t,he] at h2
  have ht : 1≤3^u := Nat.succ_le_of_lt (by positivity)
  have hh : 3^t*Inverse.repr (fun i => f (i+t)) u=Inverse.repr f u+(3^u-1)*Inverse.repr f t := by
    rw [Nat.sub_mul,one_mul]
    have h3 := Nat.mul_le_mul_right (Inverse.repr f t) ht
    omega
  rw [hh]
  exact Nat.add_mul_mod_self_left _ _ _

end Cyclic
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cyclic.value_repr
#print axioms HalfRuns.Cyclic.glue
#print axioms HalfRuns.Cyclic.weighted
#print axioms HalfRuns.Cyclic.add
#print axioms HalfRuns.Cyclic.unit
#print axioms HalfRuns.Cyclic.geom
#print axioms HalfRuns.Cyclic.rotate
