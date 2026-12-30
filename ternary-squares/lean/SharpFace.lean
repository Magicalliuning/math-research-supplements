import OffsetBlock

namespace HalfRuns
namespace Sharp
open Tail

theorem complement {t B J : ℕ} (hb : MirrorDigits t B) (he : 2*J+2*B+1=3^t) :
    MirrorDigits t J := by
  induction t generalizing B J with
  | zero => intro i hi;rw [show i=0 by omega];simp [Nat.mod_one]
  | succ t ih =>
    have h1 := hb 1 (by omega)
    rw [pow_succ] at he
    have h2 : B%3+J%3=1 := by omega
    have h3 : MirrorDigits t (B/3) :=
      Coupled.suffix (s:=1) (r:=t) (by rw [add_comm];exact hb)
    have h4 := ih (J:=J/3) h3 (by omega)
    rw [mirror_iff] at h4 ⊢
    intro i hi
    cases i with
    | zero => simp only [pow_zero,Nat.div_one];omega
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul]
      exact h4 i (by omega)

structure Face (t e A B C D : ℕ) : Prop where
  ord : 2≤e
  less : e<t
  low : 3^e ∣ A
  exactV : ¬3^(e+1) ∣ A
  a : 2*A<3^t
  b : 2*B<3^t
  c : 2*C<3^t
  d : D≤1
  ma : MirrorDigits t A
  mb : MirrorDigits t B
  mc : MirrorDigits t C

theorem Face.size {t e A B C D : ℕ} (h : Face t e A B C D) :
    9≤3^e ∧ 3^e≤A ∧ 2*A+3^e≤3^t ∧ 3 ∣ A := by
  have h1 := h.exactV
  rw [pow_succ'] at h1
  have hv := value_bounds h.low h1 (pow_dvd_pow 3 h.less.le) h.a
  exact ⟨Nat.pow_le_pow_right (by decide : 0<3) h.ord,hv.1,hv.2,
    (dvd_pow_self 3 (by have := h.ord;omega : e≠0)).trans h.low⟩

theorem Face.flip {t e A B C D : ℕ} (h : Face t e A B C D) :
    ∃ J : ℕ, 2*J+2*B+1=3^t ∧ Face t e A J C D := by
  have h1 := h.b
  have h2 : 3^t%2=1 := by rw [Nat.pow_mod];norm_num
  let J := 3^t/2-B
  have h3 : 2*J+2*B+1=3^t := by dsimp [J];omega
  exact ⟨J,h3,h.ord,h.less,h.low,h.exactV,h.a,by omega,h.c,h.d,h.ma,complement h.mb h3,h.mc⟩

theorem Face.line {t e A B C D : ℕ} (h : Face t e A B C D) (he : A+C=2*B) :
    A=B := binary_line h.ma h.mb h.mc (by have := h.a;omega) (by have := h.b;omega) he

theorem Face.step {t e A B C D : ℕ} (h : Face t e A B C D) (he : A+C=2*B+2) :
    (A≤B ∧ 6*B+3≤6*A+3^e) ∨ 2*B+3^e+1=2*A :=
  step_class (by have := h.ord;omega) h.less h.ma h.mb h.mc
    (by have := h.a;omega) (by have := h.b;omega) h.low h.exactV he

end Sharp
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Sharp.complement
#print axioms HalfRuns.Sharp.Face.size
#print axioms HalfRuns.Sharp.Face.flip
#print axioms HalfRuns.Sharp.Face.line
#print axioms HalfRuns.Sharp.Face.step
