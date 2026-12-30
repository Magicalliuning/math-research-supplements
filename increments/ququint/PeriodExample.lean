import Integration

/-!
# Symmetry and the increment law alone do not suffice
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy
namespace QuquintIntegrate
namespace Example

def carry (x a : ZMod 5) : ZMod 5 := if x.val+a.val ≥ 5 then 1 else 0
def B (x u v : ZMod 5) := carry (x+u) v - carry x v
def D (x u v w : ZMod 5) := B (x+w) u v - B x u v

lemma symB (x u v) : B x u v = B x v u := by revert x u v; decide
lemma bAdd (x u v w) : B x u (v+w) = B x u v + B (x+v) u w := by
  rw [symB x u (v+w),symB x u v,symB (x+v) u w]
  unfold B
  rw [add_assoc]
  ring
lemma dSwap (x u v w) : D x u v w = D x v u w := by
  rw [D,D,symB (x+w) u v,symB x u v]
lemma dLast (x u v w) : D x u v w = D x u w v := by
  rw [D,D,symB (x+w) u v,symB x u v,symB (x+v) u w,symB x u w]
  unfold B
  rw [show x+w+v=x+v+w by abel]
  ring
lemma dAdd (x u v w t) : D x u v (w+t) = D x u v w + D (x+w) u v t := by
  unfold D
  rw [add_assoc]
  ring

def field (x u v w : F2) : ZMod 5 :=
  u 0 * B (x 1) (v 1) (w 1) + v 0 * B (x 1) (u 1) (w 1) +
  w 0 * B (x 1) (u 1) (v 1) +
  (x 0+u 0+v 0+w 0) * D (x 1) (u 1) (v 1) (w 1)

theorem coherent : Coherent field := by
  constructor
  · intro x u v w
    unfold field
    rw [dSwap (x 1) (u 1) (v 1),symB (x 1) (u 1) (v 1)]
    ring
  · intro x u v w
    unfold field
    rw [dLast (x 1) (u 1) (v 1) (w 1),symB (x 1) (v 1) (w 1)]
    ring
  · intro x u v w t
    simp only [field,Pi.add_apply]
    rw [bAdd,bAdd,dAdd,D,D]
    ring

theorem left : periodSum field e f = 1 := by decide +kernel
theorem right : periodSum field f e = 0 := by decide +kernel

variable {A : Type*} [AddCommGroup A]
def embedded (a : A) (x u v w : F2) := (field x u v w).val • a

theorem five_torsion (a : A) (ha : a ≠ 0) (hz : (5:ℕ) • a = 0) :
    Coherent (embedded a) ∧ ¬ ∃ z : F2 → A, embedded a = third z := by
  have lift (x y : ZMod 5) : (x+y).val • a = x.val • a + y.val • a := by
    rw [ZMod.val_add,← add_smul]
    have h := Nat.div_add_mod (x.val+y.val) 5
    conv_rhs => rw [← h,add_smul,mul_comm 5,mul_smul,hz,smul_zero,zero_add]
  have convert_walk (i j : F2) (n : ℕ) :
      walk (embedded a 0 i j) j 0 n = (walk (field 0 i j) j 0 n).val • a := by
    induction n with
    | zero => simp [walk]
    | succ n ih => rw [walk,walk,ih,lift]; rfl
  constructor
  · constructor
    · intro x u v w
      rw [embedded,embedded,coherent.swap x u v w]
    · intro x u v w
      rw [embedded,embedded,coherent.last x u v w]
    · intro x u v w t
      rw [embedded,embedded,embedded,coherent.coc,lift]
  · rintro ⟨z,he⟩
    have t := necessary z
    rw [← he] at t
    have eq (i j) : periodSum (embedded a) i j = (periodSum field i j).val • a :=
      convert_walk i j 5
    rw [eq,eq,left,right] at t
    exact ha (by simpa only [show (1:ZMod 5).val=1 by decide,ZMod.val_zero,one_smul,zero_smul] using t)
end Example
end QuquintIntegrate
