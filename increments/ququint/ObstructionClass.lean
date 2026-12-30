import PeriodExample

/-!
# The obstruction group is exactly the five-torsion of the coefficient group
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
namespace QuquintIntegrate
variable {A : Type*} [AddCommGroup A] {S T : F2 → F2 → F2 → F2 → A}
def defect (S : F2 → F2 → F2 → F2 → A) :=
  periodSum S e f - periodSum S f e

lemma coherent_sub (hs : Coherent S) (ht : Coherent T) : Coherent (S-T) := by
  constructor
  · intro x u v w
    simp only [Pi.sub_apply]
    rw [hs.swap x u, ht.swap x u]
  · intro x u v w
    simp only [Pi.sub_apply]
    rw [hs.last x u v w,ht.last x u v w]
  · intro x u v w t
    simp only [Pi.sub_apply]
    rw [hs.coc,ht.coc]
    abel

lemma walk_sub (a b : F2 → A) (u x) (n : ℕ) :
    walk (a-b) u x n = walk a u x n - walk b u x n := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk,walk,walk,ih,Pi.sub_apply]
    abel

lemma defect_sub (S T : F2 → F2 → F2 → F2 → A) :
    defect (S-T) = defect S - defect T := by
  have sub (i j) : periodSum (S-T) i j = periodSum S i j - periodSum T i j :=
    walk_sub _ _ _ _ _
  rw [defect,sub,sub]
  unfold defect
  abel

theorem torsion (div : DivFive A) (h : Coherent S) : (5:ℕ) • defect S = 0 := by
  obtain ⟨a,ha⟩ := liftPair div h e
  obtain ⟨b,hb⟩ := liftPair div h f
  have comm (x : F2) : (b (x+e) - b x) - (a (x+f) - a x) = b e - a f := by
    rw [hb x e,ha x f,h.last 0 f x e,h.swap 0 f e,h.last 0 e f x]
    abel
  have z (g : F2 → A) (u : F2) : (∑ x, (g (x+u) - g x)) = 0 := by
    rw [sum_sub_distrib,sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.addRight u) _ _ fun x => rfl
  have eq := sum_congr (s₁ := (univ : Finset F2)) rfl fun x _ => comm x
  rw [sum_sub_distrib,z,z,sub_zero,sum_const,card_univ,
      show Fintype.card F2=25 by simp [F2,ZMod.card]] at eq
  rw [defect,period_eq h ha,period_eq h hb,neg_sub_neg,← smul_sub,← mul_smul]
  exact eq.symm

lemma sample (a : A) (hz : (5:ℕ) • a = 0) :
    Coherent (Example.embedded a) ∧ defect (Example.embedded a) = a := by
  have lift (x y : ZMod 5) : (x+y).val • a = x.val • a + y.val • a := by
    rw [ZMod.val_add,← add_smul]
    have k := Nat.div_add_mod (x.val+y.val) 5
    conv_rhs => rw [← k,add_smul,mul_comm 5,mul_smul,hz,smul_zero,zero_add]
  constructor
  · constructor
    · intro x u v w
      rw [Example.embedded,Example.embedded,Example.coherent.swap x u v w]
    · intro x u v w
      rw [Example.embedded,Example.embedded,Example.coherent.last x u v w]
    · intro x u v w t
      rw [Example.embedded,Example.embedded,Example.embedded,Example.coherent.coc,lift]
  · have hw (i j) (n : ℕ) :
        walk (Example.embedded a 0 i j) j 0 n =
          (walk (Example.field 0 i j) j 0 n).val • a := by
      induction n with
      | zero => simp [walk]
      | succ n ih => rw [walk,walk,ih,lift]; rfl
    have h (i j) : periodSum (Example.embedded a) i j =
        (periodSum Example.field i j).val • a := hw i j 5
    rw [defect,h,h,Example.left,Example.right,show (1:ZMod 5).val=1 by decide,
      ZMod.val_zero,zero_smul,one_smul,sub_zero]

theorem class_iff (div : DivFive A) (hs : Coherent S) (ht : Coherent T) :
    (∃ z, S - T = third z) ↔ defect S = defect T := by
  have h := coherent_sub hs ht
  rw [criterion div, and_iff_right h]
  have hz : (defect S = defect T) ↔ defect (S-T) = 0 := by rw [defect_sub,sub_eq_zero]
  rw [hz]
  exact sub_eq_zero.symm

theorem classification (div : DivFive A) (hs : Coherent S) :
    ∃! a : A, (5:ℕ) • a = 0 ∧ ∃ z, S - Example.embedded a = third z := by
  have e := torsion div hs
  obtain ⟨h,c⟩ := sample _ e
  refine ⟨defect S,⟨e,(class_iff div hs h).mpr c.symm⟩,?_⟩
  rintro a ⟨ha,hz⟩
  obtain ⟨h',c'⟩ := sample _ ha
  exact (((class_iff div hs h').mp hz).trans c').symm
end QuquintIntegrate
