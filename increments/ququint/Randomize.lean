import MaskTest

/-!
# Exact averaging by fifth roots on unmeasured components
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
-/
namespace PhaseBudget
open Finset
noncomputable section
variable {G : Type*} [AddCommGroup G]

def Balanced (M : Finset G) (m : G → ℝ) (u w x y : G) :=
  ∀ f : G → Bool, Allowed M m f →
    (word u w x y).countP f = (word u w y x).countP f

lemma fixed {M : Finset G} {m : G → ℝ} {u w x y : G} (h : Balanced M m u w x y)
    {b : G → ℂ} (hb : UnitField b) (hf : Free M m b) : face b u w x = face b u w y := by
  classical
  apply (face_eq_iff hb u w x y).mpr
  apply List.Perm.prod_eq
  rw [List.perm_iff_count]
  intro c
  let f := fun s => b s == c
  have hc : Allowed M m f := by
    intro i hi j hj hk
    unfold f
    rw [hf i hi j hj hk]
  rw [List.count_eq_countP,List.count_eq_countP,List.countP_map,List.countP_map]
  exact h f hc

def Rot (M : Finset G) (m : G → ℝ) : AddSubgroup (G → ZMod 5) where
  carrier := {a | ∀ u ∈ M, ∀ x, m x ≠ 0 → m (x+u) ≠ 0 → a (x+u) = a x}
  add_mem' := by
    intro a b ha hb u hu x hx hy
    simp only [Pi.add_apply,ha u hu x hx hy,hb u hu x hx hy]
  zero_mem' := by intro u _ x _ _; rfl
  neg_mem' := by
    intro a ha u hu x hx hy
    simp only [Pi.neg_apply,ha u hu x hx hy]

def root5 := Complex.exp (2 * ↑Real.pi * Complex.I / (↑(5:ℕ) : ℂ))
lemma primitive : IsPrimitiveRoot root5 5 := Complex.isPrimitiveRoot_exp 5 (by decide)

variable {M : Finset G} {m : G → ℝ}

def phase (a : Rot M m) (x : G) := root5 ^ (a.val x).val

lemma phase_unit (a : Rot M m) : UnitField (phase a) := by
  intro x
  rw [phase,norm_pow,primitive.norm'_eq_one (by decide),one_pow]

lemma phase_free (a : Rot M m) : Free M m (phase a) := by
  intro u hu x hx hy
  have h : a.val (x+u) = a.val x := a.property u hu x hx hy
  simp only [phase,h]

lemma phase_add (a b : Rot M m) :
    phase (a+b) = fun x => phase a x * phase b x := by
  funext x
  change root5 ^ (a.val x + b.val x).val = root5 ^ (a.val x).val * root5 ^ (b.val x).val
  rw [ZMod.val_add,← pow_add]
  have he := Nat.div_add_mod ((a.val x).val + (b.val x).val) 5
  conv_rhs => rw [← he,pow_add,pow_mul,primitive.pow_eq_one,one_pow,one_mul]

def character (u w x y : G) (a : Rot M m) :=
  face (phase a) u w x * star (face (phase a) u w y)

lemma char_mul (u w x y : G) (a b : Rot M m) :
    character u w x y (a+b) = character u w x y a * character u w x y b := by
  unfold character
  rw [phase_add,face_mul,face_mul,star_mul]
  ring

lemma separates {u w x y : G} (h : ¬Balanced M m u w x y) :
    ∃ a : Rot M m, character u w x y a ≠ 1 := by
  unfold Balanced at h
  push Not at h
  obtain ⟨f,hf,he⟩ := h
  let a : Rot M m := ⟨fun s => if f s then 1 else 0,by
    intro i hi j hj hk
    simp only [hf i hi j hj hk]⟩
  have pe : phase a = paint root5 f := by
    funext s
    change root5 ^ (if f s then (1:ZMod 5) else 0).val = _
    by_cases hh : f s
    · simp [paint,hh,show (1 : ZMod 5).val = 1 by decide]
    · simp [paint,hh]
  refine ⟨a,fun hh => he ?_⟩
  have hx : face (phase a) u w x = face (phase a) u w y := by
    have ne : star (face (phase a) u w y) ≠ 0 := by
      apply star_ne_zero.mpr
      exact norm_ne_zero_iff.mp (by rw [face_norm (phase_unit a)]; norm_num)
    exact mul_right_cancel₀ ne (hh.trans (cancel (face_norm (phase_unit a) u w y)).symm)
  have q := (face_eq_iff (phase_unit a) u w x y).mp hx
  rw [pe,paint_prod,paint_prod] at q
  have lt (i j) : (word u w i j).countP f < 5 :=
    lt_of_le_of_lt List.countP_le_length (by simp [word])
  exact primitive.pow_inj (lt x y) (lt y x) q

variable [Fintype G]
instance rotFin (M : Finset G) (m : G → ℝ) : Fintype (Rot M m) :=
  Fintype.ofFinite _

theorem orthogonal {u w x y : G} (h : ¬Balanced M m u w x y) :
    (∑ a : Rot M m, character u w x y a) = 0 := by
  obtain ⟨a,ha⟩ := separates h
  have e : (∑ b : Rot M m, character u w x y b) * character u w x y a =
      ∑ b : Rot M m, character u w x y b := by
    rw [sum_mul]
    exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun b => (char_mul u w x y b a).symm
  exact (mul_eq_zero.mp (show (∑ b : Rot M m, character u w x y b) *
    (character u w x y a - 1) = 0 by rw [mul_sub,e,mul_one,sub_self])).resolve_right
      (sub_ne_zero.mpr ha)

end
end PhaseBudget
