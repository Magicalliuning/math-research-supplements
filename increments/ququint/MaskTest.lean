import PhaseRecovery

/-!
# Finite binary masks detect every energy ambiguity
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace PhaseBudget
noncomputable section
variable {G : Type*} [AddCommGroup G]

def word (u w x y : G) : List G := [x+w,x+u,y+w+u,y]

lemma face_product {b : G → ℂ} (hb : UnitField b) (u w x y : G) :
    face b u w x * (b (x+w+u) * b x * (b (y+w+u) * b y)) =
      ((word u w x y).map b).prod := by
  simp only [face,word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
  calc
    _ = (b (x+w+u) * star (b (x+w+u))) * (b x * star (b x)) *
        (b (x+w) * (b (x+u) * (b (y+w+u) * (b y * 1)))) := by ring
    _ = _ := by rw [cancel (hb _),cancel (hb _),one_mul,one_mul]

lemma face_eq_iff {b : G → ℂ} (hb : UnitField b) (u w x y : G) :
    face b u w x = face b u w y ↔
    ((word u w x y).map b).prod = ((word u w y x).map b).prod := by
  rw [← face_product hb,← face_product hb, mul_comm (b (y+w+u) * b y) (b (x+w+u) * b x)]
  have hn (s) : b s ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; norm_num)
  exact (mul_left_inj' (mul_ne_zero (mul_ne_zero (hn _) (hn _))
    (mul_ne_zero (hn _) (hn _)))).symm

def Allowed (M : Finset G) (m : G → ℝ) (f : G → Bool) : Prop :=
  ∀ u ∈ M, ∀ x, m x ≠ 0 → m (x+u) ≠ 0 → f (x+u) = f x

def MaskTest (U M : Finset G) (m : G → ℝ) : Prop :=
  ∀ f : G → Bool, Allowed M m f → ∀ u ∈ U, ∀ w ∈ U,
    ∀ x y, mass m u w x ≠ 0 → mass m u w y ≠ 0 →
    (word u w x y).countP f = (word u w y x).countP f

def paint {α : Type*} (ζ : ℂ) (f : α → Bool) (x : α) : ℂ :=
  if f x then ζ else 1

lemma paint_prod {α : Type*} (ζ : ℂ) (f : α → Bool) (l : List α) :
    (l.map (paint ζ f)).prod = ζ ^ l.countP f := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases h : f x
    · simp [paint,h,← ih,pow_succ,mul_comm]
    · simp [paint,h,← ih]

variable [Fintype G]

theorem finite_iff (U M : Finset G) {m : G → ℝ} (hm : ∀ x, 0 ≤ m x) :
    Determines U M m ↔ MaskTest U M m := by
  rw [determines_iff U M hm]
  constructor
  · intro h f hf u hu w hw x y hx hy
    let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / (↑(5:ℕ) : ℂ))
    have hz : IsPrimitiveRoot ζ 5 := Complex.isPrimitiveRoot_exp 5 (by decide)
    have hb : UnitField (paint ζ f) := by
      intro i
      unfold paint
      split
      · exact hz.norm'_eq_one (by decide)
      · exact norm_one
    have he : Free M m (paint ζ f) := by
      intro i hi j hj hk
      simp only [paint,hf i hi j hj hk]
    have e := (face_eq_iff hb u w x y).mp (h _ hb he u hu w hw x y hx hy)
    rw [paint_prod,paint_prod] at e
    have lt (i j) : (word u w i j).countP f < 5 :=
      lt_of_le_of_lt List.countP_le_length (by simp [word])
    exact hz.pow_inj (lt x y) (lt y x) e
  · intro h b hb hf u hu w hw x y hx hy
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
    exact h f hc u hu w hw x y hx hy
end
end PhaseBudget
