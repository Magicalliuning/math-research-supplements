import PhaseBudget

/-!
# When do a magnitude array and measured edge products determine the energy?
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace PhaseBudget
open Finset
noncomputable section
variable {G : Type*} [AddCommGroup G]

def EdgeData (M : Finset G) (m : G → ℝ) (p q : G → ℂ) :=
  ∀ u ∈ M, ∀ x, star (amp m p (x+u)) * amp m p x =
    star (amp m q (x+u)) * amp m q x

def Free (M : Finset G) (m : G → ℝ) (b : G → ℂ) :=
  ∀ u ∈ M, ∀ x, m x ≠ 0 → m (x+u) ≠ 0 → b (x+u) = b x

lemma cancel {z : ℂ} (hz : ‖z‖=1) : z * star z = 1 := by
  rw [Complex.star_def,Complex.mul_conj',hz]
  simp

omit [AddCommGroup G] in
lemma ratio_unit {p q : G → ℂ} (hp : UnitField p) (hq : UnitField q) :
    UnitField (fun x => q x * star (p x)) := by
  intro x
  rw [norm_mul,norm_star,hq,hp,one_mul]

lemma free_iff (M : Finset G) (m : G → ℝ) {p b : G → ℂ} (hp : UnitField p)
    (hb : UnitField b) : EdgeData M m p (fun x => p x * b x) ↔ Free M m b := by
  have eq (x u : G) :
      star (amp m (fun y => p y * b y) (x+u)) * amp m (fun y => p y * b y) x =
      (star (amp m p (x+u)) * amp m p x) * (b x * star (b (x+u))) := by
    simp only [amp,star_mul]
    ring
  constructor
  · intro h u hu x hx hy
    have e := h u hu x
    rw [eq] at e
    have nz (a) (ha : m a ≠ 0) : amp m p a ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr ha)
        (norm_ne_zero_iff.mp (by rw [hp]; norm_num))
    have ne := mul_ne_zero (star_ne_zero.mpr (nz _ hy)) (nz _ hx)
    have h1 : 1 = b x * star (b (x+u)) := mul_left_cancel₀ ne (by rwa [mul_one])
    apply mul_right_cancel₀ (star_ne_zero.mpr
      (show b (x+u) ≠ 0 from norm_ne_zero_iff.mp (by rw [hb]; norm_num)))
    exact (cancel (hb _)).trans h1
  · intro h u hu x
    rw [eq]
    by_cases hx : m x = 0
    · simp [amp,hx]
    by_cases hy : m (x+u) = 0
    · simp [amp,hy]
    rw [h u hu x hx hy,cancel (hb _),mul_one]

lemma face_mul (p b : G → ℂ) (u w x) :
    face (fun y => p y * b y) u w x = face p u w x * face b u w x := by
  simp only [face,star_mul]
  ring

variable [Fintype G]

lemma keep_loss {U : Finset G} {m : G → ℝ} {b : G → ℂ}
    (hb : UnitField b) (h : Parallel U m b) (p : G → ℂ) :
    loss U m (fun y => p y * b y) = loss U m p := by
  refine sum_congr rfl fun u hu => sum_congr rfl fun w hw =>
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hx : mass m u w x = 0
  · simp [hx]
  by_cases hy : mass m u w y = 0
  · simp [hy]
  rw [face_mul,face_mul,h u hu w hw x y hx hy,← sub_mul,norm_mul,face_norm hb, mul_one]

def Determines (U M : Finset G) (m : G → ℝ) :=
  ∀ p q, UnitField p → UnitField q → EdgeData M m p q →
    energy U (amp m p) = energy U (amp m q)

theorem determines_iff (U M : Finset G) {m : G → ℝ} (hm : ∀ x, 0 ≤ m x) :
    Determines U M m ↔ ∀ b, UnitField b → Free M m b → Parallel U m b := by
  constructor
  · intro e b hb h
    have ho : UnitField (1 : G → ℂ) := fun x => by simp
    have hd := (free_iff M m ho hb).mpr h
    simp only [Pi.one_apply, one_mul] at hd
    have he := e 1 b ho hb hd
    apply (zero_iff U hm b).mp
    rw [formula U m hb,he,sub_self,mul_zero]
  · intro h p q hp hq he
    let b := fun x => q x * star (p x)
    have hb : UnitField b := ratio_unit hp hq
    have eq : (fun x => p x * b x) = q := by
      funext x
      unfold b
      rw [mul_left_comm,cancel (hp x),mul_one]
    have f : Free M m b := (free_iff M m hp hb).mp (by rwa [eq])
    have k := keep_loss hb (h b hb f) p
    rw [eq, formula U m hq, formula U m hp] at k
    linarith

/-- Connected support is sufficient. The premise is the constant-on-components
property for all test functions, so no ambient graph structure is needed. -/
theorem byConnectivity (U M : Finset G) {m : G → ℝ} (hm : ∀ x, 0 ≤ m x)
    (hc : ∀ b, UnitField b → Free M m b → ∃ c, ∀ x, m x ≠ 0 → b x = c) :
    Determines U M m := by
  rw [determines_iff U M hm]
  intro b hb hf u hu w hw x y hx hy
  obtain ⟨c,he⟩ := hc b hb hf
  have e (z : G) (hz : mass m u w z ≠ 0) :
      face b u w z = star c * c * (c * star c) := by
    simp only [mass,mul_ne_zero_iff] at hz
    rw [face,he _ hz.1.1,he _ hz.1.2,he _ hz.2.1,he _ hz.2.2]
  exact (e x hx).trans (e y hy).symm
end
end PhaseBudget
