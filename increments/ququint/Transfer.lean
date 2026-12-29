import PhaseRecovery

/-!
# Exact change of energy outside a measured set of shifts
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
-/
namespace PhaseBudget
open Finset
noncomputable section
variable {G : Type*} [AddCommGroup G]

lemma face_swap (z : G → ℂ) (u w x : G) : face z u w x = face z w u x := by
  unfold face
  rw [show x+w+u=x+u+w by abel]
  ring

lemma measured {M : Finset G} {m : G → ℝ} {p q : G → ℂ} (h : EdgeData M m p q)
    (u w x) (huw : u ∈ M ∨ w ∈ M) :
    face (amp m p) u w x = face (amp m q) u w x := by
  have e (a b) (ha : a ∈ M) : face (amp m p) a b x = face (amp m q) a b x := by
    have step (z : G → ℂ) : face z a b x =
        (star (z (x+b+a))*z (x+b)) * star (star (z (x+a))*z x) := by
      simp only [face,star_mul,star_star]; ring
    rw [step,step,h a ha (x+b), h a ha x]
  rcases huw with h₁|h₂
  · exact e u w h₁
  · rw [face_swap,face_swap (amp m q),e w u h₂]

variable [Fintype G] [DecidableEq G]

theorem transfer (U M : Finset G) {m : G → ℝ} {p q : G → ℂ} (h : EdgeData M m p q) :
    energy U (amp m p) - energy U (amp m q) =
      energy (U \ M) (amp m p) - energy (U \ M) (amp m q) := by
  let E := fun (z : G → ℂ) (u w : G) => ‖∑ x, face (amp m z) u w x‖^2
  let D := fun u w => E p u w - E q u w
  have zero (u w) (hu : u ∈ M ∨ w ∈ M) : D u w = 0 := by
    unfold D E
    simp_rw [fun x => measured h u w x hu]
    rw [sub_self]
  have cut (f : G → ℝ) (he : ∀ x ∈ M, f x = 0) :
      (∑ x ∈ U, f x) = ∑ x ∈ U \ M, f x := by
    symm
    apply sum_subset sdiff_subset
    intro x hx nh
    exact he x (by by_contra e; exact nh (mem_sdiff.mpr ⟨hx,e⟩))
  unfold energy
  simp only [← sum_sub_distrib]
  change (∑ u ∈ U, ∑ w ∈ U, D u w) = ∑ u ∈ U \ M, ∑ w ∈ U \ M, D u w
  rw [cut (fun u => ∑ w ∈ U, D u w) (fun u hu => sum_eq_zero fun w _ => zero u w (Or.inl hu))]
  exact sum_congr rfl fun u _ => cut (D u) (fun w hw => zero u w (Or.inr hw))

theorem comparison (U M : Finset G) {m : G → ℝ} {p q : G → ℂ}
    (hp : UnitField p) (hq : UnitField q) (h : EdgeData M m p q) (k : ℝ) :
    k ≤ energy U (amp m q) ↔
      loss (U \ M) m q - loss (U \ M) m p ≤ 2*(energy U (amp m p) - k) := by
  rw [formula _ _ hq,formula _ _ hp]
  have ht := transfer U M h
  constructor <;> intro e <;> linarith only [ht,e]

theorem remove_measured (U M : Finset G) (m : G → ℝ) :
    Determines U M m ↔ Determines (U \ M) M m := by
  constructor
  · intro h p q hp hq he
    exact sub_eq_zero.mp ((transfer U M he).symm.trans (sub_eq_zero.mpr (h p q hp hq he)))
  · intro h p q hp hq he
    exact sub_eq_zero.mp ((transfer U M he).trans (sub_eq_zero.mpr (h p q hp hq he)))
end
end PhaseBudget
