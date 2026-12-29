import Harmonic

/-!
# A fifth-order rotation on parallel lines
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit QuquintCycle
namespace QuquintCircle
noncomputable section

def weight (x : ZMod 5) : ℤ :=
  if x = 0 then 0 else if x = 1 ∨ x = -1 then 1 else -1

def mode (x a b : ZMod 5) :=
  -weight (x+b+a) + weight (x+b) + weight (x+a) + -weight x

lemma resonance (x y a b : ZMod 5) :
    mode x a b - mode y a b = 0 ∨ mode x a b - mode y a b = 5 ∨
    mode x a b - mode y a b = -5 := by
  have hw : ∀ s : ZMod 5, (weight s : ZMod 5) = s^2 := by decide
  have bound : ∀ s : ZMod 5, -1 ≤ weight s ∧ weight s ≤ 1 := by decide
  have e : (5:ℤ) ∣ mode x a b - mode y a b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    unfold mode
    push_cast
    simp_rw [hw]
    ring
  have hm (s) : -4 ≤ mode s a b ∧ mode s a b ≤ 4 := by
    unfold mode
    have := bound s
    have h1 := bound (s+b+a)
    have h2 := bound (s+b)
    have h3 := bound (s+a)
    omega
  have h1 := hm x
  have h2 := hm y
  omega

def turn (l : F2 → ZMod 5) (z : ℂ) (ψ : F2 → ℂ) (x : F2) :=
  ψ x * z ^ weight (l x)

lemma turn_norm (l : F2 → ZMod 5) {z : ℂ} (hz : ‖z‖ = 1) (ψ : F2 → ℂ) (x : F2) :
    ‖turn l z ψ x‖ = ‖ψ x‖ := by simp [turn, norm_zpow, hz]

lemma turnedG (l : F2 → ZMod 5) (hl : ∀ x y, l (x+y) = l x + l y)
    (ψ : F2 → ℂ) (u w : F2) : Harm (fun z => ‖G (turn l z ψ) u w‖^2) := by
  let v := fun x => star (ψ (x+w+u)) * ψ (x+w) * (ψ (x+u) * star (ψ x))
  let n := fun x => mode (l x) (l u) (l w)
  obtain ⟨a,b,c,h⟩ := Harm.squares v n (fun x y => resonance _ _ _ _)
  refine ⟨a,b,c,fun z hz => ?_⟩
  dsimp only
  rw [← h z hz]
  congr 2
  refine sum_congr rfl fun x _ => ?_
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  simp only [turn, v, n, mode, hl, star_mul, star_zpow_unit hz, zpow_add₀ nz]
  ring

theorem turnedRemaining (l : F2 → ZMod 5) (hl : ∀ x y, l (x+y) = l x + l y)
    (ψ : F2 → ℂ) (u : F2) : Harm (fun z => remaining u (turn l z ψ)) := by
  exact Harm.sum (outside u) (fun v z => ∑ w ∈ outside u, ‖G (turn l z ψ) v w‖^2)
    fun v => Harm.sum (outside u) (fun w z => ‖G (turn l z ψ) v w‖^2)
      fun w => turnedG l hl ψ v w

def label (u : F2) (i : Fin 2) (x : F2) : ZMod 5 :=
  x i.rev - u i.rev * (u i)⁻¹ * x i

lemma label_add (u : F2) (i : Fin 2) (x y : F2) :
    label u i (x+y) = label u i x + label u i y := by
  simp only [label,Pi.add_apply]
  ring

lemma label_self {u : F2} {i : Fin 2} (hi : u i ≠ 0) : label u i u = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  unfold label
  rw [mul_assoc,inv_mul_cancel₀ hi,mul_one,sub_self]

theorem turnBuild {u : F2} {i : Fin 2} (hi : u i ≠ 0) (q a : F2 → ℂ) (z : ℂ) :
    build u i q (turn (label u i) z a) = turn (label u i) z (build u i q a) := by
  have step (x) : label u i (x+u) = label u i x := by rw [label_add,label_self hi,add_zero]
  have bh (x) : base i (turn (label u i) z a) x = base i a x * z ^ weight (label u i x) := by
    by_cases e : x i = 0 <;> simp [base,turn,e]
  funext x
  simp only [build,bh,step]
  rw [turn,build]
  ring
end
end QuquintCircle
