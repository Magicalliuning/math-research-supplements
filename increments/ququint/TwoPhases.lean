import DoubleCircle
import FourSamples

/-!
# Two residual continuous phases for each product vector
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit QuquintCycle
namespace QuquintCircle
noncomputable section

def psi2 (l : F2 → ZMod 5) (s : ℂ) (ψ : F2 → ℂ) (x : F2) :=
  ψ x * s ^ (1 + weight (l x - 3))

lemma norm2 (l : F2 → ZMod 5) {s : ℂ} (hs : ‖s‖ = 1) (ψ : F2 → ℂ) (x : F2) :
    ‖psi2 l s ψ x‖ = ‖ψ x‖ := by simp [psi2, norm_zpow, hs]

lemma harm2 (l : F2 → ZMod 5) (hl : ∀ x y, l (x+y) = l x + l y)
    (ψ : F2 → ℂ) (u w : F2) : Harm (fun s => ‖G (psi2 l s ψ) u w‖^2) := by
  let v := fun x => star (ψ (x+w+u)) * ψ (x+w) * (ψ (x+u) * star (ψ x))
  let n := fun x => mode (l x - 3) (l u) (l w)
  obtain ⟨a,b,c,h⟩ := Harm.squares v n (fun x y => resonance _ _ _ _)
  refine ⟨a,b,c,fun z hz => ?_⟩
  dsimp only
  rw [← h z hz]
  congr 2
  refine sum_congr rfl fun x _ => ?_
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have step (y k) : l (y+k) - 3 = l y - 3 + l k := by rw [hl]; abel
  have ex : n x =
      -(1 + weight (l (x+w+u) - 3)) + (1 + weight (l (x+w) - 3)) +
        (1 + weight (l (x+u) - 3)) + -(1 + weight (l x - 3)) := by
    simp only [n,mode,step]
    ring
  simp only [psi2,v,ex,star_mul,star_zpow_unit hz]
  simp only [zpow_add₀ nz]
  ring

lemma build2 {u : F2} {i : Fin 2} (hi : u i ≠ 0) (q a : F2 → ℂ) (s : ℂ) :
    build u i q (psi2 (label u i) s a) = psi2 (label u i) s (build u i q a) := by
  have step (x) : label u i (x+u) = label u i x := by rw [label_add,label_self hi,add_zero]
  have bh (x) : base i (psi2 (label u i) s a) x =
      base i a x * s ^ (1 + weight (label u i x - 3)) := by
    by_cases e : x i = 0 <;> simp [base,psi2,e]
  funext x
  simp only [build,bh,step]
  rw [psi2,build]
  ring

def pin3 (i : Fin 2) : F2 := fun j => if j = i then 0 else 3

lemma label3 (u : F2) (i : Fin 2) : label u i (pin3 i) = 3 := by
  have h : i.rev ≠ i := by fin_cases i <;> decide
  simp [label,pin3,h]

def bank (u : F2) (i : Fin 2) (q a : F2 → ℂ) (s z : ℂ) : ℝ :=
  values u i q (psi2 (label u i) s a) z

lemma bank_harm {u : F2} {i : Fin 2} (hi : u i ≠ 0) (q a : F2 → ℂ) (z : ℂ) :
    Harm (fun s => bank u i q a s z) := by
  let l := label u i
  let ψ := turn l z (build u i q a)
  have eq (s : ℂ) : bank u i q a s z = remaining u (psi2 l s ψ) := by
    unfold bank values
    rw [build2 hi]
    congr 1
    funext x
    simp only [ψ,l,psi2,turn]
    ring
  simp_rw [eq]
  exact Harm.sum (outside u) (fun v s => ∑ w ∈ outside u, ‖G (psi2 l s ψ) v w‖^2)
    fun v => Harm.sum (outside u) (fun w s => ‖G (psi2 l s ψ) v w‖^2)
      fun w => harm2 l (label_add u i) ψ v w

def Test2 : Prop :=
  ∀ (u : F2) (i : Fin 2), u i ≠ 0 →
    ∀ q, Candidate u q → ∀ a : F2 → ℂ, (∀ x, x i = 0 → ‖a x‖^2 = pop u q x) →
    a 0 = (‖a 0‖:ℂ) → a (pin i) = (‖a (pin i)‖:ℂ) →
    a (pin3 i) = (‖a (pin3 i)‖:ℂ) →
    Check16 (bank u i q a) (49/625 - fixedEnergy u q)

lemma atPins (u : F2) (i : Fin 2) (a : F2 → ℂ) (s : ℂ) :
    psi2 (label u i) s a 0 = a 0 ∧
    psi2 (label u i) s a (pin i) = a (pin i) ∧
    psi2 (label u i) s a (pin3 i) = a (pin3 i) * s := by
  have e : label u i 0 = 0 := by simp [label]
  simp only [psi2,e,pin_label,label3,show (1 + weight (0 - 3)) = 0 by decide,
    show (1 + weight (1 - 3)) = 0 by decide,show (1 + weight (3 - 3)) = 1 by decide,
    zpow_zero,zpow_one,mul_one, and_true]

theorem exact2 : Test3 ↔ Test2 := by
  constructor
  · intro h u i hi q hq a ha h0 h1 _
    apply (check16_iff _ _ (bank_harm hi q a)).mp
    intro s hs
    obtain ⟨e0,e1,_⟩ := atPins u i a s
    apply h u i hi q hq (psi2 (label u i) s a)
    · intro x hx
      rw [norm2 _ hs,ha x hx]
    · rwa [e0]
    · rwa [e1]
  · intro h u i hi q hq a ha h0 h1
    have hn : a (pin3 i) ≠ 0 := by
      intro he
      have hp := ha (pin3 i) (by simp [pin3])
      rw [he,norm_zero] at hp
      linarith [pop_pos hq.toData (pin3 i)]
    obtain ⟨s,hs,he⟩ := normalize _ hn
    obtain ⟨e0,e1,e3⟩ := atPins u i a s
    let b := psi2 (label u i) s a
    have hb := h u i hi q hq b (fun x hx => by unfold b; rw [norm2 _ hs, ha x hx])
      (by unfold b; rwa [e0]) (by unfold b; rwa [e1])
      (by unfold b; rw [norm2 _ hs,e3,mul_comm,he])
    have hx := (check16_iff _ _ (bank_harm hi q b)).mpr hb s⁻¹ (by simp [hs])
    have ha' : psi2 (label u i) s⁻¹ b = a := by
      funext x
      have nz : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs]; norm_num)
      simp only [psi2,b,inv_zpow]
      rw [mul_assoc,mul_inv_cancel₀ (zpow_ne_zero _ nz),mul_one]
    have heq : bank u i q b s⁻¹ = values u i q a := by
      funext z
      unfold bank
      rw [ha']
    rwa [heq] at hx

theorem freeTwo (i : Fin 2) :
    (univ.filter (fun x : F2 => x i = 0 ∧ x ≠ 0 ∧ x ≠ pin i ∧ x ≠ pin3 i)).card = 2 := by
  revert i
  decide

theorem global_two :
    (∀ z, IsNormalized z → (49/625 : ℝ) ≤ purity z) ↔ Test2 :=
  global_three.trans exact2
end
end QuquintCircle
