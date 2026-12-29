import Integration
import PhaseThreshold
import MeanEnergy

/-!
# The physical inequality in third-difference coordinates
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
namespace QuquintIntegrate
noncomputable section

def unit (a : Real.Angle) : ℂ := a.toCircle
def phase (a : F2 → Real.Angle) := fun x => unit (a x)

lemma unit_field (a) : PhaseBudget.UnitField (phase a) :=
  fun _ => Circle.norm_coe _

lemma unit_add (a b) : unit (a+b) = unit a * unit b := by
  simp only [unit,Real.Angle.toCircle_add,Circle.coe_mul]

lemma unit_neg (a) : unit (-a) = star (unit a) := by
  simp only [unit,Real.Angle.toCircle_neg,Circle.coe_inv_eq_conj,Complex.star_def]

lemma unit_sub (a b) : unit (a-b) = unit a * star (unit b) := by
  rw [sub_eq_add_neg,unit_add,unit_neg]

lemma lift_phase {q : F2 → ℂ} (hq : PhaseBudget.UnitField q) : ∃ a, phase a = q := by
  have h (x : F2) : ∃ θ : Real.Angle, unit θ = q x := by
    let z : Circle := ⟨q x,by change q x ∈ Metric.sphere (0:ℂ) 1; simpa using hq x⟩
    obtain ⟨r,hr⟩ := Circle.exp_surjective z
    refine ⟨(r:Real.Angle),?_⟩
    rw [unit, Real.Angle.toCircle_coe,hr]
  choose a ha using h
  exact ⟨a,funext ha⟩

lemma face_phase (a : F2 → Real.Angle) (u w x : F2) :
    PhaseBudget.face (phase a) u w x = unit (-diff (diff a u) w x) := by
  simp only [PhaseBudget.face,phase,diff,unit_neg,unit_sub,star_mul,star_star]
  ring

lemma cross_term (a : F2 → Real.Angle) (u w x y : F2) :
    PhaseBudget.cosine (phase a) u w x y = (unit (third a x u w (y-x))).re := by
  rw [PhaseBudget.cosine,face_phase,face_phase,← unit_sub]
  congr 2
  simp only [third,diff,add_sub_cancel]
  abel

def cost (m : F2 → ℝ) (T : F2 → F2 → F2 → F2 → Real.Angle) :=
  ∑ u ∈ QuquintDeficit.S, ∑ w ∈ QuquintDeficit.S, ∑ x, ∑ y,
    PhaseBudget.mass m u w x * PhaseBudget.mass m u w y * (unit (T x u w (y-x))).re

theorem exact_cost (m : F2 → ℝ) (a : F2 → Real.Angle) :
    QuquintAlignment.off (PhaseBudget.amp m (phase a)) = cost m (third a) := by
  change PhaseBudget.energy _ _ = _
  rw [PhaseBudget.expand]
  simp_rw [cross_term]
  rfl

def required (m : F2 → ℝ) :=
  let c := QuquintDeficit.C (PhaseBudget.amp m 1) 0
  13/12*(c-1/25)*(37/325-c) - QuquintAlignment.V (PhaseBudget.amp m 1)

theorem transfer (m : F2 → ℝ) (hm : ∀ x, 0 ≤ m x) (hn : (∑ x, m x^2) = 1)
    (a : F2 → Real.Angle) :
    49/625 ≤ purity (PhaseBudget.amp m (phase a)) ↔ required m ≤ cost m (third a) := by
  have ho : PhaseBudget.UnitField (1 : F2 → ℂ) := fun x => by simp
  have eq : QuquintDeficit.C (PhaseBudget.amp m (phase a)) =
      QuquintDeficit.C (PhaseBudget.amp m 1) := by
    funext x
    unfold QuquintDeficit.C
    simp_rw [QuquintThreshold.magnitudes hm (unit_field a),QuquintThreshold.magnitudes hm ho]
  have ev : QuquintAlignment.V (PhaseBudget.amp m (phase a)) =
      QuquintAlignment.V (PhaseBudget.amp m 1) := by unfold QuquintAlignment.V; rw [eq]
  rw [QuquintAlignment.formula _ (QuquintThreshold.normed hm hn (unit_field a)),eq,ev,exact_cost]
  unfold required
  dsimp only
  constructor <;> intro e <;> linarith only [e]

def AngularBound : Prop :=
  ∀ m : F2 → ℝ, (∀ x, 0 ≤ m x) → (∑ x, m x ^ 2) = 1 →
    QuquintFrame.window (PhaseBudget.amp m 1) →
    ∀ T : F2 → F2 → F2 → F2 → Real.Angle,
      Coherent T → periodSum T e f = periodSum T f e → required m ≤ cost m T

theorem global_iff :
    (∀ ψ, IsNormalized ψ → (49/625 : ℝ) ≤ purity ψ) ↔ AngularBound := by
  constructor
  · intro h m hm hn _ T hs hp
    obtain ⟨a,rfl⟩ := sufficient angles hs hp
    exact (transfer m hm hn a).mp (h _ (QuquintThreshold.normed hm hn (unit_field a)))
  · intro h
    rw [QuquintMinimum.exact]
    rintro ⟨ψ,hψ⟩
    obtain ⟨q,hq,eq⟩ := QuquintThreshold.factor ψ
    obtain ⟨a,rfl⟩ := lift_phase hq
    let m := fun x => ‖ψ x‖
    have hm (x) : 0 ≤ m x := norm_nonneg _
    have hw : QuquintFrame.window (PhaseBudget.amp m 1) := by
      have ho : PhaseBudget.UnitField (1 : F2 → ℂ) := fun _ => by simp
      unfold QuquintFrame.window
      simp_rw [QuquintThreshold.magnitudes hm ho]
      exact hψ.small
    have k := h m hm hψ.unit hw (third a) (coherent_third a) (necessary a)
    have t := (transfer m hm hψ.unit a).mpr k
    change PhaseBudget.amp m (phase a) = ψ at eq
    rw [eq] at t
    exact hψ.below.not_ge t
end
end QuquintIntegrate
