import ChargeDefs
import Recovery

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- Contrast an observation summary with the decision it is meant to predict.
-- Protocol.charge is from OpenAI's Synthetic Arithmetic Cohomology I
-- companion source, imported through the pinned ChargeDefs adapter.
namespace BerryProbe
open BerryCrossing
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
noncomputable section

def moment (A : Arm) := BerryShift.mix A.1 A.2
def joint (A B : Arm) := BerryShift.oracle A.1 A.2 B.1 B.2
def scaled (s : ℝ) := s/(s+1)

lemma moment_prior (p : ℝ) {s : ℝ} (hs : 0 < s) :
    moment (prior p s) = p*(1-p)*scaled s := by
  unfold moment BerryShift.mix scaled
  simp only [prior]
  rw [show p*s+(1-p)*s=s by ring]
  field_simp

lemma joint_prior (p : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    joint (prior p s) (prior p t) =
      p*(1-p) - (p*(1-p))^2*(scaled s*scaled t) := by
  change mean (prior p s) * ((1-p)*t/((1-p)*t+p*t)) -
    moment (prior p s)*moment (prior p t) = _
  rw [prior_mean p hs,moment_prior p hs,moment_prior p ht,
    show (1-p)*t+p*t=t by ring,mul_div_cancel_right₀ _ ht.ne']
  ring

lemma determined {A B : Arm} (ha : valid A) (hb : valid B)
    (hm : mean A = mean B) (hd : moment A = moment B) : A = B := by
  have ho := mul_pos ha.mean_pos (sub_pos.mpr ha.mean_lt)
  have h : moment (prior (mean A) (mass A)) = moment (prior (mean B) (mass B)) := by
    rwa [prior_self ha,prior_self hb]
  rw [moment_prior _ ha.mass_pos,moment_prior _ hb.mass_pos,← hm] at h
  have ht := mul_left_cancel₀ ho.ne' h
  unfold scaled at ht
  rw [div_eq_div_iff (by have := ha.mass_pos; positivity) (by have := hb.mass_pos; positivity)] at ht
  have he : mass A = mass B := by linarith
  exact (prior_self ha).symm.trans ((congrArg₂ prior hm he).trans (prior_self hb))

/-- Keeping the two moments separately identifies all Bellman gaps, at
arbitrary horizons, even after arbitrary deterministic update maps. -/
theorem labelled {A B C D : Arm} (ha : valid A) (hb : valid B)
    (hc : valid C) (hd : valid D)
    (hm : mean A = mean C) (hn : mean B = mean D)
    (hx : moment A = moment C) (hy : moment B = moment D)
    (f g : Arm → Arm) (n : ℕ) :
    gap n (f A) (g B) = gap n (f C) (g D) := by
  rw [determined ha hc hm hx, determined hb hd hn hy]

/-- One prior predictive draw from each independent arm, disclosed in
fixed arm order. There is no adaptive choice in this two-bit experiment. -/
def law (A B : Arm) (z : Bool × Bool) : ℝ :=
  (if z.1 then mean A else 1-mean A) * (if z.2 then mean B else 1-mean B)
def reveal (z : Bool × Bool) : Fin 2 → Bool := ![z.1,z.2]
def charge (A B : Arm) :=
  Protocol.charge (Y:=fun _ : Fin 2 => Bool) (law A B) reveal

theorem valid_law (A B : Arm) (ha : valid A) (hb : valid B) :
    (∀ z, 0 < law A B z) ∧ (∑ z, law A B z) = 1 ∧ Function.Injective reveal := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,j⟩
    have x := ha.mean_pos
    have y := hb.mean_pos
    have z := sub_pos.mpr ha.mean_lt
    have w := sub_pos.mpr hb.mean_lt
    cases i <;> cases j <;> simp only [law, Bool.false_eq_true, ↓reduceIte] <;> positivity
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, law, Bool.false_eq_true, ↓reduceIte]
    ring
  · intro z w e
    exact Prod.ext (congrFun e 0) (congrFun e 1)

lemma charge_equal (A B C D : Arm) (hm : mean A = mean C) (hn : mean B = mean D) :
    law A B = law C D ∧ charge A B = charge C D := by
  have h : law A B = law C D := by funext z; unfold law; rw [hm,hn]
  exact ⟨h,by unfold charge; rw [h]⟩

def SameData (A B C D : Arm) : Prop :=
  mean A = mean C ∧ mean B = mean D ∧
  law A B = law C D ∧ charge A B = charge C D ∧
  moment A*moment B = moment C*moment D ∧
  joint A B = joint C D ∧ joint B A = joint D C

theorem aggregate (p : ℝ) {s t r v : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hr : 0 < r) (hv : 0 < v) (h : scaled s*scaled t = scaled r*scaled v) :
    SameData (prior p s) (prior p t) (prior p r) (prior p v) := by
  have x := (prior_mean p hs).trans (prior_mean p hr).symm
  have y := (prior_mean p ht).trans (prior_mean p hv).symm
  obtain ⟨hl,hc⟩ := charge_equal _ _ _ _ x y
  refine ⟨x,y,hl,hc,?_,?_,?_⟩
  · rw [moment_prior _ hs,moment_prior _ ht,moment_prior _ hr,moment_prior _ hv]
    linear_combination (p*(1-p))^2*h
  · rw [joint_prior _ hs ht, joint_prior _ hr hv,h]
  · rw [joint_prior _ ht hs, joint_prior _ hv hr,mul_comm (scaled t),h,mul_comm (scaled r)]

end
end BerryProbe
#print axioms BerryProbe.labelled
#print axioms BerryProbe.valid_law
#print axioms BerryProbe.aggregate
