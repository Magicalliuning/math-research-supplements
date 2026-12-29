import AngleEnergy

/-!
# A single origin table suffices
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy
namespace QuquintIntegrate
variable {A : Type*} [AddCommGroup A]

structure Based (B : F2 → F2 → F2 → A) : Prop where
  swap : ∀ u v w, B u v w = B v u w
  last : ∀ u v w, B u v w = B u w v
  zero : ∀ u v, B u v 0 = 0
  law : ∀ u v w t, B u v w + B u (v+w) t = B u w t + B u v (w+t)

def expand (B : F2 → F2 → F2 → A) (x u v w : F2) :=
  B u v (x+w) - B u v x

lemma based {S : F2 → F2 → F2 → F2 → A} (h : Coherent S) : Based (S 0) :=
  ⟨h.swap 0,h.last 0,vanishes h 0,cocycle h⟩

lemma recover {S : F2 → F2 → F2 → F2 → A} (h : Coherent S) : expand (S 0) = S := by
  funext x u v w
  rw [expand,h.coc,zero_add]
  abel

lemma reconstruct {B : F2 → F2 → F2 → A} (h : Based B) :
    Coherent (expand B) ∧ expand B 0 = B := by
  constructor
  · constructor
    · intro x u v w
      rw [expand,expand,h.swap u v (x+w),h.swap u v x]
    · intro x u v w
      have e := h.law u v x w
      rw [add_comm v x, h.last u (x+v) w,h.last u x w] at e
      rw [expand,expand,sub_eq_iff_eq_add]
      calc
        _ = (B u x w + B u v (x+w)) - B u x w := by abel
        _ = _ := by rw [h.last u x w,← e]; abel
    · intro x u v w t
      simp only [expand,add_assoc]
      abel
  · funext u v w
    rw [expand,zero_add,h.zero,sub_zero]

def BalancedBase (B : F2 → F2 → F2 → A) :=
  walk (B e f) f 0 5 = walk (B f e) e 0 5

theorem base_iff (div : DivFive A) (B : F2 → F2 → F2 → A) :
    (∃ z : F2 → A, B = third z 0) ↔ Based B ∧ BalancedBase B := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨based (coherent_third z), necessary z⟩
  · rintro ⟨h,k⟩
    obtain ⟨hc,he⟩ := reconstruct h
    have per : periodSum (expand B) e f = periodSum (expand B) f e := by
      unfold periodSum
      rw [he]
      exact k
    obtain ⟨z,hz⟩ := sufficient div hc per
    exact ⟨z,he.symm.trans (congrFun hz 0)⟩

noncomputable section
def baseEnergy (m : F2 → ℝ) (B : F2 → F2 → F2 → Real.Angle) :=
  ∑ u ∈ QuquintDeficit.S, ∑ w ∈ QuquintDeficit.S,
    ‖∑ x, (PhaseBudget.mass m u w x : ℂ) * unit (B u w x)‖^2

lemma base_cost (m : F2 → ℝ) (B : F2 → F2 → F2 → Real.Angle) :
    cost m (expand B) = baseEnergy m B := by
  unfold baseEnergy cost
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  rw [PhaseBudget.square]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have flip (z t : ℂ) : (z * star t).re = (t * star z).re := by
    simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]; ring
  rw [expand,add_sub_cancel,unit_sub,flip (unit (B u w y)) (unit (B u w x)),star_mul]
  simp only [Complex.star_def,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

def OriginBound : Prop :=
  ∀ m : F2 → ℝ, (∀ x, 0 ≤ m x) → (∑ x, m x ^ 2) = 1 →
    QuquintFrame.window (PhaseBudget.amp m 1) →
    ∀ B : F2 → F2 → F2 → Real.Angle, Based B → BalancedBase B →
      required m ≤ baseEnergy m B

theorem origin_iff :
    (∀ ψ, IsNormalized ψ → (49/625 : ℝ) ≤ purity ψ) ↔ OriginBound := by
  rw [global_iff]
  constructor
  · intro h m hm hn hw B hb hd
    obtain ⟨hc,he⟩ := reconstruct hb
    rw [← base_cost]
    apply h m hm hn hw _ hc
    unfold periodSum
    rw [he]
    exact hd
  · intro h m hm hn hw T ht hp
    have e := h m hm hn hw (T 0) (based ht) hp
    rwa [← base_cost,recover ht] at e
end
end QuquintIntegrate
