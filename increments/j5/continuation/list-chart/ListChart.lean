import ListBalance

/-! Three bounded direction parameters for the two-triple test.
The zero vector admits a free direction, which is chosen so that the
same equation covers zero and nonzero columns. -/
noncomputable section
namespace Qutrit.CommonList

def dir (v w : ℝ) : Triple := ![1,v,w]
@[simp] theorem dir_first (v w : ℝ) : dir v w 0 = 1 := rfl
@[simp] theorem dir_middle (v w : ℝ) : dir v w 1 = v := rfl
@[simp] theorem dir_last (v w : ℝ) : dir v w 2 = w := rfl

def Sector (v w : ℝ) : Prop := 0 ≤ w ∧ w ≤ v ∧ v ≤ 1

def Chart (v w r : ℝ) : Prop :=
  Sector v w ∧ Sector r (2*v*r-w) ∧ w ≤ v^2 ∧ r^2 ≤ 2*v*r-w

theorem dir_mass (v w : ℝ) : mass (dir v w) = 1 + v^2 + w^2 := by simp [mass]

theorem choose_dir {p : Triple} (hp : Ordered p) :
    ∃ v w : ℝ, Sector v w ∧ p = p 0 • dir v w := by
  rcases (hp.1 0).eq_or_lt with hz|h
  · have h1 : p 1 = 0 := le_antisymm (hp.2.1.trans_eq hz.symm) (hp.1 _)
    have h2 : p 2 = 0 := le_antisymm (hp.2.2.trans_eq h1) (hp.1 _)
    refine ⟨0,0,⟨le_rfl,le_rfl,zero_le_one⟩,?_⟩
    funext i
    fin_cases i <;> simp [h1,h2,← hz]
  refine ⟨p 1/p 0,p 2/p 0,⟨div_nonneg (hp.1 _) h.le,
    div_le_div_of_nonneg_right hp.2.2 h.le,(div_le_one h).mpr hp.2.1⟩,?_⟩
  funext i
  fin_cases i <;> simp [mul_div_cancel₀ _ h.ne']

theorem reciprocal_dir {v w : ℝ} (h : Sector v w) :
    Sector (w/v) w ∧ v * (w/v) = w := by
  rcases (h.1.trans h.2.1).eq_or_lt with hv|hv
  · have hw := le_antisymm (h.2.1.trans_eq hv.symm) h.1
    simp [hw,← hv,Sector]
  refine ⟨⟨h.1,(le_div_iff₀ hv).mpr (mul_le_of_le_one_right h.1 h.2.2),
    (div_le_one hv).mpr h.2.1⟩,mul_div_cancel₀ _ hv.ne'⟩

theorem reciprocal_square {v w : ℝ} (h : Sector v w) :
    (v^2 ≤ w → w ≤ (w/v)^2) ∧ (w ≤ v^2 → (w/v)^2 ≤ w) := by
  have hh := reciprocal_dir h
  have h₁ : 0 ≤ w/v := h.1.trans hh.1.2.1
  rcases (h.1.trans h.2.1).eq_or_lt with hv|hv
  · have hw := le_antisymm (h.2.1.trans_eq hv.symm) h.1
    simp [hw,← hv]
  constructor
  · intro hu
    have h' : v ≤ w/v := (le_div_iff₀ hv).mpr (by simpa [sq] using hu)
    linarith only [hh.2,mul_le_mul_of_nonneg_right h' h₁]
  · intro hu
    have h' : w/v ≤ v := (div_le_iff₀ hv).mpr (by simpa [sq] using hu)
    linarith only [hh.2,mul_le_mul_of_nonneg_right h' h₁]

theorem dir_bias (a v w : ℝ) :
    bias (a • dir v w) = a^2 * (v^2-w) := by
  simp only [bias,Pi.smul_apply,smul_eq_mul,dir_first,dir_middle,dir_last]
  ring

theorem dir_mixed (a c v w r s : ℝ) :
    mixed (a • dir v w) (c • dir r s) = a*c * (2*v*r-w-s) := by
  simp only [mixed,Pi.smul_apply,smul_eq_mul,dir_first,dir_middle,dir_last]
  ring

theorem factor_chart {p q : Triple} (hc : Compatible p q) (hm : mass p + mass q = 1) :
    ∃ v w r : ℝ, Chart v w r ∧ p = p 0 • dir v w ∧ q = q 0 • dir r (2*v*r-w) := by
  obtain ⟨hp,hq,h₁,h₂,h₃⟩ := hc
  obtain ⟨v,w,hv,hp'⟩ := choose_dir hp
  obtain ⟨r,s,hr,hq'⟩ := choose_dir hq
  have hu (h : 0 < p 0) : w ≤ v^2 := by
    rw [hp',dir_bias] at h₁
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h₁ (sq_pos_of_pos h))
  have hl (h : 0 < q 0) : r^2 ≤ s := by
    rw [hq',dir_bias] at h₂
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h₂ (sq_pos_of_pos h))
  rcases (hp.1 0).eq_or_lt with hp0|hp0
  · have hq0 : 0 < q 0 := by
      rcases (hq.1 0).eq_or_lt with hq0|hq0
      · rw [hp',hq',← hp0,← hq0,zero_smul,zero_smul,mass_zero,zero_add] at hm
        exact False.elim (zero_ne_one hm)
      exact hq0
    obtain ⟨hd,he⟩ := reciprocal_dir hr
    have hs : 2*(s/r)*r-s = s := by linarith only [he]
    refine ⟨s/r,s,r,⟨hd,by rwa [hs],(reciprocal_square hr).1 (hl hq0),by rw [hs];exact hl hq0⟩,
      hp'.trans ?_,by rwa [hs]⟩
    rw [← hp0,zero_smul,zero_smul]
  rcases (hq.1 0).eq_or_lt with hq0|hq0
  · obtain ⟨hd,he⟩ := reciprocal_dir hv
    have hw : 2*v*(w/v)-w = w := by linarith only [he]
    refine ⟨v,w,w/v,⟨hv,by rwa [hw],hu hp0,by rw [hw];exact (reciprocal_square hv).2 (hu hp0)⟩,
      hp',hq'.trans ?_⟩
    rw [← hq0,zero_smul,zero_smul]
  rw [hp',hq',dir_mixed] at h₃
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left (mul_pos hp0 hq0).ne')
  exact ⟨v,w,r,⟨hv,by rwa [he],hu hp0,by rw [he]; exact hl hq0⟩,hp',by rwa [he]⟩

#print axioms choose_dir
#print axioms reciprocal_square
#print axioms factor_chart
end Qutrit.CommonList
