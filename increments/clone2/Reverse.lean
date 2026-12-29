import Split

noncomputable section
namespace Clone2.Bell
open Matrix
open scoped ComplexOrder MatrixOrder
variable {A B J : Type} [Fintype A] [Fintype B] [DecidableEq B] [Fintype J]
variable {X : State A B} {L : J → State A B →ₗ[ℝ] State A B} {q : ℝ}

/-- Endpoint-only comparisons after adjoining a private summand, keeping all other scores. -/
def Padded (X : State A B) (L : J → State A B →ₗ[ℝ] State A B) (q : ℝ) : Prop :=
  ∀ V : Op (Label × Extra B), V ∈ unitaryGroup (Label × Extra B) ℂ →
    mass (read (X * embed B * V)) / 4 + rest L X ≤ q * mass X

theorem split_average (h : Padded X L q) (P : Op (Label × B)) (p : Projection P)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2) :
    (2*r-r^2)*mass (X*P) + 4*r^2*mass (read (X*P)) ≤
      8*r*pairing (insert (read X)*P) (X*P) + 16*deficit X L q := by
  let u := Real.sqrt (2*r-r^2)
  have hu : u^2 = 2*r-r^2 := Real.sq_sqrt (by nlinarith)
  have hi (i : Label) :
      u^2 * mass (slice (X*P) i) ≤
        4*deficit X L q + 2*r*pairing (insert (read X)*P) (X*P) - r^2*mass (read (X*P)) := by
    obtain ⟨V,hv,he⟩ := implement P p i hu
    have hh := h V hv
    rw [Matrix.mul_assoc,he,split_score,projected_pair _ _ _ p] at hh
    unfold deficit
    linarith only [hh]
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [← Finset.mul_sum, slice_mass, hu, Finset.sum_const, Finset.card_univ,
    show Fintype.card Label = 4 by rfl, nsmul_eq_mul] at he
  norm_num at he
  linarith only [he]

theorem reverse_mass (h : Padded X L q) (P : Op (Label × B)) (p : Projection P)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2) :
    r*(2-r)^2 * mass (X*P) ≤
      64*r * mass (insert (read X)*P) + 32*(2-r)*deficit X L q := by
  have ha := split_average h P p hr.le hr'
  have hb := mnn ((8:ℝ) • (insert (read X)*P) - (2-r) • (X*P))
  rw [minus, scaleM, scaleM, scaleP, pairing_symm, scaleP, pairing_symm] at hb
  have hc : 0 ≤ 2-r := sub_nonneg.mpr hr'
  have hd : 0 ≤ 4*r^2*mass (read (X*P)) := mul_nonneg (by positivity) (mnn _)
  linarith only [mul_le_mul_of_nonneg_left ha hc,mul_nonneg hc hd,mul_nonneg hr.le hb]

theorem reverse_exact (h : Padded X L q) (he : deficit X L q = 0)
    (P : Op (Label × B)) (p : Projection P) :
    mass (X*P) ≤ 16 * mass (insert (read X)*P) := by
  by_contra! hn
  let x := mass (X*P)
  let y := mass (insert (read X)*P)
  have hy : 0 ≤ y := mnn _
  have hx : 0 < x := lt_of_le_of_lt (by positivity : 0 ≤ 16*y) hn
  let r := (x-16*y)/(2*x)
  have hr : 0 < r := div_pos (sub_pos.mpr hn) (by positivity)
  have h2 : r ≤ 2 := (div_le_iff₀ (by positivity : 0 < 2*x)).mpr (by linarith)
  have hh := reverse_mass h P p hr h2
  rw [he, mul_zero, add_zero, mul_assoc,mul_assoc] at hh
  have h' : (2-r)^2*x ≤ 64*y := by
    apply (mul_le_mul_iff_right₀ hr).mp
    change r*((2-r)^2*x) ≤ r*(64*y)
    change r*((2-r)^2*x) ≤ 64*(r*y) at hh
    linarith only [hh]
  have h0 : r * (2*x) = x-16*y := div_mul_cancel₀ _ (by positivity)
  linarith only [h',h0, mul_pos (sq_pos_of_pos hr) hx, show 16*y < x from hn]

end Clone2.Bell
