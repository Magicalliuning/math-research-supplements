import sextic.Spectral

noncomputable section
namespace Clone2.Sextic
open Finset Set

def box : Set (ℝ × ℝ) := Icc (0:ℝ) (2/3) ×ˢ Icc (-1/9 : ℝ) 0
def slopeSum (u t : I → ℝ) [Fintype I] :=
  ∑ i, ∑ j, u i*u j*(t i-t j)^2*(t i+t j)

variable {I : Type} [Fintype I] {u t : I → ℝ}

theorem slope_identity (u t : I → ℝ) :
    slopeSum u t = 2*(mom u t 0*mom u t 3-mom u t 1*mom u t 2) := by
  have he i j : u i*u j*(t i-t j)^2*(t i+t j) =
      (u i*t i^3)*(u j*t j^0)+(u i*t i^0)*(u j*t j^3)-
      (u i*t i^2)*(u j*t j^1)-(u i*t i^1)*(u j*t j^2) := by ring
  simp only [slopeSum,he,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,mom]
  ring

theorem pair_weights (hu : ∀ i, 0 ≤ u i) (ht : ∀ i, 3 ≤ t i) :
    9 * pairs u t 0 ≤ pairs u t 1 ∧ 0 ≤ slopeSum u t ∧
    3 * slopeSum u t ≤ 2 * pairs u t 1 := by
  have hn (i j : I) : 0 ≤ u i*u j*(t i-t j)^2 :=
    mul_nonneg (mul_nonneg (hu i) (hu j)) (sq_nonneg _)
  simp only [pairs,pow_zero,pow_one,mul_one,slopeSum,Finset.mul_sum]
  refine ⟨?_,?_,?_⟩
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have h : 9 ≤ t i * t j := by nlinarith [ht i,ht j]
    linarith only [mul_le_mul_of_nonneg_right h (hn i j)]
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (hn i j) (by linarith [ht i,ht j])
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have h : 3 * (t i + t j) ≤ 2*t i*t j := by nlinarith [ht i,ht j]
    linarith only [mul_le_mul_of_nonneg_right h (hn i j)]

def boxed (m : Data) : Prop := m.regular ∧ 3*m.d0 ≤ m.d1 ∧
  9*m.spread ≤ m.det ∧ 0 ≤ m.d0*m.d3-m.d1*m.d2 ∧
  3*(m.d0*m.d3-m.d1*m.d2) ≤ 2*m.det ∧ 0 ≤ m.d0

theorem data_boxed (B : ℝ) (hu : ∀ i, 0 ≤ u i) (ht : ∀ i, 3 ≤ t i) : boxed (data B u t) := by
  have hp i : 0 < t i := by linarith [ht i]
  obtain ⟨h1,h2,h3⟩ := pair_weights hu ht
  rw [pair_identity,pair_identity] at h1
  rw [slope_identity] at h2
  rw [slope_identity,pair_identity] at h3
  refine ⟨regular B hu hp,?_,?_,?_,?_,?_⟩
  · simp only [data,mom,Finset.mul_sum,pow_one,pow_zero,mul_one]
    exact sum_le_sum fun i _ => by linarith only [mul_le_mul_of_nonneg_left (ht i) (hu i)]
  · simp only [Data.spread,Data.det,data]
    linarith only [h1]
  · simp only [data]
    linarith only [h2]
  · simp only [Data.det,data]
    linarith only [h3]
  · exact sum_nonneg fun i _ => mul_nonneg (hu i) (by simp)

theorem compact_witness {m : Data} (h : boxed m) :
    m.passes ↔ ∃ p ∈ box, m.cost p.1 p.2 ≤ 0 := by
  obtain ⟨hr,h0,hv,ha,hb,hpos⟩ := h
  constructor
  · intro hp
    unfold Data.passes at hp
    split_ifs at hp with he hd
    · refine ⟨(0,0),by norm_num [box],?_⟩
      simpa [Data.cost] using hp
    · have h1 := lt_of_le_of_ne hr.1 (Ne.symm he)
      refine ⟨(m.d0/m.d1,0),⟨⟨div_nonneg hpos hr.1,?_⟩,by norm_num⟩,?_⟩
      · change m.d0/m.d1 ≤ 2/3
        rw [div_le_iff₀ h1]; linarith
      · change m.cost (m.d0/m.d1) 0 ≤ 0
        unfold Data.cost
        field_simp
        linarith
    · have h1 := lt_of_le_of_ne hr.1 (Ne.symm he)
      have h2 := lt_of_le_of_ne hr.2.1 (Ne.symm hd)
      refine ⟨(m.aStar,m.bStar),⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩
      · exact div_nonneg ha h2.le
      · exact (div_le_iff₀ h2).mpr (by linarith)
      · exact (le_div_iff₀ h2).mpr (by linarith)
      · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.2.2.1) h2.le
      · exact nonpos_of_mul_nonpos_right ((m.attain h1 h2).trans_le hp) h2
  · rintro ⟨p,_,hp⟩
    exact (m.criterion hr).mpr ⟨p.1,p.2,hp⟩

end Clone2.Sextic
