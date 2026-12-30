import Gershgorin
import Grid
/-! A sharp one-variable optimization for removing a multiple of the first
positive projector ray before using the ball. The remainder is tested only
against block-positive witnesses, so no separate order premise on it is needed. -/
noncomputable section
namespace Qutrit

def clipped (x : Spec) (r : ℝ) : Spec :=
  fun i => x i - r * (if i = 0 then 3 else 1)

def excess (x : Spec) : ℝ := 8 * squareSum x - (total x)^2
def tilt (x : Spec) : ℝ := 16*x 0 - 3*total x

theorem total_clipped (x : Spec) (r : ℝ) :
    total (clipped x r) = total x - 11*r := by
  norm_num [total, clipped, Fin.sum_univ_succ]
  ring!

theorem price_clipped (x w : Spec) (r : ℝ) :
    price (clipped x r) w = price x w - r * (total w + 2 * w 0) := by
  norm_num [price,total,clipped,Fin.sum_univ_succ]
  ring!

theorem excess_clipped (x : Spec) (r : ℝ) :
    excess (clipped x r) = excess x - 2 * tilt x * r + 15*r^2 := by
  rw [excess,total_clipped,excess,tilt]
  norm_num [squareSum, total, clipped, Fin.sum_univ_succ]
  ring!

theorem clipped_price {x w : Spec} {V : Frame} (hv : Unitary V) (hb : Block V w)
    (hw : total w = 1) {r : ℝ} (hr : 0 ≤ r)
    (hp : 0 < total (clipped x r)) (he : excess (clipped x r) ≤ 0) : 0 ≤ price x w := by
  have hh := ball_price hp (sub_nonpos.mp he) hw (unit_purity hv hw hb)
  rw [price_clipped] at hh
  exact le_trans (mul_nonneg hr (price_lower hv hb 0)) (sub_nonneg.mp hh)

theorem clipped_sep {x : Spec} (hx : Feasible x) (h1 : 0 ≤ tilt x)
    (h2 : 11*x 0 < 3*total x) (h3 : 15 * excess x ≤ tilt x ^ 2) : ASep x := by
  apply (spectral_iff hx).mpr
  intro V w hv _ hw hb
  apply clipped_price hv hb hw (div_nonneg h1 (show 0 ≤ (15 : ℝ) by norm_num))
  · rw [total_clipped,tilt]
    linarith
  · rw [excess_clipped]
    linarith

theorem head_limit {x : Spec} (hx : Feasible x) :
    11*x 0 < 3*total x ∨ x 1 = x 8 := by
  have hh := (psd_iff hx.2.2.1.1).mp hx.2.2.1 ![1,1,0]
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,H] at hh
  have ht : total x = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 := by
    norm_num [total,Fin.sum_univ_succ]
    ring!
  by_cases he : x 1 = x 8
  · exact Or.inr he
  have hp : x 8 < x 1 := (hx.1 (by decide : (1 : Fin 9) ≤ 8)).lt_of_ne (Ne.symm he)
  left
  linarith [hx.1 (show (1 : Fin 9) ≤ 6 by decide),hx.1 (show (2 : Fin 9) ≤ 6 by decide),
    hx.1 (show (3 : Fin 9) ≤ 6 by decide),hx.1 (show (4 : Fin 9) ≤ 6 by decide),
    hx.1 (show (5 : Fin 9) ≤ 6 by decide),hx.1 (show (6 : Fin 9) ≤ 7 by decide),
    hx.1 (show (7 : Fin 9) ≤ 8 by decide)]

def Outside (x : Spec) : Prop :=
  budget x < 0 ∧ 11*x 0 < 3*total x ∧ (max 0 (tilt x))^2 < 15 * excess x

theorem outside_of_bad {x : Spec} (hx : Feasible x) (hn : ¬ ASep x) : Outside x := by
  have hb := lt_of_not_ge fun h => hn (budget_sep hx h)
  have ht := (head_limit hx).resolve_right fun he => hn (spike hx he)
  refine ⟨hb,ht,?_⟩
  rcases le_total 0 (tilt x) with h|h
  · rw [max_eq_right h]
    exact lt_of_not_ge fun he => hn (clipped_sep hx h ht he)
  · rw [max_eq_left h]
    have he : 0 < excess x := sub_pos.mpr (lt_of_not_ge fun hc => hn (ball hx hc))
    linarith

theorem outside_grid :
    (¬ Problem) ↔ ∃ V w x, GridContact V w x ∧ Outside x ∧ Residual x := by
  constructor
  · intro h
    obtain ⟨V,w,x,hv,hw,h1,hb,hx,hr,_,hn⟩ := certified_iff.mp h
    have hz := ((normal_certificate_iff hx.1 hr.2.2.2.2.1 h1).mp hn).2
    exact ⟨V,w,x,⟨hv,hw,h1,strict_grid hv hb,hx,hr.2.2.2.2.1,hn⟩,
      outside_of_bad hx.1 (fun he => strict_bad hx hv hb hz (he V hv)),hr⟩
  · rintro ⟨V,w,x,hg,_⟩
    exact grid_contact_iff.mpr ⟨V,w,x,hg⟩

#print axioms clipped_sep
#print axioms outside_grid
end Qutrit
