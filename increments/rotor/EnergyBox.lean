import BilinearRefinement

/-!
Exact comparison in a finite box without imposing an artificial
boundary on the infinite Green function. The positive-part test
gives the missing upper energy bound directly.
Liuning Peng (@Magicalliuning), OpenAI Codex (GPT-6). Apache-2.0.
Uses the earlier Green and interpolation results developed with
Antigravity (Gemini).
-/
noncomputable section
namespace RotorLog
open Finset OMA.S_oeis_a402155

def gridE (T : ℕ) := edges ((T:ℤ)+1)
def massE (T : ℕ) := ∑ e ∈ gridE T, rgrad Ginf e ^ 2

lemma sourceG : Ginf (0,1) = q 0 := by rw [Ginf_row1];simp [lam,q]

lemma nested_grid {T S : ℕ} (e : T ≤ S) : gridE T ⊆ gridE S := by
  rintro ⟨b,x,y⟩ v
  cases b <;> simp [gridE,edges,hedges,vedges] at v ⊢ <;> omega

lemma finite_pairing {T : ℕ} (t : 1 ≤ T) {w : Pt → ℝ}
    (hw : ∀ p, p ∉ box T → w p = 0) (g : Pt → ℝ)
    (hg : ∀ p ∈ box T, lap g p = if p=(0,1) then 1 else 0) :
    ∑ e ∈ gridE T, rgrad g e * rgrad w e = w (0,1) := by
  have mem : ((0:ℤ),(1:ℤ)) ∈ box T := by simp [box];omega
  rw [gridE,rby_parts_lap T hw g]
  calc
    _ = ∑ p ∈ box T, if p=(0,1) then w (0,1) else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [hg _ hp]
      split <;> simp_all only [one_mul,zero_mul]
    _ = _ := by rw [sum_ite_eq',if_pos mem]

lemma infinite_pairing {T : ℕ} (t : 1 ≤ T) {w : Pt → ℝ}
    (hw : ∀ p, p ∉ box T → w p = 0) :
    ∑ e ∈ gridE T, rgrad Ginf e * rgrad w e = w (0,1) :=
  finite_pairing t hw Ginf (fun _ hp => Ginf_lap (mem_Icc.mp (mem_product.mp hp).2).1)

lemma energy_split {T : ℕ} (t : 1 ≤ T) {w : Pt → ℝ}
    (hw : ∀ p, p ∉ box T → w p = 0) (a : ℝ) :
    (∑ e ∈ gridE T, rgrad (fun p => w p-a*Ginf p) e ^ 2) =
      (∑ e ∈ gridE T, rgrad w e ^ 2) - 2*a*w (0,1) + a^2*massE T := by
  have eq (e : Edge) : rgrad (fun p => w p-a*Ginf p) e ^ 2 =
      rgrad w e ^ 2 - 2*a*(rgrad Ginf e*rgrad w e) + a^2*rgrad Ginf e ^ 2 := by
    simp only [rgrad_eq_sub];ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,infinite_pairing t hw,massE]

lemma green_projection {T : ℕ} (t : 1 ≤ T) :
    massE T = GR T (0,1) + ∑ e ∈ gridE T, rgrad (fun p => GR T p-Ginf p) e ^ 2 := by
  have off : ∀ p, p ∉ box T → GR T p = 0 := fun _ h => GR_off h
  have e := energy_split t off 1
  have g := finite_pairing t off (GR T) (fun _ hp => GR_lap hp)
  simp only [one_mul,one_pow] at e
  simp only [← pow_two] at g
  linarith only [g,e]

lemma exterior {S : ℕ} (s : 1 ≤ S) {p : Pt} (out : p ∉ box S) :
    Ginf p ≤ 2/(S:ℝ) := by
  by_cases y : 1 ≤ p.2
  · have b : (S:ℤ) ≤ max |p.1| p.2 := by
      simp only [box,mem_product,mem_Icc] at out
      rw [le_max_iff,le_abs]
      omega
    have c : (S:ℝ) ≤ max |(p.1:ℝ)| (p.2:ℝ) := by exact_mod_cast b
    exact (le_abs_self _).trans ((Ginf_le_inv (x:=p.1) y).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) c))
  rw [Ginf_zero (show p.2 ≤ 0 by omega)]
  positivity

/-- Clipping down to zero is an increasing contraction. Its residual
is also an increasing contraction with range contained in [0,d]. -/
lemma clip_grad {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    0 ≤ (a-b)*(max 0 (a-d) - max 0 (b-d)) ∧
    (a-b)^2 ≤ (a-b)*(max 0 (a-d) - max 0 (b-d)) + d*|a-b| := by
  have v (x : ℝ) (h : 0 ≤ x) :
      0 ≤ x - max 0 (x-d) ∧ x - max 0 (x-d) ≤ d := by
    rw [le_sub_iff_add_le,sub_le_iff_le_add]
    exact ⟨by simp only [zero_add];exact max_le h (by linarith),
      by linarith only [le_max_right (0:ℝ) (x-d)]⟩
  have u := v a ha
  have w := v b hb
  constructor
  · rcases le_total a b with e|e
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr e)
        (sub_nonpos.mpr (max_le_max le_rfl (by linarith only [e])))
    · exact mul_nonneg (sub_nonneg.mpr e)
        (sub_nonneg.mpr (max_le_max le_rfl (by linarith only [e])))
  · let r := (a-max 0 (a-d))-(b-max 0 (b-d))
    have g : |r| ≤ d := by unfold r;rw [abs_le];constructor <;> linarith only [u,w]
    have x := (le_abs_self ((a-b)*r)).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left g (abs_nonneg (a-b))))
    unfold r at x
    linarith only [x]

theorem green_energy_le (T : ℕ) : massE T ≤ q 0 := by
  let L := ∑ e ∈ gridE T, |rgrad Ginf e|
  have pos : 0 ≤ L := sum_nonneg (fun _ _ => abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε p
  obtain ⟨N,hN⟩ := exists_nat_gt (2*L/ε)
  let S := max T (N+1)
  have ts : T ≤ S := le_max_left _ _
  have high : N < S := by unfold S;omega
  have big : 1 ≤ S := by omega
  have qpos : 0 < (S:ℝ) := by positivity
  let d := 2/(S:ℝ)
  have hd : 0 ≤ d := by unfold d;positivity
  let w (p : Pt) := max 0 (Ginf p-d)
  have e := infinite_pairing big (w:=w)
    (fun _ no => max_eq_left (sub_nonpos.mpr (exterior big no)))
  have top : w (0,1) ≤ q 0 := by
    unfold w;rw [← sourceG]
    exact max_le (Ginf_nonneg _) (by linarith)
  have pair (i : Edge) :
      0 ≤ rgrad Ginf i*rgrad w i ∧
      rgrad Ginf i^2 ≤ rgrad Ginf i*rgrad w i + d*|rgrad Ginf i| := by
    simp only [rgrad_eq_sub,w]
    exact clip_grad (Ginf_nonneg _) (Ginf_nonneg _) hd
  have le := (sum_le_sum_of_subset_of_nonneg
    (f:=fun i => rgrad Ginf i*rgrad w i) (nested_grid ts) (fun i _ _ => (pair i).1)).trans_eq e
  have cost : d*L ≤ ε := by
    have u : 2*L/ε < (S:ℝ) := hN.trans (by exact_mod_cast high)
    rw [div_lt_iff₀ p] at u
    unfold d
    rw [div_mul_eq_mul_div,div_le_iff₀ qpos]
    linarith only [u]
  have a := sum_le_sum (s:=gridE T) (fun i _ => (pair i).2)
  rw [sum_add_distrib,← mul_sum] at a
  exact a.trans (add_le_add (le.trans top) cost)

theorem green_energy_gap {T : ℕ} (t : 1 ≤ T) :
    0 ≤ q 0 - massE T ∧ q 0 - massE T ≤ 20480/((T:ℝ)+1)^2 := by
  have s := sum_nonneg (s:=gridE T)
    (f:=fun i => rgrad (fun p => GR T p-Ginf p) i ^ 2) (fun _ _ => sq_nonneg _)
  have a := (abs_le.mp (Ginf_sub_GR t)).2
  rw [sourceG] at a
  exact ⟨sub_nonneg.mpr (green_energy_le T),by linarith only [a,green_projection t,s]⟩

end RotorLog
end
#print axioms RotorLog.energy_split
#print axioms RotorLog.green_projection
#print axioms RotorLog.green_energy_le
#print axioms RotorLog.green_energy_gap
