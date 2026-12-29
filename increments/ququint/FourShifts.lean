import PartialAlignment
import RowFormula

/-!
# Sharp use of transpose symmetry for a single shift line
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace QuquintAlignment
open OMA.S_two_ququint_maximal_stabilizer_entropy QuquintDeficit QuquintHalf Finset
noncomputable section

def load (A : Finset F2) (u : F2) : ℝ := if u ∈ A then 1 else 0

lemma load_sum {A : Finset F2} (ha : A ⊆ S) (f : F2 → ℝ) :
    (∑ u ∈ S, load A u * f u) = ∑ u ∈ A, f u := by
  simp only [load,ite_mul,one_mul,zero_mul]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ha]

lemma symmetry (ψ : F2 → ℂ) (u w : F2) : G ψ u w = G ψ w u := by
  refine sum_congr rfl fun x _ => ?_
  rw [show x+w+u=x+u+w by abel]
  ring

lemma quadraticLoad {A : Finset F2} (ha : A ⊆ S) (k : ℝ) (hc : (A.card:ℝ) = k) :
    (∑ u ∈ S, ∑ w ∈ S, (load A u + load A w)^2) = 48*k+2*k^2 := by
  have h : (∑ u ∈ S, load A u) = k := by
    have e := load_sum ha (fun _ => 1)
    simpa [hc] using e
  have ex (u w) : (load A u + load A w)^2 = load A u + load A w + 2*load A u*load A w := by
    unfold load
    split_ifs <;> norm_num
  simp_rw [ex,sum_add_distrib,sum_const,sizeS,nsmul_eq_mul,← mul_sum,h,← sum_mul]
  simp only [← mul_sum,h]
  push_cast
  ring

lemma transpose (ψ : F2 → ℂ) {A : Finset F2} (ha : A ⊆ S) :
    (∑ u ∈ S, ∑ w ∈ S, (load A u + load A w)*‖G ψ u w‖) =
    2*∑ u ∈ A, ∑ w ∈ S, ‖G ψ u w‖ := by
  simp only [add_mul,sum_add_distrib]
  have he : (∑ u ∈ S, ∑ w ∈ S, load A w * ‖G ψ u w‖) =
      ∑ u ∈ S, ∑ w ∈ S, load A u * ‖G ψ u w‖ := by
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun w _ => by rw [symmetry ψ w u]
  rw [he,← two_mul]
  simp only [← mul_sum,load_sum ha]

theorem cutBound (ψ : F2 → ℂ) {A : Finset F2} (ha : A ⊆ S)
    (f : F2 → F2) (t : ℝ) (ht : 0 ≤ t) :
    4*t*((∑ u ∈ A, power ψ u (f u)) - ∑ u ∈ A, C ψ u) ≤
      off ψ + t^2*(48*(A.card:ℝ)+2*(A.card:ℝ)^2) := by
  have ex (u w) :
      (2*t) * ((load A u+load A w)*‖G ψ u w‖) ≤
        ‖G ψ u w‖^2 + t^2*(load A u+load A w)^2 := by
    nlinarith only [sq_nonneg (‖G ψ u w‖-t*(load A u+load A w))]
  have major := sum_le_sum (s := S) fun u _ => sum_le_sum (s := S) fun w _ => ex u w
  simp only [sum_add_distrib,← mul_sum] at major
  rw [quadraticLoad ha _ rfl,transpose ψ ha] at major
  have r (u) : power ψ u (f u)-C ψ u ≤ ∑ w ∈ S, ‖G ψ u w‖ := by
    have q := (band ψ u (f u)).2
    unfold d at q
    linarith
  have h := sum_le_sum (s := A) fun u _ => r u
  rw [sum_sub_distrib] at h
  unfold off
  linarith only [major, mul_le_mul_of_nonneg_left h ht]

lemma cap (ψ : F2 → ℂ) (hn : IsNormalized ψ) (hw : QuquintFrame.window ψ)
    {A : Finset F2} (ha : A ⊆ S) (hc : A.card = 4) :
    (∑ u ∈ A, C ψ u) ≤ 171/1000 := by
  rw [window_iff ψ hn] at hw
  have e := squares A (fun u => C ψ u - 1/26)
  rw [sum_sub_distrib,sum_const,hc,nsmul_eq_mul] at e
  push_cast at e
  have le : (∑ u ∈ A, (C ψ u - 1/26)^2) ≤ ∑ u ∈ S, (C ψ u - 1/26)^2 :=
    sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => sq_nonneg _
  by_contra! h
  nlinarith only [e,hw,le,sq_nonneg (C ψ 0-1/13),h,
    sq_nonneg ((∑ u ∈ A, C ψ u)-171/1000)]

theorem singleLine (ψ : F2 → ℂ) (hn : IsNormalized ψ) (hw : QuquintFrame.window ψ)
    (l : F2 → ZMod 5) (hl : ∀ x y, l (x+y) = l x+l y) (hc : (ray l).card = 4)
    (ha : On ψ (ray l) (49/50)) :
    49/625 + 1/50000 ≤ purity ψ := by
  have hv : 0 ≤ V ψ := by unfold V; positivity
  have hi : C ψ 0 < 137/1625 := by
    apply (QuquintBridge.interval (C ψ 0) (V ψ) hv ?_).2.1
    unfold V
    rw [mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
    exact hw
  have hb : 11147/8125 ≤ ∑ u ∈ ray l, B ψ u := by
    linarith only [hi,interpolation ψ hn 12 (by norm_num),oneLine ψ hn l hl]
  have e := squares (ray l) (B ψ)
  rw [hc] at e
  push_cast at e
  obtain ⟨f,hf⟩ := ha
  have sub : ray l ⊆ S := filter_subset _ _
  have ce := cap ψ hn hw sub hc
  have h := cutBound ψ sub f (13/5000) (by norm_num)
  rw [hc] at h
  push_cast at h
  have offFloor : 3/2000 ≤ off ψ := by
    linarith only [e,hf,ce,h,pow_le_pow_left₀ (by norm_num) hb 2]
  linarith only [offFloor,hv,formula ψ hn,sq_nonneg (C ψ 0 - 1/13)]

end
end QuquintAlignment
