import Curl
import Weight

/-!
A rooted lower bound for the biased current energy. Liuning Peng
(@Magicalliuning) with OpenAI Codex. Apache-2.0.
The unrooted minimization principle was proposed by Ho2ru,
Left to Solve board note 2743439. Here we keep the root term and
the full integral excess of edge differences.
-/
namespace RotorDual
open Finset Compass
variable {R : ℤ} {ψ : Pt → ℤ}

lemma total_sw (h : Vanish R ψ) :
    ∑ v ∈ verts R, ψ (sw v) = ∑ f ∈ faces R, ψ f := by
  have inj : Set.InjOn sw (verts R : Set Pt) := by
    rintro ⟨x,y⟩ _ ⟨a,b⟩ _ e
    simpa [sw] using e
  rw [← sum_image inj]
  apply sum_subset
  · intro f hf
    obtain ⟨⟨x,y⟩,hv,rfl⟩ := mem_image.mp hf
    simp [verts,faces,sw] at hv ⊢
    omega
  · rintro ⟨x,y⟩ hf hm
    apply h _ hf
    by_contra hr
    apply hm
    refine mem_image.mpr ⟨(x+1,y+1),?_,by simp [sw]⟩
    simp [verts,faces] at hf hr ⊢
    omega

lemma total_se (h : Vanish R ψ) :
    ∑ v ∈ verts R, ψ (se v) = ∑ f ∈ faces R, ψ f := by
  have inj : Set.InjOn se (verts R : Set Pt) := by
    rintro ⟨x,y⟩ _ ⟨a,b⟩ _ e
    simpa [se] using e
  rw [← sum_image inj]
  apply sum_subset
  · intro f hf
    obtain ⟨⟨x,y⟩,hv,rfl⟩ := mem_image.mp hf
    simp [verts,faces,se] at hv ⊢
    omega
  · rintro ⟨x,y⟩ hf hm
    apply h _ hf
    by_contra hr
    apply hm
    refine mem_image.mpr ⟨(x,y+1),?_,by simp [se]⟩
    simp [verts,faces] at hf hr ⊢
    omega

def bias (e : Edge) : ℤ := if e.1 then 0 else 1

private theorem half_h (h : Vanish R ψ) :
    ∑ e ∈ edges R, (if e.1 then ψ e.2 + ψ (edgeTip e) else 0) =
    (∑ v ∈ verts R, ψ (sw v)) + ∑ v ∈ verts R, ψ (se v) := by
  rw [reindex R south]
  · rw [← sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨x,y⟩ _
    simp [incident,sw,se,edgeTip]
  · rintro ⟨b,x,y⟩ _ ne
    simp [along] at ne
    simp [ne]
  · rintro ⟨b,x,y⟩ he eq out
    change b = true at eq
    subst b
    simp [edges,hedges,vedges] at he
    simp [org,verts] at out
    have a := h (x,y) (by simp [faces]; omega) (by simp only; omega)
    have b' := h (x+1,y) (by simp [faces]; omega) (by simp only; omega)
    simp [edgeTip,a,b']

private theorem half_v (h : Vanish R ψ) :
    ∑ e ∈ edges R, (if e.1 then 0 else 2 * ψ e.2) =
    2 * ∑ v ∈ verts R, ψ (sw v) := by
  rw [reindex R west]
  · simp [incident,mul_sum]
  · rintro ⟨b,x,y⟩ _ ne
    simp [along] at ne
    simp [ne]
  · rintro ⟨b,x,y⟩ he eq out
    change b = false at eq
    subst b
    simp [edges,hedges,vedges] at he
    simp [org,verts] at out
    have a := h (x,y) (by simp [faces]; omega) (by simp only; omega)
    simp [a]

theorem weights (h : Vanish R ψ) :
    ∑ e ∈ edges R, (ψ e.2 + ψ (edgeTip e) - bias e * diff ψ e) =
      4 * ∑ f ∈ faces R, ψ f := by
  have eq (e : Edge) : ψ e.2 + ψ (edgeTip e) - bias e * diff ψ e =
      (if e.1 then ψ e.2 + ψ (edgeTip e) else 0) + (if e.1 then 0 else 2 * ψ e.2) := by
    rcases e with ⟨b,x,y⟩
    cases b <;> simp [bias,diff]
    ring
  simp only [eq,sum_add_distrib,half_h h,half_v h,total_sw h,total_se h]
  ring

def slack (z : ℤ) := z^2 - |z|
def gain (R : ℤ) (K : Edge → ℤ) (ψ : Pt → ℤ) :=
  ∑ e ∈ edges R, ((2*K e - bias e)*diff ψ e + diff ψ e ^ 2)
def excess (R : ℤ) (ψ : Pt → ℤ) :=
  ∑ e ∈ edges R, slack (diff ψ e)

theorem slack_nonneg (z : ℤ) : 0 ≤ slack z := by
  unfold slack
  rcases le_total 0 z with a|a
  · rw [abs_of_nonneg a]
    by_cases e : z = 0
    · simp [e]
    exact sub_nonneg.mpr (by nlinarith [show 1 ≤ z by omega])
  · rw [abs_of_nonpos a]
    by_cases e : z = 0
    · simp [e]
    exact sub_nonneg.mpr (by nlinarith [show z ≤ -1 by omega])

theorem excess_nonneg (R : ℤ) (ψ : Pt → ℤ) : 0 ≤ excess R ψ :=
  sum_nonneg (fun _ _ => slack_nonneg _)

theorem decomposition (K : Edge → ℤ) (h : Vanish R ψ) :
    gain R K ψ =
    2 * (∑ e ∈ edges R, K e * diff ψ e) + 4 * (∑ f ∈ faces R, ψ f)
      - 2 * (∑ e ∈ edges R, low ψ e) + excess R ψ := by
  rw [← weights h]
  simp only [gain,excess,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl (fun e _ => ?_)
  unfold slack low diff
  rcases le_total (ψ e.2) (ψ (edgeTip e)) with a|a
  · rw [min_eq_left a,abs_of_nonneg (sub_nonneg.mpr a)]
    ring
  · rw [min_eq_right a,abs_of_nonpos (sub_nonpos.mpr a)]
    ring

/-- A rooted energy inequality valid for every integer stream supported
away from the three outer sides. The bottom side is unconstrained. -/
theorem strict_gain {u : Pt → ℕ} {rank : Pt → ℤ} (hR : 1 ≤ R)
    (hu : Supported R u) (grow : Ranked R (fun v => lastDir true (u v)) rank)
    (h : Vanish R ψ) {r : Pt} (hr : r ∈ faces R) :
    2 * ψ r + excess R ψ ≤ gain R (J u) ψ := by
  rw [decomposition _ h,curl hu,sum_sub_distrib,total_sw h]
  linarith only [ranked_weight hR grow ψ hr]

end RotorDual
#print axioms RotorDual.strict_gain
