import SplitTransfer
import ConnectedReduction

/-!
# Gluing coherent systems on a support cut

Members inside Q and those meeting its complement need only satisfy
two separate systems of coherent inclusion weights in a common field.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    {F G : Finset (Finset α)} {Q : Finset α} {d k : ℕ}
    {a b : Finset α → K} {x y : α}

def interior (Q : Finset α) (F : Finset (Finset α)) := F.filter fun A => A ⊆ Q
def exterior (Q : Finset α) (F : Finset (Finset α)) := F.filter fun A => ¬ A ⊆ Q

def TwoSystems (d : ℕ) (F : Finset (Finset α)) (Q : Finset α) (a b : Finset α → K) : Prop :=
  Coherent d (exterior Q F) a ∧ Coherent d (interior Q F) b

theorem Transfer.enlarge (h : Transfer d F G a) {H : Finset (Finset α)} (hs : G ⊆ H) :
    Transfer d F H a := by
  refine ⟨h.nz,?_⟩
  intro A ha
  obtain ⟨v,hv⟩ := h.rows _ ha
  refine ⟨fun U => if hu : U.val ∈ G then v ⟨U.val,hu⟩ else 0,?_⟩
  intro S hS
  let g (U : Finset α) := if S ⊆ U then (if hu : U ∈ G then v ⟨U,hu⟩ else 0) else 0
  change (∑ U : H, g U.val) = _
  rw [sum_coe_sort H g,← sum_subset hs (f := g) (by intro U _ hn;simp [g,hn]),
    ← sum_coe_sort G g]
  exact Eq.trans (sum_congr rfl (fun U _ => by simp only [g,dif_pos U.property])) (hv S hS)

theorem TwoSystems.transfer (h : TwoSystems d F Q a b) :
    CutTransfer d F (shadow d F) Q a b := by
  have h1 := h.1.transfer.enlarge (shadow_mono (d := d)
    (show exterior Q F ⊆ F from filter_subset _ _))
  have h2 := h.2.transfer.enlarge (shadow_mono (d := d)
    (show interior Q F ⊆ F from filter_subset _ _))
  refine ⟨h1.nz,h2.nz,?_⟩
  intro A ha
  by_cases hs : A ⊆ Q
  · obtain ⟨v,hv⟩ := h2.rows A (mem_filter.mpr ⟨ha,hs⟩)
    exact ⟨v,fun S hS => by rw [hv S hS,if_pos hs]⟩
  obtain ⟨v,hv⟩ := h1.rows A (mem_filter.mpr ⟨ha,hs⟩)
  exact ⟨v,fun S hS => by rw [hv S hS,if_neg hs]⟩

theorem TwoSystems.exchange (h : TwoSystems (k+1) F Q a b)
    (hac : IsAC F) (hx : x ∈ Q) (y : α) :
    TwoSystems k (twins x y F) Q (fun S => a (insert x S)) (fun S => b (insert x S)) := by
  constructor
  · apply h.1.strip
    intro A ha
    obtain ⟨ht,hn⟩ := mem_filter.mp ha
    obtain ⟨hxa,_,hA,_⟩ := twins_lift hac ht
    exact ⟨hxa,mem_filter.mpr ⟨hA,fun hh => hn ((subset_insert _ _).trans hh)⟩⟩
  apply h.2.strip
  intro A ha
  obtain ⟨ht,hs⟩ := mem_filter.mp ha
  obtain ⟨hxa,_,hA,_⟩ := twins_lift hac ht
  exact ⟨hxa,mem_filter.mpr ⟨hA,insert_subset_iff.mpr ⟨hx,hs⟩⟩⟩

variable [Fintype α]

theorem TwoSystems.good (h : TwoSystems d F Q a b)
    (hv : F.vcDim ≤ d) (hx : x ∈ Q) (hy : y ∈ Q) : GoodProjection d F x y := by
  unfold GoodProjection
  rw [cut_as_trace,cut_as_trace]
  exact h.transfer.traces_le hv (fun _ hn => mem_erase.mpr
    ⟨fun he => hn (he.symm ▸ hy),mem_erase.mpr ⟨fun he => hn (he.symm ▸ hx),mem_univ _⟩⟩)

theorem TwoSystems.classify (h : TwoSystems d F Q a b) (hd : 1 ≤ d) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  induction d, hd using Nat.le_induction generalizing F a b with
  | base =>
    refine noGap_shadow (by decide) hne hac hv hl ?_
    intro S μ hgap
    have := card_pos.mpr hgap.1
    have := hgap.2.1
    omega
  | succ k hk ih =>
    by_cases hi : ∃ B ∈ F, B ⊆ Q
    · obtain ⟨B,hB,hb⟩ := hi
      by_cases hlt : F.card < (shadow (k+1) F).card
      · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
      have hc : ConnectedOn B (ExactSwap k F) := by
        intro C hC hn
        obtain ⟨x,hx⟩ := hn
        obtain ⟨y,hy⟩ := sdiff_nonempty.mpr hC.2
        have hxq := hb (hC.1 hx)
        have hyq := hb (mem_sdiff.mp hy).1
        have hyx : y ∈ nbr x F := mem_nbr.mpr
          ⟨fun he => (mem_sdiff.mp hy).2 (he.symm ▸ hx),B,hB,hC.1 hx,(mem_sdiff.mp hy).1⟩
        exact ⟨x,hx,y,hy,exact_of_local hk hac hl (le_of_not_gt hlt) hyx
          (h.good hv hxq hyq) (fun hD => ih (h.exchange hac hxq y) hD
            (twins_ac hac x y) (double_vc (project_vc hv x) y) (twins_rank hac hl x y))⟩
      exact connected_shadow hc hk hac hv hl hB
    have he : exterior Q F = F :=
      filter_eq_self.mpr (fun A ha hs => hi ⟨A,ha,hs⟩)
    have hh := h.1
    rw [he] at hh
    exact hh.classify (by omega) hne hac hv hl

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.TwoSystems.transfer
#print axioms VCShadow.FieldProof.TwoSystems.classify
