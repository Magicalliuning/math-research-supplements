import RiseCriterion

/-!
# An obstruction in an exchange family survives on the same coordinates

Restoring an endpoint increases both the outside count and the
dimension parameter by one, leaving the retained traces unchanged.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {Q R B : Finset α} {d k : ℕ} {x y : α}

omit [Fintype α] in
theorem Rising.exchange (h : Rising k (twins x y F) Q) (hac : IsAC F) :
    x ∉ Q ∧ y ∉ Q ∧ Rising (k+1) F Q := by
  have hn (z : α) (hz : z ∈ Q) : z ≠ x ∧ z ≠ y := by
    obtain ⟨A,ha,hzA⟩ := mem_used.mp (h.used hz)
    obtain ⟨hx,hy,_⟩ := twins_lift hac ha
    exact ⟨fun hh => hx (hh ▸ hzA),fun hh => hy (hh ▸ hzA)⟩
  have hx : x ∉ Q := fun hh => (hn x hh).1 rfl
  have hy : y ∉ Q := fun hh => (hn y hh).2 rfl
  obtain ⟨hQ,t,ht,hr⟩ := h
  refine ⟨hx,hy,hQ,t+1,by omega,?_⟩
  intro z hz
  obtain ⟨A,ha,C,hc,hza,he,hct,hac'⟩ := hr z hz
  obtain ⟨hxa,_,hA,_⟩ := twins_lift hac ha
  obtain ⟨hxc,_,hC,_⟩ := twins_lift hac hc
  have hdis : insert x A \ Q = insert x (A \ Q) := by
    ext i
    by_cases h : i = x
    · simp [h,hx]
    simp [h]
  exact ⟨_,hA,_,hC,by simp [hza,(hn z hz).1],by
    rw [inter_insert_of_notMem hx,inter_insert_of_notMem hx,he],
    by rw [hdis,card_insert_of_notMem (by simp [hxa]),hct],
    by rw [card_insert_of_notMem hxa,card_insert_of_notMem hxc];omega⟩

theorem Safe.exchange (h : Safe (k+1) F (restOf x y)) (hac : IsAC F) :
    Safe k (twins x y F) univ := by
  intro Q _ hQ
  obtain ⟨hx,hy,hc⟩ := hQ.exchange hac
  exact h Q (subset_erase.mpr ⟨subset_erase.mpr ⟨subset_univ _,hx⟩,hy⟩) hc

theorem Safe.good (h : Safe d F (restOf x y)) (hv : F.vcDim ≤ d) (hl : Large d F) :
    GoodProjection d F x y := by
  unfold GoodProjection
  rw [cut_as_trace,cut_as_trace]
  exact h.traces_le hv (fun A ha => Nat.le_of_succ_le (hl A ha))

theorem Safe.classify (h : Safe d F univ) (hd : 1 ≤ d) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  induction d, hd using Nat.le_induction generalizing F with
  | base =>
    refine noGap_shadow (by decide) hne hac hv hl ?_
    intro S μ hgap
    have := card_pos.mpr hgap.1
    have := hgap.2.1
    omega
  | succ k hk ih =>
    by_cases hlt : F.card < (shadow (k+1) F).card
    · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
    have hall : ExactAll k F := by
      intro x y hy
      have hxy := h.sub (subset_univ (restOf x y))
      exact exact_of_local hk hac hl (le_of_not_gt hlt) hy (hxy.good hv hl)
        (fun hh => ih (hxy.exchange hac) hh (twins_ac hac x y)
          (double_vc (project_vc hv x) y) (twins_rank hac hl x y))
    have he := hall.layer hk hne hac hv hl
    exact ⟨(layer_eq_card he).le,fun _ => he,layer_eq_card⟩

def SafePair (d : ℕ) (F : Finset (Finset α)) (x y : α) : Prop :=
  Safe d F (restOf x y)

theorem safe_connected (h : ConnectedOn B (SafePair (k+1) F)) (hk : 1 ≤ k)
    (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F) (hb : B ∈ F) :
    F.card ≤ (shadow (k+1) F).card ∧ (F.card = (shadow (k+1) F).card ↔ Layer (k+1) F) := by
  by_cases hlt : F.card < (shadow (k+1) F).card
  · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
  apply connected_shadow _ hk hac hv hl hb
  intro C hc hn
  obtain ⟨i,hi,j,hj,hij⟩ := h _ hc hn
  have he : j ∈ nbr i F := mem_nbr.mpr
    ⟨fun hh => (mem_sdiff.mp hj).2 (hh.symm ▸ hi),B,hb,hc.1 hi,(mem_sdiff.mp hj).1⟩
  unfold SafePair at hij
  exact ⟨i,hi,j,hj,exact_of_local hk hac hl (le_of_not_gt hlt) he (hij.good hv hl)
    (fun hh => (hij.exchange hac).classify hk hh (twins_ac hac i j)
      (double_vc (project_vc hv i) j) (twins_rank hac hl i j))⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Rising.exchange
#print axioms VCShadow.FieldProof.Safe.classify
#print axioms VCShadow.FieldProof.safe_connected
