import ExchangeDepth

/-!
# Necessary single-point sunflower grids for a large residual family at d=3

Each selected petal row has four actual lifts to the antichain. The
forbidden partners come from the original missing triples at one endpoint.
-/
namespace VCShadow.Sections
open Finset
open VCShadow.Columns
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {R : Finset α} {x y z w : α} {t r : ℕ}

def fourRows (F : Finset (Finset α)) (x y z w : α) := twins z w (twins x y F)

theorem four_lifts (hac : IsAC F) (hr : R ∈ fourRows F x y z w) :
    x ∉ R ∧ y ∉ R ∧ z ∉ R ∧ w ∉ R ∧
    insert x (insert z R) ∈ F ∧ insert y (insert z R) ∈ F ∧
    insert x (insert w R) ∈ F ∧ insert y (insert w R) ∈ F := by
  obtain ⟨hz,hw,hz',hw'⟩ := twins_lift (twins_ac hac x y) hr
  obtain ⟨hx,hy,hxz,hyz⟩ := twins_lift hac hz'
  obtain ⟨_,_,hxw,hyw⟩ := twins_lift hac hw'
  exact ⟨fun h => hx (mem_insert_of_mem h),fun h => hy (mem_insert_of_mem h),
    hz,hw,hxz,hyz,hxw,hyw⟩

theorem four_supported (hac : IsAC F) (hr : R ∈ fourRows F x y z w) :
    R ⊆ usedPoints F := (subset_insert _ _).trans ((subset_insert _ _).trans
      (in_used (four_lifts hac hr).2.2.2.2.1))

variable [Fintype α]

theorem direct_four_barriers (h : Failure3 F) (ht : HoleCap F t)
    (hx : x ∈ usedPoints F) (y z w : α) :
    Barriers (fourRows F x y z w) (usedPoints F)
      (fun j => if j = x then ∅ else missingLink F x j) t := by
  constructor
  · intro j hj
    by_cases hn : j = x
    · simp [hn]
    · rw [if_neg hn]
      exact ht _ hx _ hj (Ne.symm hn)
  intro A ha i hi
  have hiq := four_supported h.ac ha hi
  have hix : x ≠ i := fun he => (four_lifts h.ac ha).1 (he.symm ▸ hi)
  obtain ⟨j,hj,hjx,hji,hmiss⟩ := all_pairs_miss h.nonempty h.ac h.vc h.large
    h.bad h.not_layer _ hx i hiq hix
  refine ⟨j,hj,?_,?_⟩
  · rw [if_neg hjx]
    exact in_missing.mpr ⟨hiq,hix.symm,hji.symm,hmiss.end_swap⟩
  · intro B hb hib hjb
    exact hmiss ⟨_,(four_lifts h.ac hb).2.2.2.2.1,mem_insert_self _ _,
      mem_insert_of_mem (mem_insert_of_mem hib),mem_insert_of_mem (mem_insert_of_mem hjb)⟩

theorem direct_four_petals (h : Failure3 F) (ht : HoleCap F t)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hz : z ∈ rest x y F) (hw : w ∈ nbr z (twins x y F))
    (hr : 2 ≤ r) (hsize : (r-1)*(2*(7*t+4)+3) + (t+1)*(7*t+5) + 1 + (7*t+4) <
      (usedPoints F).card) :
    ∃ G ⊆ fourRows F x y z w, G.card = r ∧ ∃ S, S.Nonempty ∧ IsStar G S ∧
      ∀ A ∈ G, insert x (insert z A) ∈ F ∧ insert y (insert z A) ∈ F ∧
        insert x (insert w A) ∈ F ∧ insert y (insert w A) ∈ F := by
  have hq : 3*t+5 ≤ (usedPoints F).card := by omega
  have hslack : (usedPoints F).card ≤ (fourRows F x y z w).card + (7*t+4) :=
    direct_second_depth h ht hx hy hxy hq hz hw
  have hac := twins_ac h.ac x y
  have hvc : (twins x y F).vcDim ≤ 2 := double_vc (project_vc h.vc x) y
  have hv : (fourRows F x y z w).vcDim ≤ 1 := double_vc (project_vc hvc z) w
  have hl := twins_rank (k := 1) hac (twins_rank h.ac h.large x y) z w
  have hbound : (r-1)*(2*(7*t+4)+3)+(t+1)*(7*t+4+1)+1 < (fourRows F x y z w).card := by
    rw [show 7*t+4+1 = 7*t+5 by omega]
    omega
  obtain ⟨G,hg,hc,S,hS⟩ := positive_petals (twins_ac hac z w) hv
    (fun _ ha => four_supported h.ac ha) hslack hr (direct_four_barriers h ht hx y z w) hbound
  have hs : S.Nonempty := by
    obtain ⟨A,ha⟩ := card_pos.mp (show 0 < G.card by omega)
    obtain ⟨hsa,hac'⟩ := hS _ ha
    rw [card_sdiff_of_subset hsa] at hac'
    have hlt := hl _ (hg ha)
    exact card_pos.mp (by omega)
  exact ⟨G,hg,hc,S,hs,hS,fun _ ha => (four_lifts h.ac (hg ha)).2.2.2.2⟩

theorem direct_forced_grid (h : Failure3 F) (ht : HoleCap F t)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hz : z ∈ rest x y F) (hr : 2 ≤ r)
    (hsize : (r-1)*(2*(7*t+4)+3) + (t+1)*(7*t+5) + 1 + (7*t+4) <
      (usedPoints F).card) :
    ∃ w ∈ nbr z (twins x y F), ∃ G ⊆ fourRows F x y z w, G.card = r ∧
      ∃ S, S.Nonempty ∧ IsStar G S ∧ ∀ A ∈ G,
        insert x (insert z A) ∈ F ∧ insert y (insert z A) ∈ F ∧
        insert x (insert w A) ∈ F ∧ insert y (insert w A) ∈ F := by
  have hq : 3*t+5 ≤ (usedPoints F).card := by omega
  have hm := (direct_first_depth h ht hx hy hxy hq).2 z hz
  have hd := misses_degree hm
  have hc := rest_count hx hy hxy
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (nbr z (twins x y F)).card by omega)
  exact ⟨w,hw,direct_four_petals h ht hx hy hxy hz hw hr hsize⟩

theorem four_barriers (h : ResidualFamily 3 F) (ht : HoleCap F t)
    (hx : x ∈ usedPoints F) (y z w : α) :
    Barriers (fourRows F x y z w) (usedPoints F)
      (fun j => if j = x then ∅ else missingLink F x j) t :=
  direct_four_barriers (ofResidual h) ht hx y z w

theorem four_petals (h : ResidualFamily 3 F) (ht : HoleCap F t)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hz : z ∈ rest x y F) (hw : w ∈ nbr z (twins x y F))
    (hr : 2 ≤ r) (hsize : (r-1)*(2*(7*t+4)+3) + (t+1)*(7*t+5) + 1 + (7*t+4) <
      (usedPoints F).card) :
    ∃ G ⊆ fourRows F x y z w, G.card = r ∧ ∃ S, S.Nonempty ∧ IsStar G S ∧
      ∀ A ∈ G, insert x (insert z A) ∈ F ∧ insert y (insert z A) ∈ F ∧
        insert x (insert w A) ∈ F ∧ insert y (insert w A) ∈ F :=
  direct_four_petals (ofResidual h) ht hx hy hxy hz hw hr hsize

theorem forced_grid (h : ResidualFamily 3 F) (ht : HoleCap F t)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hz : z ∈ rest x y F) (hr : 2 ≤ r)
    (hsize : (r-1)*(2*(7*t+4)+3) + (t+1)*(7*t+5) + 1 + (7*t+4) <
      (usedPoints F).card) :
    ∃ w ∈ nbr z (twins x y F), ∃ G ⊆ fourRows F x y z w, G.card = r ∧
      ∃ S, S.Nonempty ∧ IsStar G S ∧ ∀ A ∈ G,
        insert x (insert z A) ∈ F ∧ insert y (insert z A) ∈ F ∧
        insert x (insert w A) ∈ F ∧ insert y (insert w A) ∈ F :=
  direct_forced_grid (ofResidual h) ht hx hy hxy hz hr hsize

end VCShadow.Sections
#print axioms VCShadow.Sections.direct_four_barriers
#print axioms VCShadow.Sections.direct_four_petals
#print axioms VCShadow.Sections.direct_forced_grid
