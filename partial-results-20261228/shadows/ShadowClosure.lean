import ShadowTight
import ShadowLift

/-!
# When a largest layer spans a coordinate subspace

If the incidence vectors of all single deletions from a subfamily lie
in its row span, the same holds for all further deletions. Its row span
then contains as many independent unit vectors as there are shadow faces.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α]
variable {F G : Finset (Finset α)} {d p : ℕ}

def rowsOf (d : ℕ) (F G : Finset (Finset α)) : Submodule ℚ (shadow d F → ℚ) :=
  Submodule.span ℚ (Set.range (fun B : G => row d F B.val))

theorem row_mem {B : Finset α} (h : B ∈ G) : row d F B ∈ rowsOf d F G :=
  Submodule.subset_span (s := Set.range (fun B : G => row d F B.val)) ⟨⟨B, h⟩, rfl⟩

theorem rowsOf_rank (d : ℕ) (F G : Finset (Finset α)) :
    Module.finrank ℚ (rowsOf d F G) ≤ G.card := by
  classical
  let f := fun B : G => row d F B.val
  have hr := finrank_span_le_card (R := ℚ) (Set.range f)
  have hle := Fintype.card_range_le f
  rw [Set.toFinset_card] at hr
  exact hr.trans (hle.trans (le_of_eq (Fintype.card_coe G)))

theorem incidence_as_sum (d : ℕ) (μ : F → ℚ) :
    incidence d F μ = ∑ B : F, μ B • row d F B.val := by
  funext T
  rw [sum_apply]
  change moment μ T.val = _
  unfold moment
  refine sum_congr rfl ?_
  intro B _
  simp [row, mul_ite]

def kill (i : α) (d : ℕ) (F : Finset (Finset α)) :
    (shadow d F → ℚ) →ₗ[ℚ] (shadow d F → ℚ) where
  toFun v T := if i ∈ T.val then 0 else v T
  map_add' u v := by funext T; by_cases hi : i ∈ T.val <;> simp [hi]
  map_smul' c v := by funext T; by_cases hi : i ∈ T.val <;> simp [hi]

theorem kill_row (i : α) (d : ℕ) (F : Finset (Finset α)) (X : Finset α) :
    kill i d F (row d F X) = row d F (X.erase i) := by
  funext T
  by_cases hi : i ∈ T.val <;> simp [kill, row, subset_erase, hi]

def ClosedAtOne (d : ℕ) (F G : Finset (Finset α)) : Prop :=
  ∀ B ∈ G, ∀ i : α, row d F (B.erase i) ∈ rowsOf d F G

theorem ClosedAtOne.kill_mem (h : ClosedAtOne d F G) (i : α)
    {v : shadow d F → ℚ} (hv : v ∈ rowsOf d F G) :
    kill i d F v ∈ rowsOf d F G := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨B, rfl⟩ := hv
    rw [kill_row]
    exact h _ B.property i
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c v _ hv => rw [map_smul]; exact Submodule.smul_mem _ c hv

theorem ClosedAtOne.face_mem (h : ClosedAtOne d F G)
    {X B : Finset α} (hxb : X ⊆ B) (hb : B ∈ G) : row d F X ∈ rowsOf d F G := by
  have he : ∀ Z : Finset α, row d F (B \ Z) ∈ rowsOf d F G := by
    intro Z
    induction Z using Finset.induction_on with
    | empty => simpa using (row_mem (F := F) (d := d) hb)
    | @insert i Z _ ih =>
      have hh := h.kill_mem i ih
      rw [kill_row] at hh
      have heq : B \ insert i Z = (B \ Z).erase i := by
        ext a
        simp only [mem_sdiff, mem_insert, mem_erase]
        tauto
      rw [heq]
      exact hh
  have hh := he (B \ X)
  have heq : B \ (B \ X) = X := by
    ext a
    simp only [mem_sdiff]
    have hx : a ∈ X → a ∈ B := fun ha => hxb ha
    tauto
  rwa [heq] at hh

theorem ClosedAtOne.shadow_le (h : ClosedAtOne d F G) (hgf : G ⊆ F) :
    (shadow d G).card ≤ G.card := by
  have hr (T : shadow d G) : row d F T.val ∈ rowsOf d F G := by
    obtain ⟨_, B, hb, htb⟩ := mem_shadow.mp T.property
    exact h.face_mem htb hb
  let e := fun T : shadow d G => (⟨row d F T.val, hr T⟩ : rowsOf d F G)
  have hind : LinearIndependent ℚ e := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc T
    let T' : shadow d F := ⟨T.val, shadow_mono hgf T.property⟩
    have he := congrArg (fun v : rowsOf d F G => v.val T') hc
    change (↑(∑ U, c U • e U) : shadow d F → ℚ) T' = (0 : ℚ) at he
    rw [Submodule.coe_sum, sum_apply, sum_eq_single T] at he
    · simpa [e, T', row] using he
    · intro U _ hne
      have hn : ¬ T.val ⊆ U.val := by
        intro htu
        have hh := eq_of_subset_of_card_le htu (by
          rw [(mem_shadow.mp T.property).1, (mem_shadow.mp U.property).1])
        exact hne (Subtype.ext hh.symm)
      simp [e, T', row, hn]
    · intro hn
      exact (hn (mem_univ _)).elim
  have hle := hind.fintype_card_le_finrank
  rw [Fintype.card_coe] at hle
  exact hle.trans (rowsOf_rank _ _ _)

variable [Fintype α]

theorem Tight.internal_surjective (h : Tight d F) (hac : IsAC F)
    (hsize : Large d F) (hin : InternalVC d F) :
    Function.Surjective (incidence d F) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := incidence d F) ?_).mp (internal_injective hac hsize hin)
  simpa only [Module.finrank_pi, Fintype.card_coe] using h.equal

theorem Tight.closed_top (h : Tight d F) (hac : IsAC F) (hsize : Large d F)
    (hin : InternalVC d F) (hp : ∀ B ∈ F, B.card ≤ p) :
    ClosedAtOne d F (F.filter (fun B => B.card = p)) := by
  intro B hb i
  obtain ⟨hbf, hbcard⟩ := mem_filter.mp hb
  obtain ⟨μ, hμ⟩ := h.internal_surjective hac hsize hin (row d F (B.erase i))
  rw [← hμ, incidence_as_sum]
  refine Submodule.sum_mem _ ?_
  intro C _
  by_cases heq : C.val.card = p
  · exact Submodule.smul_mem _ _ (row_mem (mem_filter.mpr ⟨C.property, heq⟩))
  · have hlt : C.val.card < B.card := by
      have hc := hp _ C.property
      omega
    have hz := deletion_no_shorter hac hsize hin ⟨B, hbf⟩ i hμ C hlt
    rw [hz, zero_smul]
    exact Submodule.zero_mem _

/-- The internal trace condition precludes a minimal tight family of mixed sizes. -/
theorem Tight.internal_uniform (h : Tight d F) (hac : IsAC F) (hsize : Large d F)
    (hin : InternalVC d F) : ∃ p : ℕ, ∀ A ∈ F, A.card = p := by
  obtain ⟨B, hb, hmax⟩ := F.exists_max_image card h.nonempty
  let G := F.filter (fun A => A.card = B.card)
  have hgf : G ⊆ F := filter_subset _ _
  have hne : G.Nonempty := ⟨B, mem_filter.mpr ⟨hb, rfl⟩⟩
  have hle := (h.closed_top hac hsize hin hmax).shadow_le hgf
  have hfg : F ⊆ G := by
    by_contra hn
    exact (h.strict G ⟨hgf, hn⟩ hne).not_ge hle
  exact ⟨B.card, fun _ ha => (mem_filter.mp (hfg ha)).2⟩

end VCShadow
