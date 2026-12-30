import Blowup
import Masks
import Mathlib.Data.Fintype.Card

namespace Words6

open scoped Classical

/-- Arbitrarily many right vertices are allowed. Only distinct masks
need to be covered. -/
theorem of_masks (cover : ∀ S : Finset Mask, S.card ≤ 7 → Real (· ∈ S))
    {n : ℕ} (E : Fin 6 → Fin n → Prop)
    (small : (Finset.univ.image (fun r => encode (fun i => decide (E i r)))).card ≤ 7) :
    Rep E 3 := by
  let m := fun r => encode (fun i => decide (E i r))
  let S := Finset.univ.image m
  let g : Fin n → {x // x ∈ S} := fun r => ⟨m r,Finset.mem_image_of_mem m (Finset.mem_univ _)⟩
  have real : Rep (fun i (x : {s // s ∈ S}) => incidence i x.val) 3 := cover S small
  have rep := real.blowup (by decide) id Function.injective_id g
  have eq : (fun i r => incidence (id i) (g r).val) = E := by
    funext i r
    apply propext
    change bit (encode fun j => decide (E j r)) i = true ↔ E i r
    rw [bit_encode,decide_eq_true_eq]
  exact eq ▸ rep

theorem below (cover : ∀ S : Finset Mask, S.card ≤ 7 → Real (· ∈ S))
    {n : ℕ} (h : n < 8) (E : Fin 6 → Fin n → Prop) : Rep E 3 := by
  apply of_masks cover
  exact Finset.card_image_le.trans (by simp; omega)

theorem Rep.reindex {L R L' R' : Type} {E : L → R → Prop} {k : ℕ} (p : Rep E k)
    (f : L' → L) (g : R' → R) (hf : Function.Injective f) (hg : Function.Injective g) :
    Rep (fun i r => E (f i) (g r)) k := by
  obtain ⟨B,X,Y,a,b,c⟩ := p
  exact ⟨B,X ∘ f,Y ∘ g,
    ⟨fun _ => a.1 _,fun _ _ h => a.2 _ _ (hf.ne h)⟩,
    ⟨fun _ => b.1 _,fun _ _ h => b.2 _ _ (hg.ne h)⟩,fun _ _ => c _ _⟩

theorem arbitrary_below (cover : ∀ S : Finset Mask, S.card ≤ 7 → Real (· ∈ S))
    {L R : Type} [Fintype L] [Fintype R] (hL : Fintype.card L = 6)
    (hR : Fintype.card R < 8) (E : L → R → Prop) : Rep E 3 := by
  let f := Fintype.equivFinOfCardEq hL
  let g := Fintype.equivFin R
  have rep := below cover hR (fun i r => E (f.symm i) (g.symm r))
  simpa only [Equiv.symm_apply_apply] using rep.reindex f g f.injective g.injective

#print axioms arbitrary_below
end Words6
