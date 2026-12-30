import Semantics
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

namespace Halin

theorem fixed_iff {t : Tree} (ht : t ≠ .leaf) (f : Paint) (u : I → C) :
    Fixed t f u ↔ ∃ ρ : Perm, ρ ∘ u = base ∧ Strict (t.inside (ρ ∘ f)) := by
  constructor
  · intro a
    obtain ⟨ρ,eq,w⟩ := a Ezero
    change ρ ∘ u = base at eq
    have r := (joint w rfl).1
    have m := fun i => force w rfl (pressureEzero i)
    refine ⟨ρ,eq,r,Tree.sep ht _,m,?_⟩
    intro i j n l
    have b := (internal_iff ht f).mpr ⟨u,a⟩
    obtain ⟨e,he,_,o,_⟩ := tests ((four_iff ht f).mpr b) i
    obtain ⟨τ,q,v⟩ := a e
    let σ := ρ.symm.trans τ
    have h : Works t (σ ∘ (ρ ∘ f)) e := by
      have h' : σ ∘ (ρ ∘ f) = τ ∘ f := by funext x; simp [σ]
      rwa [h']
    have fix (k : I) : σ (base k) = base k := by
      have d : ρ (u k) = base k := congrFun eq k
      have g : τ (u k) = base k := congrFun (q.trans he) k
      change τ (ρ.symm (base k)) = _
      rw [← d, ρ.symm_apply_apply, g]
      exact d.symm
    exact (joint h he).2 i _ (base_inj.ne n) (keepLong fix l) (o j n)
  · rintro ⟨ρ,eq,r⟩ e
    obtain ⟨τ,k,h⟩ := strict_fixed r e
    refine ⟨ρ.trans τ,?_,h⟩
    change τ ∘ (ρ ∘ u) = _
    rw [eq,k]

abbrev Code := (I → C) × (I → C → Fin 3)
theorem finite_codes : Finite Code := by
  classical
  exact Finite.of_fintype Code
noncomputable def signature (e : Input) : Code :=
  (e.c,fun i b => ⟨height e.ext e.c i b, by unfold height; split_ifs <;> decide⟩)

def Realized (z : Code) := ∃ e, signature e = z
def Accepts (t : Tree) (f : Paint) (z : Code) :=
  Ready (t.inside f) z.1 ∧ ∀ i b, z.1 i ≠ b →
    (z.2 i b).val + height (t.inside f) z.1 i b ≤ 2

theorem adaptive_iff {t : Tree} (ht : t ≠ .leaf) :
    Adaptive t ↔ ∀ z, Realized z → ∃ f, Accepts t f z := by
  constructor
  · rintro a _ ⟨e,rfl⟩
    obtain ⟨f,h⟩ := a e
    exact ⟨f,(boundary ht f e).mp h⟩
  · intro a e
    obtain ⟨f,h⟩ := a (signature e) ⟨e,rfl⟩
    exact ⟨f,(boundary ht f e).mpr h⟩

theorem menu_iff {t : Tree} (ht : t ≠ .leaf) (m : List Template) :
    Covers t m ↔ ∀ z, Realized z → ∃ a ∈ m, ∃ σ : Perm, σ ∘ a.2 = z.1 ∧
      Accepts t (σ ∘ a.1) z := by
  constructor
  · rintro h _ ⟨e,rfl⟩
    obtain ⟨a,w,σ,eq,r⟩ := h e
    exact ⟨a,w,σ,eq,(boundary ht _ e).mp r⟩
  · intro h e
    obtain ⟨a,w,σ,eq,r⟩ := h (signature e) ⟨e,rfl⟩
    exact ⟨a,w,σ,eq,(boundary ht _ e).mpr r⟩
end Halin
#print axioms Halin.fixed_iff
#print axioms Halin.finite_codes
#print axioms Halin.adaptive_iff
#print axioms Halin.menu_iff
