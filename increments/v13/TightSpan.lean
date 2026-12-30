import Saturate
import Main

open Set Submodule
noncomputable section
namespace V13.Orbit

variable {ι : Type} [Fintype ι] {v : ι → E} {p : ι → ι} {r : ι}

/-- Each tight index gives two vectors. Every choice of a single vector
from each pair must span the ambient space. -/
def spanTest (v : ι → E) (r : ι) (p : ι → ι) :=
  ∀ f : tight v r p → E, (∀ i, f i = spoke v i ∨ f i = v i-v (p i)) →
    span ℝ (Set.range f) = ⊤

theorem span_iff : saturated v r p ↔ spanTest v r p := by
  classical
  constructor
  · intro sat f pick
    apply orthogonal_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro u hu
    rw [Submodule.mem_bot]
    by_contra nz
    obtain ⟨i,hi,hit⟩ := sat u nz
    have e : inner ℝ u (f ⟨i,hi⟩) = 0 :=
      inner_left_of_mem_orthogonal (subset_span (mem_range_self _)) hu
    apply hit
    unfold loss
    rcases pick ⟨i,hi⟩ with q|q
    · rw [q] at e;exact mul_eq_zero_of_left e _
    · rw [q] at e;exact mul_eq_zero_of_right _ e
  · intro all u nz
    by_contra! zero
    let f : tight v r p → E := fun i =>
      if inner ℝ u (spoke v i) = 0 then spoke v i else v i-v (p i)
    have top := all f (by intro i; unfold f; split <;> simp)
    have incl : span ℝ (range f) ≤ (span ℝ {u})ᗮ := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply mem_orthogonal_singleton_iff_inner_right.mpr
      unfold f
      split
      · assumption
      · rename_i ne
        exact (mul_eq_zero.mp (zero i i.property)).resolve_left ne
    rw [top] at incl
    have e := mem_orthogonal_singleton_iff_inner_right.mp (incl (mem_top (R:=ℝ) (x:=u)))
    exact nz (inner_self_eq_zero.mp e)

theorem three (test : spanTest v r p) : 3 ≤ Nat.card (tight v r p) := by
  classical
  have e := test (fun i => spoke v i) (fun _ => Or.inl rfl)
  rw [Nat.card_eq_fintype_card]
  simpa [E] using finrank_le_of_span_eq_top e

def reduced (v : ι → E) (r : ι) (p : ι → ι) :=
  Shape v ∧ (∀ i, i ≠ r → p i ≠ i ∧ 0 ≤ slack v p i) ∧
    3 ≤ Nat.card (tight v r p) ∧ spanTest v r p

theorem transfer (h : Shape v) (w : works v r p) :
    ∃ L : E ≃ₗ[ℝ] E, reduced (L ∘ v) r p ∧ tight v r p ⊆ tight (L ∘ v) r p := by
  obtain ⟨L,body,ok,eq,sat⟩ := normalize h w
  have sp := span_iff.mp sat
  exact ⟨L,⟨body,fun i n => ⟨(ok i n).1,(arrow_iff body _ _).mp (ok i n).2⟩,
    three sp,sp⟩,eq⟩

theorem restore (h : reduced v r p) : works v r p :=
  fun i n => ⟨(h.2.1 i n).1,(arrow_iff h.1 _ _).mpr (h.2.1 i n).2⟩

theorem fixed (r : ι) (p : ι → ι) :
    (∃ v : ι → E, Shape v ∧ works v r p) ↔ ∃ v : ι → E, reduced v r p := by
  constructor
  · rintro ⟨v,h,w⟩
    obtain ⟨L,red,_⟩ := transfer h w
    exact ⟨_,red⟩
  · rintro ⟨v,h⟩
    exact ⟨v,h.1,restore h⟩

theorem exactCount (n : ℕ) :
    attainable n ↔ ∃ (v : Fin n → E) (r : Fin n) (p : Fin n → Fin n), reduced v r p := by
  constructor
  · rintro ⟨v,h,_,x,hx,unique⟩
    obtain ⟨r,rfl⟩ := ((boundaryIff (finite_range v) h.body.inside).mp hx).1
    have m : monoAt (hull v) (v r) := fun y => ⟨unique y,by rintro rfl;exact hx⟩
    obtain ⟨p,w⟩ := works_of_mono h m
    obtain ⟨L,red,_⟩ := transfer h w
    exact ⟨_,r,p,red⟩
  · rintro ⟨v,r,p,h⟩
    have m := mono_of_works h.1 (restore h)
    exact ⟨v,h.1,h.1.body.inside,v r,(m _).mpr rfl,fun y => (m y).mp⟩

theorem allPaths (k : Fin 7) :
    (∃ v : Fin 13 → E, Shape v ∧ works v (pathRoot k) (toward k)) ↔
    ∃ v : Fin 13 → E, reduced v (pathRoot k) (toward k) ∧
      wide (hull v) (v (pathRoot k)) (sectionRatio k) := by
  rw [fixed]
  exact ⟨by rintro ⟨v,h⟩;exact ⟨v,h,(pathSection h.1 k (restore h)).2⟩,
    fun ⟨v,h,_⟩ => ⟨v,h⟩⟩

end V13.Orbit
