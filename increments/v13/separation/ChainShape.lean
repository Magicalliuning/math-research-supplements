import TwoStarts
import SlackGram

/-! The only six seven-label tests left after the two-start argument. -/
open V13.Gram
noncomputable section
namespace V13.Separation

def chainEdges (k : Fin 6) : List (Entry 7) :=
  [link 0 1,link 1 2,link 2 3,link 3 4,link 4 5,link k.castSucc 6]

structure ChainShape (D : ℕ) (k : Fin 6) (Y : Fin 7 → E) : Prop where
  pos : 0 < D
  nz : Y 0 ≠ 0
  rad : radii Y 0
  low : support Y (1/D*‖Y 0‖)
  edges : ∀ e ∈ chainEdges k, fits D Y e

variable {D : ℕ} {k : Fin 6} {Y : Fin 7 → E}

theorem ChainShape.direction (h : ChainShape D k Y) (a : Row 7) (i : Fin 7) :
    ∃ j, fits D Y (fromSupport a i j) := mark h.pos h.rad h.low a i

theorem ChainShape.initial (h : ChainShape D k Y) {e : Entry 7} (ok : fits D Y e) :
    ∀ t ∈ e::chainEdges k, fits D Y t :=
  List.forall_mem_cons.mpr ⟨ok,h.edges⟩

theorem encodes (dp : 0 < D) (small : 1/(D:ℝ) ≤ 1/215) (s : Sample Y (1/D)) :
    ∃ (k : Fin 6) (f : Fin 7 ≃ Fin 7), f 0 = 0 ∧ ChainShape D k (Y ∘ f) := by
  obtain ⟨f,k,root,steps,endStep⟩ := sevenPath s (by positivity) small
  refine ⟨k,f,root,dp,?_,?_,?_,?_⟩
  · simpa [root] using s.nz
  · intro i
    simp only [Function.comp_apply,root];exact s.rad _
  · intro u i
    obtain ⟨j,hj⟩ := s.low u (f i)
    obtain ⟨a,rfl⟩ := f.surjective j
    exact ⟨a,by simpa only [Function.comp_apply,root] using hj⟩
  simp only [chainEdges,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,fits_link dp,Function.comp_apply,root]
  have h0 : weakEdge (Y (f 0)) (Y (f 1)) (1/D*‖Y 0‖^2) := steps 0
  rw [root] at h0
  exact ⟨h0,steps 1,steps 2,steps 3,steps 4,endStep⟩

theorem eightFromChains (dp : 0 < D) (small : 1/(D:ℝ) ≤ 1/215)
    (no : ∀ k X, ¬ChainShape D k X)
    {ι : Type} [Fintype ι] {v : ι → E} {r : ι}
    (h : Shape v) (mono : monoAt (hull v) (v r)) :
    ∃ f : Fin 8 → ι, f 0 = r ∧ follows (Orbit.spoke v) f (1/D*‖Orbit.spoke v r‖) ∧
      grows (Orbit.spoke v) f (1/D*‖Orbit.spoke v r‖) ∧
      ∀ i j, i ≠ j → 1/D*‖Orbit.spoke v r‖ < ‖v (f i)-v (f j)‖ := by
  apply separated (m:=6) h mono (by positivity)
  intro X s
  obtain ⟨k,f,_,pass⟩ := encodes dp small s
  exact no k _ pass

end V13.Separation
#print axioms V13.Separation.encodes
#print axioms V13.Separation.eightFromChains
