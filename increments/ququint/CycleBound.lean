import Strip

/-!
# An equivalent inequality for one product vector and five phases
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace QuquintCycle
open OMA.S_two_ququint_maximal_stabilizer_entropy QuquintDeficit Finset
noncomputable section

def windowCost (u : F2) (q : F2 → ℂ) :=
  let c := collisions u q 0
  25/24 * (c - 1/13)^2 + ∑ w ∈ S, (collisions u q w - (1-c)/24)^2

def axisCost (u : F2) (q : F2 → ℂ) :=
  (collisions u q 0 - 49/625)^2 + 2 * ∑ w ∈ S, (collisions u q w - 24/625)^2

structure Candidate (u : F2) (q : F2 → ℂ) : Prop extends Data u q where
  small : windowCost u q < 6/105625
  first : 625/48 * axisCost u q < margin q
  pair : 625/24 * axisCost u q < margin q + margin (twice u q)
  budget : fixedEnergy u q < 49/625

def OrbitBound : Prop :=
  ∀ (u : F2) (i : Fin 2), u i ≠ 0 →
    ∀ q, Candidate u q →
    ∀ a : F2 → ℂ, (∀ x, x i = 0 → ‖a x‖^2 = pop u q x) →
    49/625 - fixedEnergy u q ≤ remaining u (build u i q a)

theorem choose (ψ : F2 → ℂ) (hn : IsNormalized ψ) (hw : QuquintFrame.window ψ)
    (hb : purity ψ < 49/625) (full : ∀ x, ψ x ≠ 0) :
    ∃ (u : F2) (i : Fin 2), u i ≠ 0 ∧ Candidate u (edges u ψ) := by
  obtain ⟨u,hu,hd,hp⟩ := deficitPair ψ hn
  have nz := (mem_erase.mp hu).1
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  have le : axisCost u (edges u ψ) ≤ QuquintDeficit.residual ψ := by
    rw [axisCost, coll_edges u ψ full, QuquintDeficit.residual]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨u,i,hi, data_of u ψ hn full, ?_, ?_, ?_, ?_⟩
  · unfold windowCost
    rw [coll_edges u ψ full]
    exact hw
  · rw [margin_edges]
    linarith only [le,hd,hb]
  · rw [twice_edges u ψ full,margin_edges,margin_edges]
    linarith only [le,hp,hb]
  · rw [separate nz ψ hn full] at hb
    have h : 0 ≤ remaining u ψ := by unfold remaining; positivity
    linarith only [h,hb]

theorem anchorOnly (u : F2) (i : Fin 2) (q a b : F2 → ℂ)
    (h : ∀ x, x i = 0 → a x = b x) : build u i q a = build u i q b := by
  have hb : base i a = base i b := by
    funext x
    by_cases e : x i = 0
    · simp [base,e,h _ e]
    · simp [base,e]
  funext x
  simp only [build,hb]

theorem five (i : Fin 2) : (univ.filter fun x : F2 => x i = 0).card = 5 := by
  have ht : ∀ j : Fin 2, (univ.filter fun x : F2 => x j = 0).card = 5 := by decide
  exact ht i

theorem global_iff :
    (∀ z, IsNormalized z → (49/625 : ℝ) ≤ purity z) ↔ OrbitBound := by
  constructor
  · intro global u i hi q hq a ha
    obtain ⟨hn,h,_,he⟩ := realise hi hq.toData a ha
    have nz : u ≠ 0 := fun e => hi (congrFun e i)
    have ge := global _ hn
    rw [separate nz _ hn h, he] at ge
    linarith only [ge]
  · intro hh z hz
    by_contra! bad
    obtain ⟨ψ,hn,hw,hb,full⟩ := fullWitness z hz bad
    obtain ⟨u,i,hi,hq⟩ := choose ψ hn hw hb full
    have nz : u ≠ 0 := fun e => hi (congrFun e i)
    have bound := hh u i hi _ hq ψ fun x _ => (populations u ψ full x).symm
    rw [rebuild hi ψ hn full] at bound
    rw [separate nz ψ hn full] at hb
    linarith only [bound,hb]

end
end QuquintCycle
