import TwoBranches

/-! In a projected solution a separating pair of tight tests can absorb
arbitrary prescribed changes of their right hand sides. A third tight step
is therefore necessary for lift failure at any such point. -/

noncomputable section
namespace V13.Orbit.Extreme
variable {ι : Type} {v : ι → E} {r : ι} {p : ι → ι} {a b c : E}

def onlyTwo (v : ι → E) (r : ι) (p : ι → ι) (a b : E) :=
  ∀ f : Fin 2 ↪ ι, (∀ j, activeOnly v r p a b (f j)) →
    ∀ i, activeOnly v r p a b i → i ∈ Set.range f

theorem pairSolves (separate : fixedPlane v r p a b)
    (few : onlyTwo v r p a b) (q : ι → ℝ) :
    ∃ A B : ℝ, ∀ i, activeOnly v r p a b i →
      A * loss v p a i + B * mix v p a b i = q i := by
  obtain ⟨f,active,ker⟩ := separate
  let L : Two →ₗ[ℝ] Two := LinearMap.pi fun j => flatRow v p a b (f j)
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    exact ker x fun j => congrFun hx j
  obtain ⟨u,eq⟩ := (LinearEquiv.ofInjectiveEndo L inj).surjective (q ∘ f)
  refine ⟨u 0,u 1,fun i h => ?_⟩
  obtain ⟨j,rfl⟩ := few f active i h
  exact congrFun eq j

theorem pairLifts (separate : fixedPlane v r p a b) (few : onlyTwo v r p a b)
    (c : E) : heightLP v r p a b c := by
  obtain ⟨A,B,eq⟩ := pairSolves separate few (fun i => -loss v p c i)
  refine ⟨A,B,0,0,fun i h => ?_⟩
  rw [eq i h,zero_mul,zero_mul,add_zero,add_zero,neg_add_cancel]

variable [Fintype ι]

theorem pairSolid (bx : box v r) (tree : rooted r p) (span : generates a b c)
    (na : a ≠ 0) (ok : flatSteps v r p a b) (separate : fixedPlane v r p a b)
    (few : onlyTwo v r p a b) : ∃ m ≤ Fintype.card ι, attainable m :=
  fromHeightLP bx tree span na ok (pairLifts separate few c)

theorem thirdIfExcluded (span : generates a b c) (na : a ≠ 0)
    (ok : flatSteps v r p a b) (separate : fixedPlane v r p a b) (bad : excludes v r p) :
    ∃ f : Fin 2 ↪ ι, (∀ j, activeOnly v r p a b (f j)) ∧
      ∃ i, activeOnly v r p a b i ∧ i ∉ Set.range f := by
  have h : ¬onlyTwo v r p a b :=
    fun few => (linearLift span na ok).mpr (pairLifts separate few c) bad
  unfold onlyTwo at h
  push Not at h
  exact h

end V13.Orbit.Extreme
#print axioms V13.Orbit.Extreme.pairSolves
#print axioms V13.Orbit.Extreme.pairSolid
#print axioms V13.Orbit.Extreme.thirdIfExcluded
