import LatticeRows

/-!
A Boolean test at every pair of integer parameters. The fully expanded
count criterion has no quantification over real coordinates on the test
side. Full enumeration is a specification and grows very quickly.
-/
open V13.Orbit.Extreme
namespace V13.Orbit.Motion

variable {n k N : ℕ} {r : Fin n} {p : Fin n → Fin n}

/-- Finite rankings suffice even when the original labels were padded. -/
def rootedI (r : Fin n) (p : Fin n → Fin n) : Bool :=
  decide (∃ d : Fin n → Fin n, ∀ i, i ≠ r → (d (p i)).val < (d i).val)

theorem rootedI_iff : rootedI r p = true ↔ rooted r p := by
  rw [rootedI,decide_eq_true_eq]
  constructor
  · rintro ⟨d,h⟩
    exact ⟨fun i => (d i).val,h⟩
  intro h
  obtain ⟨d,dec,bd⟩ := heightBound h
  have nr := r.isLt
  simp only [Fintype.card_fin] at bd
  exact ⟨fun i => ⟨d i,by have := bd i;omega⟩,dec⟩

def atI (a : Lattice (Fin n) N) (r : Fin n) (p : Fin n → Fin n) (k : ℕ) : Bool :=
  decide (∃ (s : Finset (Fin n)) (q : Fin n → Fin (N+1)),
    s.card ≤ 6 ∧ (∀ i ∈ s, i ≠ r) ∧ testI (residualI a r p k s q) = true)

def meshI (r : Fin n) (p : Fin n → Fin n) (k N : ℕ) : Bool :=
  decide (∀ a : Lattice (Fin n) N, anchors a r = true → atI a r p k = true)

def allI (n k N : ℕ) : Bool :=
  decide (∀ (r : Fin n) (p : Fin n → Fin n), rootedI r p = true → meshI r p k N = true)

theorem meshI_iff (np : 0 < N) : meshI r p k N = true ↔ gridTest r p k N := by
  rw [meshI,decide_eq_true_eq,← finiteGrid_iff]
  unfold finiteGrid
  refine forall_congr' fun a => ?_
  rw [anchors_iff np]
  refine forall_congr' fun bx => ?_
  simp only [atI,decide_eq_true_eq,integerEquivalent np bx]

theorem allI_iff (np : 0 < N) :
    allI n k N = true ↔ ∀ (r : Fin n) (p : Fin n → Fin n), rooted r p → gridTest r p k N := by
  simp only [allI,decide_eq_true_eq,rootedI_iff,meshI_iff np]

theorem eventualAll (h : n < minimum) (k : ℕ) : ∃ M : ℕ, ∀ N ≥ M, allI n k N = true := by
  classical
  let T := {b : (Fin n × (Fin n → Fin n)) // rooted b.1 b.2}
  have each (b : T) := gridEventually ((lower _).mp h b.val.1 b.val.2 b.property k)
  choose f hf using each
  refine ⟨Finset.univ.sup f + 1,fun N le => (allI_iff (by omega)).mpr ?_⟩
  intro a q t
  let b : T := ⟨(a,q),t⟩
  exact hf b N ((Finset.le_sup (f:=f) (Finset.mem_univ _)).trans (by omega))

theorem exactTest (n : ℕ) : n < minimum ↔ ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ allI n k N = true := by
  constructor
  · intro h k
    obtain ⟨M,all⟩ := eventualAll h k
    exact ⟨M+1,Nat.succ_pos _,all _ (Nat.le_succ M)⟩
  intro all
  apply (lowerGrid _).mpr
  intro a q t k
  obtain ⟨m,pos,test⟩ := all k
  exact ⟨m,pos,(allI_iff pos).mp test a q t⟩

theorem belowFourteen :
    minimum = 14 ↔ ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ allI 13 k N = true := by
  rw [← exactTest];have := interval.2;omega

theorem atThirteen :
    minimum = 13 ↔ (∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ allI 12 k N = true) ∧
      (∃ k : ℕ, ∀ N : ℕ, 0 < N → allI 13 k N = false) := by
  rw [← exactTest]
  have neg := not_congr (exactTest 13)
  push Not at neg
  simp only [Bool.not_eq_true] at neg
  rw [← neg];omega

open MeasureTheory

theorem originalDiscrete (n : ℕ) :
    (∃ k : ℕ, ∀ N : ℕ, 0 < N → allI n k N = false) ↔
    ∃ m ≤ n, ∃ v : Fin m → EuclideanSpace ℝ (Fin 3),
      Function.Injective v ∧
      let K := convexHull ℝ (Set.range v)
      K.extremePoints ℝ = Set.range v ∧
      (interior K).Nonempty ∧
      let G := (volume.real K)⁻¹ • ∫ x in K, x
      G ∈ interior K ∧
      ∃! x, x ∈ frontier K ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ y ∈ frontier K, y ≠ x → dist y x < ε → ‖y-G‖ < ‖x-G‖ := by
  rw [← originalCount,← tests,exactTest]
  push Not
  simp

end V13.Orbit.Motion

#check V13.Orbit.Motion.originalDiscrete
#print V13.Orbit.Motion.allI
#print V13.Orbit.Motion.meshI
#print V13.Orbit.Motion.atI
#print axioms V13.Orbit.Motion.rootedI_iff
#print axioms V13.Orbit.Motion.meshI_iff
#print axioms V13.Orbit.Motion.eventualAll
#print axioms V13.Orbit.Motion.exactTest
#print axioms V13.Orbit.Motion.belowFourteen
#print axioms V13.Orbit.Motion.atThirteen
#print axioms V13.Orbit.Motion.originalDiscrete
