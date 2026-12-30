import LongAxis

/-!
The eleven recorded parent strings, with root zero made fixed.
This checks only the rooted isomorphisms for these inputs. No completeness
claim about a reported residual list is used.
-/
namespace V13.LongAxis
abbrev Case := Fin 11

def listed : Case → Parent := ![
  ![0,0,1,2,3,4,0,6,7,8,9,10,10],
  ![0,0,1,2,3,4,4,0,7,8,9,10,11],
  ![0,0,1,2,3,0,5,6,7,8,9,9,11],
  ![0,0,1,2,3,0,5,6,7,8,9,10,10],
  ![0,0,1,2,3,3,0,6,7,8,9,10,11],
  ![0,0,1,2,0,4,5,6,7,8,9,9,11],
  ![0,0,1,2,0,4,5,6,7,8,9,10,10],
  ![0,0,1,2,2,0,5,6,7,8,9,10,11],
  ![0,0,1,0,3,4,5,6,7,8,9,9,11],
  ![0,0,1,0,3,4,5,6,7,8,9,10,10],
  ![0,0,1,2,3,1,5,6,7,8,9,10,11]]

def attachment : Case → Attach := ![0,0,1,0,0,1,0,0,1,0,2]
def origin : Case → Node := ![6,5,7,7,4,8,8,3,9,9,12]

def permutation : Case → (Node → Node) := ![
  ![11,10,9,8,7,6,0,1,2,3,4,5,12],
  ![5,4,3,2,1,0,7,8,9,10,11,12,6],
  ![12,11,9,8,7,6,5,0,1,2,3,4,10],
  ![11,10,9,8,7,6,5,0,1,2,3,4,12],
  ![4,3,2,1,0,6,7,8,9,10,11,12,5],
  ![12,11,9,8,7,6,5,4,0,1,2,3,10],
  ![11,10,9,8,7,6,5,4,0,1,2,3,12],
  ![3,2,1,0,5,6,7,8,9,10,11,12,4],
  ![12,11,9,8,7,6,5,4,3,0,1,2,10],
  ![11,10,9,8,7,6,5,4,3,0,1,2,12],
  ![4,3,2,1,5,6,7,8,9,10,11,12,0]]

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem relabel : ∀ t : Case, permutation t (origin t) = 0 ∧
    (∀ i j, permutation t i = permutation t j → i=j) ∧
    ∀ i, permutation t (twig (attachment t) (origin t) i) = listed t (permutation t i) := by
  decide +kernel

noncomputable def iso (t : Case) : Node ≃ Node :=
  Equiv.ofBijective (permutation t) (by
    have h : Function.Injective (permutation t) := fun i j => (relabel t).2.1 i j
    exact ⟨h,Finite.surjective_of_injective h⟩)

theorem iso_eq (t : Case) (i : Node) :
    iso t (twig (attachment t) (origin t) i) = listed t (iso t i) :=
  (relabel t).2.2 i

theorem originalRooted (t : Case) : V13.Orbit.rooted 0 (listed t) := by
  obtain ⟨rank,down⟩ := twigRooted (attachment t) (origin t)
  refine ⟨rank ∘ (iso t).symm,fun j => ?_⟩
  obtain ⟨i,rfl⟩ := (iso t).surjective j
  intro h
  have nz : i ≠ origin t := by
    intro e
    rw [e] at h
    exact h (relabel t).1
  rw [Function.comp_apply,Function.comp_apply,← iso_eq,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact down _ nz

end V13.LongAxis
#print axioms V13.LongAxis.relabel
#print axioms V13.LongAxis.originalRooted
