import WireTests

/-!
# Strict difference between recovering all counts and recovering the slack
Liuning Peng, developed with OpenAI Codex (GPT-6).
-/
namespace ForestWords.Four.TwoRoutes

abbrev V := Fin 9
def p : Port → V := ![0,1,2,3]
def chain : List (Edge V) := [(0,4),(4,5),(5,6),(6,7),(7,8),(8,1)]
def fan : List (Edge V) := [(0,4),(4,5),(5,1),(0,6),(6,1),(0,7),(7,1)]
def caps : List (Edge V) := [(0,2),(1,3)]

lemma inj : Function.Injective p := by
  exact (by decide +kernel : ∀ i j : Port, p i = p j → i = j)

theorem checkLists : clean (marks p ++ (chain ++ caps)) ∧ clean (marks p ++ (fan ++ caps)) :=
  by decide +kernel

def evaluate (l : List (Edge V)) : Vec :=
  fun j => compute Fin.val ((trial j).map (send p)) l

theorem sound (l : List (Edge V)) : signature p l = evaluate l := by
  funext i
  unfold signature vec evaluate
  rw [compute_eq,toEq]
  rfl

set_option maxHeartbeats 6000000 in
lemma allTwelve : ∀ i : Fin 12, compact (evaluate chain) i = compact (evaluate fan) i :=
  by decide +kernel

theorem sameSlack : exteriorEqual p chain fan := by
  rw [← compact_iff inj, sound, sound]
  exact funext allTwelve

theorem countsDiffer : signature p chain 0 = 64 ∧ signature p fan 0 = 114 := by
  rw [sound,sound]
  decide +kernel

theorem strict : ¬ agree p chain fan ∧ exteriorEqual p chain fan := by
  refine ⟨fun a => ?_,sameSlack⟩
  have t : signature p chain 0 = signature p fan 0 :=
    congrArg Nat.cast (a 0)
  rw [countsDiffer.1,countsDiffer.2] at t
  contradiction

set_option maxHeartbeats 6000000 in
theorem nonzero : defect (signature p (chain ++ caps)) = 15876 ∧
    defect (signature p (fan ++ caps)) = 15876 := by
  rw [sound,sound]
  decide +kernel

end ForestWords.Four.TwoRoutes
