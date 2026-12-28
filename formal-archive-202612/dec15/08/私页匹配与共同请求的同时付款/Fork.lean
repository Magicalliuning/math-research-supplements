import Std

set_option autoImplicit false
namespace Fork

-- a,b,c,d,e,p,q,r,t use 0,1,2,3,4,5,6,7,8.
def edge (x y : Nat) := 10 * min x y + max x y
def tri (a b c : Nat) := [edge a b, edge b c, edge c a]
def marker (s t : Nat) := tri 0 1 2 ++ tri 0 3 4 ++ tri s t 8

-- The first two hits in a 4-list defect use bp,dq. W has vertices s,t,8.
def check4 (s t i j : Nat) : Bool :=
  let A := tri 1 5 8
  let B := tri 3 6 8
  let T := tri 0 s t
  let U := tri 0 2 i
  let V := tri 0 4 j
  let L := A ++ B ++ T ++ U ++ V
  let X := marker s t
  decide L.Nodup && decide X.Nodup &&
    (L.all (fun e => X.contains e || [5,6,7,15,26,27,36,45,47].contains e ||
       A.contains e || B.contains e))

theorem four :
    check4 1 3 6 5 = true ∧ check4 1 6 7 5 = true ∧ check4 5 3 6 7 = true ∧
    (tri 1 5 8 ++ tri 3 6 8 ++ tri 0 5 6).Nodup := by decide

def check3 (L : List Nat) : Bool :=
  let P := tri 0 1 4 ++ tri 0 2 6 ++ tri 0 3 5 ++ tri 1 8 5 ++ L
  decide P.Nodup && P.all (fun e => (marker 1 4).contains e ||
     [6,26,5,35,15,58,37,47,78].contains e)

theorem three :
    check3 (tri 3 4 7) = true ∧ check3 (tri 4 8 7) = true := by decide

/-- Every way of choosing one page on each of the two bases uses a
    particular purchased edge. Therefore a whole base is covered. -/
theorem one_base {I J : Type} (hitL : I → Prop) (hitR : J → Prop)
    (all : ∀ i j, hitL i ∨ hitR j) : (∀ i, hitL i) ∨ (∀ j, hitR j) := by
  by_cases ok : ∀ i, hitL i
  · exact Or.inl ok
  · right
    intro j
    exact Classical.byContradiction fun h =>
      ok (fun i => (all i j).resolve_right h)

theorem region_cost (m b f rank total covered : Nat)
    (invoice : total + rank ≤ m+b+f)
    (budget : b+f ≤ m+rank)
    (superset : covered ≤ total) : covered ≤ 2*m := by omega

theorem component_count (n k h w z : Nat)
    (bound : 2*k ≤ n+h) (edges : n = 2*z+w) (few : h+w ≤ 3) :
    k ≤ z+1 := by omega

#print axioms four
#print axioms three
#print axioms one_base
#print axioms region_cost
#print axioms component_count
end Fork
