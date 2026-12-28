"""Supply a different incidence statistic, both integer profiles, and a Lean proof.
Input is our own joined graph. The argument does not assume different degree lists.
"""
from verify_join import parse,validate,certificate,full_poly,twist,require
from collections import Counter
from pathlib import Path
import json,sys

def invariant(z):
    n,E=z["n"],z["edges"]
    adj=[set() for _ in range(n)]
    for i,j in E:
        adj[i].add(j)
        adj[j].add(i)
    return [(len(s),Counter(len(adj[j]) for j in s)) for s in adj]

def check(z):
    validate(z,quick=True)
    n,k,e=z["n"],z["k"],z["edges"]
    require(z["by_size"]==full_poly(n,k,e),"frontier polynomial")
    z1=certificate(n,k,twist(n,k,e))
    require(z["by_size"]==z1["by_size"],"coefficient mismatch")
    require(z1["by_size"]==full_poly(n,k,z1["edges"]),"twist frontier")
    a,b=invariant(z),invariant(z1)
    for v in [n-2,n-1]+list(range(n-2)):
        for d in range(1,n):
            u,q=a[v][0],a[v][1][d]
            counts=[w[d] for x,w in b if x==u]
            if q not in counts:
                print(n,"vertex",v,"valency",u,"neighbors of degree",d,"number",q,
                      "alternative counts",counts,flush=True)
                return v,d,z1
    raise ValueError("no one-step refinement")

def emit(z,v,d):
    n,k,t=z["n"],z["k"],z["t"]
    A=n-k
    both="  simp only [← list_link, lifted, listed_union, lift_to_list, merge_lists, incident_fast, degree_fast]" if t else \
         "  simp only [lifted, listed_union, lift_to_list, merge_lists, incident_fast, degree_fast]"
    return f"""import Joined{n}
import JoinTwist
import QuickDegree

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case{n}
open RootDP Join

set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def reversedR : Fin {A} ↪ Fin {n} where
  toFun i := ⟨if i.val < 2 then {n-1}-i.val else {k}+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

def alternative : SimpleGraph (Fin {n}) := GL.map embedL ⊔ GR.map reversedR

theorem alternative_half : IsHalfConnected alternative := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin {A}) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  exact (twist_half (H := GL) h₁ h₂ h₃).mp checked.1

theorem separate : IsEmpty (graph ≃g alternative) := by
  apply distinguish {v} {d}
  unfold graph alternative GL HL GR HR
{both}
  decide +kernel

theorem pair : ∃ A B : SimpleGraph (Fin {n}),
    IsHalfConnected A ∧ IsHalfConnected B ∧ IsEmpty (A ≃g B) :=
  ⟨_,_,checked.1,alternative_half,separate⟩

#print axioms pair

end OMA.S_half_connected_spanning_subgraphs.Case{n}"""

if __name__=="__main__":
    z=parse(sys.argv[1])[0]
    v,d,w=check(z)
    n=z["n"]
    Path(f"Swap{n}.lean").write_text(emit(z,v,d)+"\n")
    Path(f"swapped{n}.json").write_text(json.dumps([z,w])+"\n")
