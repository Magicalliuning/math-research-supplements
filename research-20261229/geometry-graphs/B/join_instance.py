"""Print a small Lean certificate for one two-terminal graph."""
import argparse
from verify_join import parse,validate

def proof(k, tag, L):
    return f'''  apply Words.check_counts (L := {L}) (r := 0) (l := l{tag}) (w := w{tag})
  · decide +kernel
  · have h : ({L}).all (fun p => decide (p.1 < p.2)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [Words.twoCounts, Words.pairTest, Words.guess, Words.support_shift, Words.bulk_shift]
    decide +kernel'''

def section(n, rec, tag, t, offset):
    k=rec["size"]
    m,c,y,b=map(rec.get,("m","C","Y","B"))
    E=",".join(f"({x},{z})" for x,z in rec["edges"])
    A=f"edges{tag}"
    L=f"((0,1)::{A})"
    graph=f"H{tag}" if not t else f"(H{tag} ⊔ link 0 1)"
    i1=2*y if t else y
    return f'''
def {A} : List (Fin {k} × Fin {k}) :=
  [{E}]

def H{tag} : SimpleGraph (Fin {k}) := listed {A}.toFinset
def G{tag} : SimpleGraph (Fin {k}) := {graph}

private def l{tag} : List (Fin {k}) := [{",".join(map(str,range(1,k)))}]
private def w{tag} (i : Fin {k}) : ℕ :=
  if i.val = 0 then 0 else 2^{k-1} + 2^(i.val-1)

private theorem omit{tag} : ¬H{tag}.Adj 0 1 := by
  change ¬((0 : Fin {k}) ≠ 1 ∧ ((0,1) ∈ {A}.toFinset ∨ (1,0) ∈ {A}.toFinset))
  decide +kernel

private theorem count{tag} :
    connectingCount H{tag} = {c} ∧ 2 ^ H{tag}.edgeSet.ncard = 2 ^ {m} := by
{proof(k,tag,A)}

private theorem plus{tag} :
    connectingCount (H{tag} ⊔ link 0 1) = {y}+{c} ∧
      2 ^ (H{tag} ⊔ link 0 1).edgeSet.ncard = 2 ^ ({m}+1) := by
  unfold H{tag}
  rw [← list_link]
{proof(k,tag,L)}

private theorem stats{tag} : Stats G{tag} 0 1 {m+t} {i1} {b} :=
  (make_stats (B := {b}) (Y := {y}) (C := {c}) (m := {m}) (by decide)
    omit{tag} count{tag} plus{tag} (by decide +kernel)).{1+t}

def embed{tag} : Fin {k} ↪ Fin {n} where
  toFun i := ⟨if i.val < 2 then {n-2}+i.val else {offset}+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel
'''

def render(z,suffix):
    n,k,m,t,c=z["n"],z["k"],z["m"],z["t"],z["connected"]
    name=f"Case{n}{suffix}"
    left=section(n,z["left"],"L",t,0)
    right=section(n,z["right"],"R",0,k)
    return f'''import JoinLink
import LocalPack

/-! Both local counts are computed from the edge lists by the kernel.
The terminal embeddings place the shared vertices at the last two labels. -/

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.{name}
open RootDP Join

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
{left}
{right}
private theorem frame : Frame embedL embedR 0 1 0 1 := by
  constructor <;> decide +kernel

def graph : SimpleGraph (Fin {n}) := GL.map embedL ⊔ GR.map embedR

theorem checked : IsHalfConnected graph ∧ graph.edgeSet.ncard = {m} ∧
    connectingCount graph = {c} := by
  exact join_stats (C := {c}) (M := {m}) frame omitR statsL statsR
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem witness : ∃ G : SimpleGraph (Fin {n}), IsHalfConnected G := ⟨graph,checked.1⟩

#print axioms checked
#print axioms witness

end OMA.S_half_connected_spanning_subgraphs.{name}'''

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("file")
    p.add_argument("--index",type=int,default=0,choices=range(8))
    a=p.parse_args()
    z=parse(a.file)[a.index]
    validate(z,quick=True)
    print(render(z,"" if a.index==0 else "abcdefgh"[a.index]))
