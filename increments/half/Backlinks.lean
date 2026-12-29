import Consecutive

/-! A persistent third terminal can be linked independently to either,
both or neither of the new vertices at each step. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join.Rails.Network
open SimpleGraph Triple
open scoped Classical

def attachA (N : Network) : Network := { N with graph := N.leftClose }
def attachB (N : Network) : Network := { N with graph := N.rightClose }

lemma attach_left (N : Network) (ha : N.a ≠ N.x) (hn : ¬N.graph.Adj N.a N.x) :
    N.attachA.T = 2*N.T ∧ N.attachA.U = 2*N.U ∧
    N.attachA.L = 2*N.L ∧ N.attachA.R = N.U+N.R ∧ N.attachA.C = N.L+N.C := by
  refine ⟨twice_total _ ha hn,?_,?_,?_,?_⟩
  · unfold attachA U leftClose
    simp only
    rw [root_edge (Set.mem_insert _ _) ha hn, Set.insert_eq_of_mem
      (by simp : N.x ∈ ({N.a,N.b,N.x} : Set (Fin N.size)))]
    omega
  · unfold attachA L leftClose
    simp only
    rw [root_edge (Set.mem_insert _ _) ha hn, Set.insert_eq_of_mem
      (by simp : N.x ∈ ({N.a,N.x} : Set (Fin N.size)))]
    omega
  · unfold attachA R U leftClose
    simp only
    rw [root_edge_right (by simp : N.x ∈ ({N.b,N.x} : Set (Fin N.size))) ha hn]
  · unfold attachA C L leftClose
    simp only
    rw [more_links ha hn,pair]

lemma attach_right (N : Network) (hb : N.b ≠ N.x) (hn : ¬N.graph.Adj N.b N.x) :
    N.attachB.T = 2*N.T ∧ N.attachB.U = 2*N.U ∧
    N.attachB.L = N.U+N.L ∧ N.attachB.R = 2*N.R ∧ N.attachB.C = N.R+N.C := by
  refine ⟨twice_total _ hb hn,?_,?_,?_,?_⟩
  · unfold attachB U rightClose
    simp only
    rw [root_edge (by simp : N.b ∈ ({N.a,N.b,N.x} : Set (Fin N.size))) hb hn,
      Set.insert_eq_of_mem (by simp : N.x ∈ ({N.a,N.b,N.x} : Set (Fin N.size)))]
    omega
  · unfold attachB L U rightClose
    simp only
    rw [root_edge_right (by simp : N.x ∈ ({N.a,N.x} : Set (Fin N.size))) hb hn,
      Set.insert_comm N.b N.a]
  · unfold attachB R rightClose
    simp only
    rw [root_edge (Set.mem_insert _ _) hb hn, Set.insert_eq_of_mem
      (by simp : N.x ∈ ({N.b,N.x} : Set (Fin N.size)))]
    omega
  · unfold attachB C R rightClose
    simp only
    rw [more_links hb hn,pair]

inductive Choice
  | plain
  | left
  | right
  | both

def choose (N : Network) : Choice → Network
  | .plain => N.next
  | .left => N.next.attachA
  | .right => N.next.attachB
  | .both => N.next.attachA.attachB

def Distinct (N : Network) := N.a ≠ N.x ∧ N.b ≠ N.x

theorem distinct (N : Network) (c : Choice) : (N.choose c).Distinct := by
  cases c <;> exact labels N

lemma double_link (N : Network) (h : N.Distinct) :
    N.next.attachA.attachB.T = 4*N.next.T ∧
    N.next.attachA.attachB.U = 4*N.next.U ∧
    N.next.attachA.attachB.L = 2*(N.next.U+N.next.L) ∧
    N.next.attachA.attachB.R = 2*(N.next.U+N.next.R) := by
  have hc := clear_after N h.1 h.2
  have he : ¬N.next.attachA.graph.Adj N.next.b N.next.x := by
    rintro (e|e)
    · exact hc.2.2.2 e
    have h' : (N.next.b=N.next.a ∧ N.next.x=N.next.x) ∨
      (N.next.x=N.next.a ∧ N.next.b=N.next.x) := e.2
    exact h'.elim (fun k => pq N.size k.1.symm) (fun k => hc.2.1 k.2)
  have h1 := attach_left N.next hc.1 hc.2.2.1
  have h2 := attach_right N.next.attachA hc.2.1 he
  omega

lemma diff (N : Network) : N.D = (N.L:ℤ)-N.R := sign_eq _ _ _ _

theorem choose_delta (N : Network) (h : N.Distinct) (c : Choice) :
    (N.choose c).D = match c with
      | .plain => N.D
      | .left => N.D - (N.U:ℤ) - N.R
      | .right => N.D + (N.U:ℤ) + N.L
      | .both => 2*N.D := by
  have hc := clear_after N h.1 h.2
  have h1 := attach_left N.next hc.1 hc.2.2.1
  have h2 := attach_right N.next hc.2.1 hc.2.2.2
  have h3 := double_link N h
  have h4 := recurrence N
  cases c <;> simp only [choose,diff] <;> omega

#print axioms choose_delta
end OMA.S_half_connected_spanning_subgraphs.Join.Rails.Network
