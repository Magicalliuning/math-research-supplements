import Rung

/-! Repeated growth preserving a signed unit. The approaching-terminal
statistics also show why this growth cannot finish the half construction. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join.Rails
open SimpleGraph Triple
open scoped Classical

structure Network where
  size : ℕ
  graph : SimpleGraph (Fin size)
  a : Fin size
  b : Fin size
  x : Fin size

namespace Network
def next (N : Network) : Network :=
  ⟨N.size+2,rung N.graph N.a N.b,p _,q _,N.x.succ.succ⟩
def rounds (N : Network) : ℕ → Network
  | 0 => N
  | k+1 => (rounds N k).next

noncomputable def U (N : Network) := Z N.graph {N.a,N.b,N.x}
noncomputable def L (N : Network) := Z N.graph {N.a,N.x}
noncomputable def R (N : Network) := Z N.graph {N.b,N.x}
noncomputable def C (N : Network) := connectingCount N.graph
noncomputable def T (N : Network) := 2^N.graph.edgeSet.ncard
noncomputable def D (N : Network) := Delta N.graph N.a N.b N.x
def Clear (N : Network) := N.a ≠ N.x ∧ N.b ≠ N.x ∧
  ¬ N.graph.Adj N.a N.x ∧ ¬ N.graph.Adj N.b N.x

lemma Z_mono {n : ℕ} (G : SimpleGraph (Fin n)) {R S : Set (Fin n)} (hs : R ⊆ S) :
    Z G R ≤ Z G S := by
  unfold Z ways
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  rintro A ⟨hle,h⟩
  refine ⟨hle,?_⟩
  intro i
  obtain ⟨r,hr,he⟩ := h i
  exact ⟨r,hs hr,he⟩

lemma bounds (N : Network) : N.C ≤ N.L ∧ N.C ≤ N.R ∧ N.L ≤ N.U ∧ N.R ≤ N.U ∧ N.U ≤ N.T := by
  unfold C L R U T
  rw [← singleton N.graph N.x,← all_count]
  refine ⟨Z_mono _ (by simp), Z_mono _ (by simp),Z_mono _ ?_,Z_mono _ ?_,?_⟩
  · intro i hi; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at *;tauto
  · intro i hi; exact Or.inr hi
  · exact Set.ncard_le_ncard (fun _ h => h.1)

theorem recurrence (N : Network) :
    N.next.U = 2*(N.U+N.R+N.L+N.C) ∧
    N.next.L = N.U+N.R+2*N.L+2*N.C ∧
    N.next.R = N.U+2*N.R+N.L+2*N.C ∧
    N.next.T = 8*N.T ∧ N.next.D = N.D := by
  refine ⟨?_,?_,?_,turn_total _ _ _,rung_delta _ _ _ _⟩
  · have h := rung_both N.graph N.a N.b {N.x}
    rw [one_lift,singleton] at h
    exact h
  · have h := rung_left N.graph N.a N.b {N.x}
    rw [one_lift,singleton] at h
    exact h
  · have h := rung_right N.graph N.a N.b {N.x}
    rw [one_lift,singleton] at h
    exact h

theorem grow (N : Network) (k : ℕ) :
    (N.rounds k).D = N.D ∧ (N.rounds k).size = N.size+2*k ∧
    (N.rounds k).T = 8^k*N.T := by
  induction k with
  | zero => simp [rounds]
  | succ k ih =>
    have h := recurrence (N.rounds k)
    rw [rounds]
    refine ⟨h.2.2.2.2.trans ih.1, ?_, ?_⟩
    · change (N.rounds k).size + 2 = _
      omega
    · rw [h.2.2.2.1,ih.2.2,pow_succ];ring

lemma two_step (N : Network) : N.next.next.U ≤ 52*N.U := by
  have h := recurrence N
  have h1 := (recurrence N.next).1
  have h2 := bounds N
  have h3 := bounds N.next
  omega

theorem two_step_iter (N : Network) (k : ℕ) :
    (N.rounds (2*k)).U ≤ 52^k*N.U := by
  induction k with
  | zero => simp [rounds]
  | succ k ih =>
    rw [Nat.mul_succ,rounds,rounds,pow_succ',mul_assoc]
    exact (two_step _).trans (Nat.mul_le_mul_left _ ih)

theorem eight (N : Network) (k : ℕ) : 2*(N.rounds (8+k)).U < (N.rounds (8+k)).T := by
  induction k with
  | zero =>
    have h := two_step_iter N 4
    have hb := (N.bounds).2.2.2.2
    have ht : 0 < N.T := Nat.two_pow_pos _
    rw [(grow N 8).2.2]
    norm_num at h ⊢
    omega
  | succ k ih =>
    change 2*(N.rounds (8+k)).next.U < (N.rounds (8+k)).next.T
    have h := recurrence (N.rounds (8+k))
    have hb := bounds (N.rounds (8+k))
    omega

#print axioms grow
#print axioms eight
end Network
end OMA.S_half_connected_spanning_subgraphs.Join.Rails
