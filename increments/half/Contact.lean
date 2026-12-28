import Switch
/-! A common set of split subgraphs controls all assignments of the singly
available terminal edges. A contact shared in the host remains unrestricted. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join.Switch
open SimpleGraph
open scoped Classical
variable {n : ℕ} {a b i j : Fin n} {G H : SimpleGraph (Fin n)}
variable {X Z : Set (Fin n)}

def Single (a b : Fin n) (H G : SimpleGraph (Fin n)) (i : Fin n) :=
  (G.Adj a i ∨ G.Adj b i) ∧ ¬(H.Adj a i ↔ H.Adj b i)

def Consistent (a b : Fin n) (H G : SimpleGraph (Fin n)) (X : Set (Fin n)) :=
  ∀ i j, Single a b H G i → Single a b H G j → (inside a b G).Reachable i j →
    (i ∈ X ↔ j ∈ X)

def spread (a b : Fin n) (H G : SimpleGraph (Fin n)) (X : Set (Fin n)) :=
  {j | ∃ i, Single a b H G i ∧ i ∈ X ∧ (inside a b G).Reachable i j}

lemma spread_clean (hx : Clean a b X) (H G : SimpleGraph (Fin n)) :
    Clean a b (spread a b H G X) := by
  have pass {i j} (r : (inside a b G).Reachable i j) :
      (i ≠ a ∧ i ≠ b) → (j ≠ a ∧ j ≠ b) := by
    obtain ⟨p⟩ := r
    induction p with
    | nil => exact id
    | cons e _ ih => exact fun _ => ih e.2.2
  have can (j) (h : j ∈ spread a b H G X) : j ≠ a ∧ j ≠ b := by
    obtain ⟨i,_,hi,hr⟩ := h
    exact pass hr ⟨fun e => hx.1 (e ▸ hi),fun e => hx.2 (e ▸ hi)⟩
  exact ⟨fun h => (can a h).1 rfl, fun h => (can b h).2 rfl⟩

lemma spread_uniform (a b : Fin n) (H G : SimpleGraph (Fin n)) (X : Set (Fin n)) :
    Uniform a b G (spread a b H G X) := by
  intro i j h
  constructor
  · rintro ⟨w,hw,hx,hr⟩
    exact ⟨w,hw,hx,hr.trans h⟩
  · rintro ⟨w,hw,hx,hr⟩
    exact ⟨w,hw,hx,hr.trans h.symm⟩

lemma spread_agrees (hc : Consistent a b H G X) (hi : Single a b H G i) :
    i ∈ spread a b H G X ↔ i ∈ X := by
  constructor
  · rintro ⟨w,hw,hx,hr⟩
    exact (hc _ _ hw hi hr).mp hx
  · exact fun h => ⟨i,hi,h,Reachable.refl _⟩

lemma single_move (hz : Clean a b Z) :
    Single a b H (move a b Z G) i ↔ Single a b H G i := by
  unfold Single
  rw [contact hz]

lemma consistent_move (hz : Clean a b Z) :
    Consistent a b H (move a b Z G) X ↔ Consistent a b H G X := by
  unfold Consistent
  simp only [single_move hz,inside_move]

noncomputable def route (a b : Fin n) (H : SimpleGraph (Fin n)) (X : Set (Fin n))
    (G : SimpleGraph (Fin n)) := move a b (spread a b H G X) G

theorem twice (hx : Clean a b X) (H : SimpleGraph (Fin n)) :
    Function.Involutive (route a b H X) := by
  intro G
  have hz := spread_clean hx H G
  have hsame : spread a b H (route a b H X G) X = spread a b H G X := by
    unfold route spread at *
    simp only [single_move hz,inside_move]
  unfold route at *
  rw [hsame,invol hz]

private lemma edge_choice (hx : Clean a b X) (hz : Clean a b Z)
    (h : Single a b H G i → (i ∈ Z ↔ i ∈ X)) :
    ((move a b Z G).Adj a i → H.Adj a i) ∧ ((move a b Z G).Adj b i → H.Adj b i) ↔
    (G.Adj a i → (move a b X H).Adj a i) ∧ (G.Adj b i → (move a b X H).Adj b i) := by
  unfold Single at h
  by_cases hi : i ∈ X <;> by_cases hj : i ∈ Z
  · rw [moved_a hz hj,moved_b hz hj,moved_a hx hi,moved_b hx hi]
    tauto
  · rw [same_a hz hj,same_b hz hj,moved_a hx hi,moved_b hx hi]
    tauto
  · rw [moved_a hz hj,moved_b hz hj,same_a hx hi,same_b hx hi]
    tauto
  · rw [same_a hz hj,same_b hz hj,same_a hx hi,same_b hx hi]

theorem routed_sub (hx : Clean a b X) (hc : Consistent a b H G X) :
    route a b H X G ≤ H ↔ G ≤ move a b X H := by
  let Z := spread a b H G X
  have hz : Clean a b Z := spread_clean hx H G
  have hc' (i : Fin n) := edge_choice (i:=i) hx hz (spread_agrees hc)
  have bare (i j) (ia : i ≠ a) (ib : i ≠ b) (ja : j ≠ a) (jb : j ≠ b)
      (A : SimpleGraph (Fin n)) (W : Set (Fin n)) :
      (move a b W A).Adj i j ↔ A.Adj i j := by
    change A.Adj (perm a b W i j) (perm a b W j i) ↔ _
    rw [fixed ia ib,fixed ja jb]
  constructor
  · intro le
    have htu (i) := (hc' i).mp ⟨fun h => le h,fun h => le h⟩
    intro i j e
    by_cases ia : i=a
    · subst i; exact (htu _).1 e
    by_cases ib : i=b
    · subst i; exact (htu _).2 e
    by_cases ja : j=a
    · subst j; exact ((htu _).1 e.symm).symm
    by_cases jb : j=b
    · subst j; exact ((htu _).2 e.symm).symm
    exact (bare i j ia ib ja jb H X).mpr (le ((bare i j ia ib ja jb G Z).mpr e))
  · intro le
    have htu (i) := (hc' i).mpr ⟨fun h => le h,fun h => le h⟩
    intro i j e
    by_cases ia : i=a
    · subst i; exact (htu _).1 e
    by_cases ib : i=b
    · subst i; exact (htu _).2 e
    by_cases ja : j=a
    · subst j; exact ((htu _).1 e.symm).symm
    by_cases jb : j=b
    · subst j; exact ((htu _).2 e.symm).symm
    exact (bare i j ia ib ja jb H X).mp (le ((bare i j ia ib ja jb G Z).mp e))

#print axioms twice
#print axioms routed_sub
end OMA.S_half_connected_spanning_subgraphs.Join.Switch
