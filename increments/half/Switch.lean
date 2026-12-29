import Assembly

/-! Exchange terminal incidences at a selected set of internal vertices.
Both terminals themselves are fixed. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join.Switch
open SimpleGraph
open scoped Classical
variable {n : ℕ} {a b i j : Fin n} {G H : SimpleGraph (Fin n)}

/-- At a marked vertex exchange its edges to a,b. -/
noncomputable def perm (a b : Fin n) (X : Set (Fin n)) (i j : Fin n) : Fin n :=
  if j ∈ X then Equiv.swap a b i else i

noncomputable def move (a b : Fin n) (X : Set (Fin n)) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := G.Adj (perm a b X i j) (perm a b X j i)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ e => e.ne rfl⟩

variable {X Z : Set (Fin n)}
def Clean (a b : Fin n) (X : Set (Fin n)) := a ∉ X ∧ b ∉ X

lemma fixed (hi : i ≠ a) (hj : i ≠ b) (X : Set (Fin n)) (j : Fin n) :
    perm a b X i j = i := by
  simp [perm,Equiv.swap_apply_of_ne_of_ne hi hj]

lemma stable (h : Clean a b X) (Z : Set (Fin n)) (i j : Fin n) :
    perm a b Z i j ∈ X ↔ i ∈ X := by
  by_cases ha : i=a
  · subst i; simp [perm,apply_ite (· ∈ X),h.1,h.2]
  by_cases hb : i=b
  · subst i; simp [perm,apply_ite (· ∈ X),h.1,h.2]
  rw [fixed ha hb]

lemma invol (hx : Clean a b X) (G : SimpleGraph (Fin n)) :
    move a b X (move a b X G) = G := by
  have he (i j : Fin n) : perm a b X (perm a b X i j) (perm a b X j i) = i := by
    by_cases h : j ∈ X
    · have hm := (stable hx X j i).mpr h
      unfold perm at hm
      simp only [perm, if_pos h, if_pos hm, Equiv.swap_apply_self]
    · have hm := mt (stable hx X j i).mp h
      unfold perm at hm
      simp only [perm, if_neg h, if_neg hm]
  ext i j
  change G.Adj (perm a b X (perm a b X i j) (perm a b X j i))
    (perm a b X (perm a b X j i) (perm a b X i j)) ↔ G.Adj i j
  rw [he,he]

lemma monotone (a b : Fin n) (X : Set (Fin n)) (le : G ≤ H) :
    move a b X G ≤ move a b X H := fun _ _ h => le h

lemma moved_a (hx : Clean a b X) (hi : i ∈ X) :
    (move a b X G).Adj a i ↔ G.Adj b i := by
  change G.Adj (perm a b X a i) (perm a b X i a) ↔ _
  simp [perm,hi,hx.1]
lemma moved_b (hx : Clean a b X) (hi : i ∈ X) :
    (move a b X G).Adj b i ↔ G.Adj a i := by
  change G.Adj (perm a b X b i) (perm a b X i b) ↔ _
  simp [perm,hi,hx.2]
lemma same_a (hx : Clean a b X) (hi : i ∉ X) :
    (move a b X G).Adj a i ↔ G.Adj a i := by
  change G.Adj (perm a b X a i) (perm a b X i a) ↔ _
  simp [perm,hi,hx.1]
lemma same_b (hx : Clean a b X) (hi : i ∉ X) :
    (move a b X G).Adj b i ↔ G.Adj b i := by
  change G.Adj (perm a b X b i) (perm a b X i b) ↔ _
  simp [perm,hi,hx.2]

lemma contact (hx : Clean a b X) (G : SimpleGraph (Fin n)) (i : Fin n) :
    ((move a b X G).Adj a i ∨ (move a b X G).Adj b i) ↔ (G.Adj a i ∨ G.Adj b i) := by
  by_cases hi : i ∈ X
  · rw [moved_a hx hi,moved_b hx hi,or_comm]
  rw [same_a hx hi,same_b hx hi]

def inside (a b : Fin n) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := G.Adj i j ∧ (i ≠ a ∧ i ≠ b) ∧ (j ≠ a ∧ j ≠ b)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma inside_move (a b : Fin n) (X : Set (Fin n)) (G : SimpleGraph (Fin n)) :
    inside a b (move a b X G) = inside a b G := by
  ext i j
  constructor
  · rintro ⟨he,hj,hk⟩
    change G.Adj (perm a b X i j) (perm a b X j i) at he
    rw [fixed hj.1 hj.2,fixed hk.1 hk.2] at he
    exact ⟨he,hj,hk⟩
  · rintro ⟨he,hj,hk⟩
    refine ⟨?_,hj,hk⟩
    change G.Adj (perm a b X i j) (perm a b X j i)
    rwa [fixed hj.1 hj.2,fixed hk.1 hk.2]

lemma touch_back (hx : Clean a b X) (ht : touches (move a b X G) a b) :
    touches G a b := by
  let P i := G.Reachable a i ∨ G.Reachable b i
  have ha : P a := Or.inl (Reachable.refl _)
  have hb : P b := Or.inr (Reachable.refl _)
  have mark (i) (h : (move a b X G).Adj a i ∨ (move a b X G).Adj b i) : P i :=
    ((contact hx G i).mp h).imp (fun e => e.reachable) (fun e => e.reachable)
  have step (i j) (h : (move a b X G).Adj i j) : P i ↔ P j := by
    by_cases ia : i=a
    · subst i; exact iff_of_true ha (mark j (Or.inl h))
    by_cases ib : i=b
    · subst i; exact iff_of_true hb (mark j (Or.inr h))
    by_cases ja : j=a
    · subst j; exact iff_of_true (mark i (Or.inl h.symm)) ha
    by_cases jb : j=b
    · subst j; exact iff_of_true (mark i (Or.inr h.symm)) hb
    change G.Adj (perm a b X i j) (perm a b X j i) at h
    rw [fixed ia ib,fixed ja jb] at h
    exact or_congr (reach_iff a h) (reach_iff b h)
  have pass {i j} (hr : (move a b X G).Reachable i j) : P i ↔ P j := by
    obtain ⟨w⟩ := hr
    induction w with
    | nil => exact Iff.rfl
    | cons he _ ih => exact (step _ _ he).trans ih
  intro i
  exact (ht i).elim (fun h => (pass h).mp ha) (fun h => (pass h).mp hb)

theorem same_totals (hx : Clean a b X) (H : SimpleGraph (Fin n)) :
    2 ^ (move a b X H).edgeSet.ncard = 2 ^ H.edgeSet.ncard ∧
    (wired (move a b X H) a b).ncard = (wired H a b).ncard := by
  have inj : Function.Injective (move a b X) := (show Function.Involutive (move a b X)
      from invol hx).injective
  constructor
  · rw [← all_count,← all_count]
    refine Set.ncard_congr (fun G _ => move a b X G) ?_ (fun _ _ _ _ he => inj he) ?_
    · intro G hg
      change move a b X G ≤ H
      simpa only [invol hx] using monotone a b X (show G ≤ move a b X H from hg)
    · intro A ha
      exact ⟨move a b X A,monotone a b X ha,invol hx A⟩
  · refine Set.ncard_congr (fun G _ => move a b X G) ?_ (fun _ _ _ _ he => inj he) ?_
    · intro G hg
      refine ⟨?_,?_⟩
      · simpa only [invol hx] using monotone a b X hg.1
      · exact touch_back hx (by rw [invol hx];exact hg.2)
    · intro A ha
      exact ⟨move a b X A,⟨monotone a b X ha.1,touch_back hx
        (by rw [invol hx]; exact ha.2)⟩,invol hx A⟩

#print axioms same_totals
end OMA.S_half_connected_spanning_subgraphs.Join.Switch

namespace OMA.S_half_connected_spanning_subgraphs.Join.Switch
open SimpleGraph
open scoped Classical
variable {n : ℕ} {a b i j : Fin n} {G H : SimpleGraph (Fin n)}
variable {X Z : Set (Fin n)}

lemma clear_path (hab : a ≠ b) (hn : ¬G.Adj a b)
    (cross : ∀ i j, G.Adj a i → G.Adj b j → ¬(inside a b G).Reachable i j) :
    ¬G.Reachable a b := by
  intro h
  let P i := i=a ∨ ∃ w, G.Adj a w ∧ (inside a b G).Reachable w i
  have stop : ¬P b := by
    rintro (he|⟨w,hw,hr⟩)
    · exact hab he.symm
    have aux (i j) (he : (inside a b G).Adj i j) : i=b ↔ j=b :=
      iff_of_false he.2.1.2 he.2.2.2
    have pass {i j} (r : (inside a b G).Reachable i j) : i=b ↔ j=b := by
      obtain ⟨p⟩ := r
      induction p with
      | nil => exact Iff.rfl
      | cons e _ ih => exact (aux _ _ e).trans ih
    exact hn (((pass hr).mpr rfl) ▸ hw)
  have step (i j) (e : G.Adj i j) (pi : P i) : P j := by
    rcases pi with rfl|⟨w,hw,hr⟩
    · exact Or.inr ⟨j,e,Reachable.refl _⟩
    by_cases ia : i=a
    · subst i; exact Or.inr ⟨j,e,Reachable.refl _⟩
    by_cases ib : i=b
    · exact (stop (ib ▸ (show P i from Or.inr ⟨w,hw,hr⟩))).elim
    by_cases ja : j=a
    · exact Or.inl ja
    by_cases jb : j=b
    · subst j; exact (cross w i hw e.symm hr).elim
    have hij : (inside a b G).Adj i j := ⟨e,⟨ia,ib⟩,ja,jb⟩
    exact Or.inr ⟨w,hw,hr.trans hij.reachable⟩
  have pass {i j} (r : G.Reachable i j) : P i → P j := by
    obtain ⟨p⟩ := r
    induction p with
    | nil => exact id
    | cons e _ ih => exact ih ∘ step _ _ e
  exact stop (pass h (Or.inl rfl))

def Uniform (a b : Fin n) (G : SimpleGraph (Fin n)) (X : Set (Fin n)) :=
  ∀ i j, (inside a b G).Reachable i j → (i ∈ X ↔ j ∈ X)

lemma uniform_preserves (hab : a ≠ b) (hx : Clean a b X)
    (hu : Uniform a b G X) (hs : ¬G.Reachable a b) :
    ¬(move a b X G).Reachable a b := by
  have aux (i j) (hi : G.Adj a i) (hj : G.Adj b j)
      (hr : (inside a b G).Reachable i j) : False :=
    hs (hi.reachable.trans ((hr.mono (show inside a b G ≤ G from fun _ _ e => e.1)).trans
      hj.symm.reachable))
  apply clear_path hab
  · rw [same_a hx hx.2]
    exact fun h => hs h.reachable
  intro i j hi hj hr
  rw [inside_move] at hr
  by_cases hx' : i ∈ X
  · exact aux j i ((moved_b hx ((hu i j hr).mp hx')).mp hj)
      ((moved_a hx hx').mp hi) hr.symm
  · exact aux i j ((same_a hx hx').mp hi)
      ((same_b hx (mt (hu i j hr).mpr hx')).mp hj) hr

#print axioms uniform_preserves
end OMA.S_half_connected_spanning_subgraphs.Join.Switch
