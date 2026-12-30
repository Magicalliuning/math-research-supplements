import Frame9
/- Normalize two distinct corner labels by an isometry of the entire
   board. Label order is retained, including the order of the marks. -/
namespace DelacorteRadialBound.Two
open Finset
variable {n : ℕ} [NeZero n]
abbrev Board (n : ℕ) := Label n ≃ Cell n

def edge (i : Fin n) := i = 0 ∨ i = (0 : Fin n).rev
def corner (s : Cell n) := edge s.1 ∧ edge s.2
def face (i : Fin n) := if i = 0 then Equiv.refl _ else (Fin.revPerm : Equiv.Perm (Fin n))
def place (s : Cell n) := Equiv.prodCongr (face s.1) (face s.2)
def swap (n : ℕ) := Equiv.prodComm (Fin n) (Fin n)
def side (n : ℕ) [NeZero n] : Cell n := (0,(0 : Fin n).rev)
def far (n : ℕ) [NeZero n] : Cell n := ((0 : Fin n).rev,(0 : Fin n).rev)

theorem zero (i : Fin n) (hi : edge i) : face i i = 0 := by
  unfold face
  split
  · rename_i h; exact h
  rename_i ne
  have r := hi.resolve_left ne
  change i.rev = 0
  rw [r,Fin.rev_rev]

theorem stays (i a : Fin n) (a' : edge a) : edge (face i a) := by
  unfold face
  split
  · exact a'
  show edge a.rev
  rcases a' with rfl|rfl
  · exact .inr rfl
  exact .inl (Fin.rev_rev _)

theorem axis (i a b : Fin n) :
    (((face i a).val : ℤ) - (face i b).val)^2 = ((a.val:ℤ)-b.val)^2 := by
  unfold face
  split
  · rfl
  change ((a.rev.val : ℤ) - b.rev.val)^2 = _
  have x : a.rev.val = n-(a.val+1) := by rfl
  have y : b.rev.val = n-(b.val+1) := by rfl
  rw [show (a.rev.val : ℤ) - b.rev.val = -((a.val : ℤ) - b.val) by omega,neg_sq]

theorem isometry (s : Cell n) : GridR1.PreservesDistance (place s) :=
  fun i j => congrArg₂ (· + ·) (axis s.1 i.1 j.1) (axis s.2 i.2 j.2)

theorem normalize (s t : Cell n) (ne : t ≠ s) (a : corner s) (b : corner t) :
    ∃ h : Equiv.Perm (Cell n), GridR1.PreservesDistance h ∧ h s = (0,0) ∧
      (h t = side n ∨ h t = far n) := by
  have z : place s s = (0,0) := Prod.ext (zero _ a.1) (zero _ a.2)
  have t' : corner (place s t) := ⟨stays _ _ b.1,stays _ _ b.2⟩
  have apart : place s t ≠ (0,0) := z ▸ (place s).injective.ne ne
  rcases t' with ⟨l|l,r|r⟩
  · exact (apart (Prod.ext l r)).elim
  · exact ⟨place s,isometry s,z,.inl (Prod.ext l r)⟩
  · have iso : GridR1.PreservesDistance (swap n) := fun _ _ => add_comm _ _
    refine ⟨(place s).trans (swap n),fun i j => (iso _ _).trans (isometry s i j),?_,?_⟩
    · rw [Equiv.trans_apply,z];rfl
    exact .inl (Prod.ext r l)
  exact ⟨place s,isometry s,z,.inr (Prod.ext l r)⟩

theorem bound (hn : 3 ≤ n) (i j : Label n) (diff : j ≠ i) (T : ℕ)
    (force : ∀ q : Board n, T < siteScore q → corner (q i) ∧ corner (q j)) :
    OMA.S_oeis_a261177.a n ≤ T ↔
      ∀ q : Board n, q i = (0,0) → (q j = side n ∨ q j = far n) → siteScore q ≤ T := by
  constructor
  · intro cap q _ _
    let σ : Equiv.Perm (Cell n) := q.symm.trans finProdFinEquiv.symm
    have e : siteScore q = OMA.S_oeis_a261177.val n (fun p => (finProdFinEquiv (σ p)).val+1) := by
      simp only [siteScore,σ,Equiv.trans_apply,Equiv.apply_symm_apply]
    rw [e]
    exact le_trans (le_sup (f:=fun τ : Equiv.Perm (Cell n) =>
      OMA.S_oeis_a261177.val n (fun p => (finProdFinEquiv (τ p)).val+1)) (mem_univ σ)) cap
  intro two
  apply Finset.sup_le
  intro σ _
  let q : Board n := (σ.trans finProdFinEquiv).symm
  change siteScore q ≤ T
  by_contra! bad
  obtain ⟨a,b⟩ := force q bad
  obtain ⟨h,iso,u,v⟩ := normalize _ _ (q.injective.ne diff) a b
  have same : siteScore (q.trans h) = siteScore q :=
    move_exact hn (Equiv.refl _) h (fun _ _ _ => rfl) iso q
  exact bad.not_ge (same ▸ two (q.trans h) u v)

end DelacorteRadialBound.Two
#check DelacorteRadialBound.Two.bound
#print axioms DelacorteRadialBound.Two.isometry
#print axioms DelacorteRadialBound.Two.normalize
#print axioms DelacorteRadialBound.Two.bound
