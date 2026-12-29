import Conflict

namespace Words6
def Cycle (p : ℤ) (x : Track) := ∀ k j : ℤ, x (k+j*3) = x k + j*p

def ix (k : ℤ) : I3 := ⟨(k%3).toNat, by omega⟩

theorem ix_prev (k : ℤ) : ix (k-1) = prev (ix k) := by
  unfold prev
  have z : ix k = 0 ↔ (k%3).toNat = 0 := Fin.ext_iff
  have o : ix k = 1 ↔ (k%3).toNat = 1 := Fin.ext_iff
  simp only [z,o]
  split_ifs <;> apply Fin.ext
  · change ((k-1)%3).toNat = 2; omega
  · change ((k-1)%3).toNat = 0; omega
  · change ((k-1)%3).toNat = 1; omega

variable {p : ℤ} {x y : Track}
theorem Cycle.move (a : Cycle p x) (s : ℤ) : Cycle p (sh x s) := by
  intro k j
  unfold sh
  rw [show k+j*3+s=k+s+j*3 by omega,a]

theorem Cycle.reduce (a : Cycle p x) (k : ℤ) :
    x k = x (ix k).val + k/3*p := by
  rw [← a]
  congr 1
  change k = ((k%3).toNat : ℤ) + k/3*3
  omega

theorem Cycle.cmp (a : Cycle p x) (b : Cycle p y) (k : ℤ) :
    x k < y k ↔ x (ix k).val < y (ix k).val := by
  rw [a.reduce k,b.reduce k]
  omega

def grid (X : L6 → Track) : Row := fun i x => X x i.val
def hits (X : L6 → Track) (Y : R8 → Track) : Touch := fun x r s =>
  if s.1 then X x s.2.val < Y r s.2.val else Y r (s.2.val + (1:ℤ)) < X x s.2.val

variable {X : L6 → Track} {Y : R8 → Track}

theorem hitF (a : ∀ x, Cycle p (X x)) (b : ∀ r, Cycle p (Y r))
    (x : L6) (r : R8) (k : ℤ) :
    hits X Y x r (true,ix k) ↔ X x k < Y r k :=
  ((a x).cmp (b r) k).symm

theorem hitB (a : ∀ x, Cycle p (X x)) (b : ∀ r, Cycle p (Y r))
    (x : L6) (r : R8) (k : ℤ) :
    hits X Y x r (false,ix (k-1)) ↔ Y r k < X x (k-1) := by
  have h := ((b r).move 1).cmp (a x) (k-1)
  simp only [sh,sub_add_cancel] at h
  exact h.symm

theorem no_constant (H : Layers edge X Y)
    (n : ∀ i j, i ≠ j → ¬ Alt (X i) (X j))
    (d : ∀ i j, i ≠ j → ∀ k, X i k ≠ X j k) (a : ∀ x, Cycle p (X x))
    (i j : L6) (ne : i ≠ j) : ∃ k : I3, X i k.val < X j k.val := by
  by_contra! h
  apply n i j ne
  refine ⟨0,?_⟩
  rw [sh_zero]
  intro k
  refine ⟨((H.blocks i j) k).1, ?_⟩
  apply ((a j).cmp (a i) k).mpr
  exact lt_of_le_of_ne (h _) (d j i ne.symm _)

theorem makeCuts (H : Layers edge X Y)
    (n : ∀ i j, i ≠ j → ¬ Alt (X i) (X j))
    (d : ∀ i j, i ≠ j → ∀ k, X i k ≠ X j k)
    (e : ∀ i r k l, X i k ≠ Y r l)
    (a : ∀ x, Cycle p (X x)) (b : ∀ r, Cycle p (Y r)) :
    Cuts (grid X) (hits X Y) := by
  constructor
  · constructor
    · rintro ⟨u,k⟩ i j ne
      cases u <;> simp [score, grid, d i j ne]
    · intro u i j ne
      cases u
      · obtain ⟨k,hk⟩ := no_constant H n d a j i ne.symm
        exact ⟨k,by simpa [score, grid] using hk⟩
      exact no_constant H n d a i j ne
  · intro i r
    rw [H.cross e]
    constructor
    · rintro ⟨k,h|h⟩
      · exact ⟨(true,ix k),(hitF a b i r k).mpr h⟩
      · exact ⟨(false,ix (k-1)),(hitB a b i r k).mpr h⟩
    · rintro ⟨⟨u,k⟩,h⟩
      cases u
      · refine ⟨k.val+1,.inr ?_⟩
        unfold Backward
        rw [show (k.val:ℤ)+1-1=k.val by omega]
        exact h
      exact ⟨k.val,.inl h⟩
  · rintro i r ⟨u,k⟩ j h lt
    cases u <;> simp only [score,grid,hits,Bool.false_eq_true,↓reduceIte] at * <;> omega

theorem exclude_layers (H : Layers edge X Y)
    (n : ∀ i j, i ≠ j → ¬ Alt (X i) (X j))
    (m : ∀ r s, r ≠ s → ¬ Alt (Y r) (Y s))
    (d : ∀ i j, i ≠ j → ∀ k, X i k ≠ X j k)
    (e : ∀ i r k l, X i k ≠ Y r l)
    (a : ∀ x, Cycle p (X x)) (b : ∀ r, Cycle p (Y r)) : False := by
  obtain ⟨r,s,ne,h⟩ := conflict (makeCuts H n d e a b)
  apply m s r ne.symm
  apply H.strictConflict s r (common8 s r)
  intro k
  have q := h (ix k)
  rw [← ix_prev] at q
  rcases q with ⟨⟨x,hx⟩,g⟩ | ⟨⟨x,hx⟩,g⟩
  · have lt := (hitF a b x r k).mp hx
    have ge : ¬ X x k < Y s k := fun f => g ⟨x,(hitF a b x s k).mpr f⟩
    omega
  · have lt := (hitB a b x s k).mp hx
    have ge : ¬ Y r k < X x (k-1) := fun f => g ⟨x,(hitB a b x r k).mpr f⟩
    omega

theorem exclude_tracks
    (a : ∀ x, Cycle p (X x)) (b : ∀ r, Cycle p (Y r))
    (u : ∀ i, StrictMono (X i))
    (d : ∀ i j, i ≠ j → ∀ k l, X i k ≠ X j l)
    (e : ∀ i r k l, X i k ≠ Y r l)
    (n : ∀ i j, i ≠ j → ¬ Alt (X i) (X j))
    (m : ∀ r s, r ≠ s → ¬ Alt (Y r) (Y s))
    (rep : ∀ i r, edge i r ↔ Alt (X i) (Y r)) : False := by
  obtain ⟨s,t,H⟩ := align 0 triples8 u n rep
  exact exclude_layers H (fun i j h l => n i j h l.unshift)
    (fun r q h l => m r q h l.unshift)
    (fun i j h _ => d i j h _ _) (fun i r _ _ => e i r _ _)
    (fun x => (a x).move (s x)) (fun r => (b r).move (t r))

#print axioms exclude_tracks
end Words6
