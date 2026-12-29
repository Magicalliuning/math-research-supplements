import Repetition

/-! A combinatorial necessary condition with 2k slots for a k-uniform
representation. The slots of index i face the same layer boundary. -/

namespace Words6.EvenSide

abbrev Port (k : ℕ) := Bool × Fin k

variable {L R : Type} {k : ℕ} {E : L → R → Prop}

structure Trace (E : L → R → Prop) (k : ℕ) where
  cut : R → Port k → L → Prop
  exactMiss : ∀ x r, ¬ E x r ↔ ∃ s, cut r s x
  nested : ∀ r q s x y, cut r s x → cut q s y → cut r s y ∨ cut q s x
  one : ∀ r i x y, cut r (true,i) x → cut r (false,i) y → False
  conflict : ∀ r q, r ≠ q → (∃ x, E x r ∧ E x q) →
    (∀ i : Fin k, (∃ x, cut r (true,i) x ∧ ¬ cut q (true,i) x) ∨
                  (∃ x, cut q (false,i) x ∧ ¬ cut r (false,i) x)) → False

variable {X : L → Track} {Y : R → Track} {p : ℤ}

def crossing (k : ℕ) (X : L → Track) (Y : R → Track)
    (r : R) (s : Port k) (x : L) :=
  if s.1 then X x s.2.val < Y r s.2.val else Y r s.2.val < X x (s.2.val - (1:ℤ))

theorem to_trace (H : Layers E X Y) (hk : 0 < k)
    (a : ∀ x, Regular k p (X x)) (b : ∀ r, Regular k p (Y r))
    (d : ∀ x r i j, X x i ≠ Y r j)
    (n : ∀ r q, r ≠ q → ¬ Alt (Y r) (Y q)) : Nonempty (Trace E k) := by
  have f : ∀ x r t, Forward X Y r t x ↔ crossing k X Y r (true,phase hk t) x :=
    fun x r t => (a x).cmp (b r) hk t
  have g : ∀ x r t, Backward X Y r t x ↔ crossing k X Y r (false,phase hk t) x := by
    intro x r t
    have h := (b r).cmp ((a x).move (-1)) hk t
    simpa only [Backward,crossing,Bool.false_eq_true,↓reduceIte,sh,sub_eq_add_neg] using h
  refine ⟨⟨crossing k X Y,?_,?_,?_,?_⟩⟩
  · intro x r
    rw [H.cross d]
    constructor
    · rintro ⟨t,h|h⟩
      · exact ⟨_,(f _ _ _).mp h⟩
      exact ⟨_,(g _ _ _).mp h⟩
    · rintro ⟨⟨c,i⟩,h⟩
      cases c
      · exact ⟨i.val,Or.inr h⟩
      exact ⟨i.val,Or.inl h⟩
  · rintro r q ⟨c,i⟩ x y h l
    cases c <;> simp only [crossing,Bool.false_eq_true,↓reduceIte] at h l ⊢ <;> omega
  · exact fun r i x y => H.oneSide r i.val x y
  · intro r q ne common h
    apply n q r ne.symm
    apply H.strictConflict q r
    · obtain ⟨x,hx,gx⟩ := common
      exact ⟨x,gx,hx⟩
    intro t
    rcases h (phase hk t) with ⟨x,hx,l⟩ | ⟨x,hx,l⟩
    · have u := (f x r t).mpr hx
      have v : ¬ Forward X Y q t x := fun e => l ((f x q t).mp e)
      unfold Forward at u v
      omega
    · have u := (g x q t).mpr hx
      have v : ¬ Backward X Y r t x := fun e => l ((g x r t).mp e)
      unfold Backward at u v
      omega

theorem necessary (base : L) (cover : Triple E) (hk : 0 < k) (rep : Rep E k) :
    Nonempty (Trace E k) := by
  obtain ⟨B,X,Y,A,D,F⟩ := rep
  let U := fun i => repeatCol k B (X i)
  let V := fun r => repeatCol k B (Y r)
  have mono : ∀ i, StrictMono (U i) := fun i => increasing hk (A.1 i)
  have left : ∀ i j, i ≠ j → ¬ Alt (U i) (U j) :=
    fun i j ne e => (A.2 i j ne).2 ((alt_iff hk (A.1 i) (A.1 j)).mp e)
  have right : ∀ i j, i ≠ j → ¬ Alt (V i) (V j) :=
    fun i j ne e => (D.2 i j ne).2 ((alt_iff hk (D.1 i) (D.1 j)).mp e)
  have cross : ∀ i r, E i r ↔ Alt (U i) (V r) :=
    fun i r => (F i r).2.trans (alt_iff hk (A.1 i) (D.1 r)).symm
  obtain ⟨s,t,H⟩ := align base cover mono left cross
  exact to_trace H hk
    (fun x => (regular hk B (X x)).move (s x))
    (fun r => (regular hk B (Y r)).move (t r))
    (fun x r i j => separate hk (A.1 x) (D.1 r) (F x r).1 (i+s x) (j+t r))
    (fun r q ne e => right r q ne e.unshift)

#print axioms necessary
end Words6.EvenSide
