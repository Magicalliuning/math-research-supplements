import Labels

namespace Halin

variable {p : Piece} {x y z : Nat} {a b : C}

theorem different (r : Ready p base) (xy : p.arc x a y) (xz : p.arc x b z)
    (n : y ≠ z) : a ≠ b := by
  rintro rfl
  exact n (r.proper xy xz)

theorem freeColour (r : Ready p base) {i : I} (d : p.arc (p.p i) a x) :
    a ≠ base i := by
  rintro rfl
  exact r.free _ _ d

theorem missing (r : Strict p) {i : I} (d : p.arc (p.p i) a x)
    (e : p.arc x b y) : b ≠ base i := by
  intro h
  obtain ⟨j,rfl⟩ := r.main i _ (.inl ⟨_,d⟩)
  have ne : i ≠ j := by intro q; exact freeColour r.ready d (congrArg base q.symm)
  rw [h] at e
  exact r.short i j ne ⟨_,d,.inl ⟨_,e⟩⟩

theorem lastMain {i : I} {a b d : C} (ha : Primary a) (hb : Primary b)
    (ab : a ≠ b) (ai : a ≠ base i) (bi : b ≠ base i)
    (hd : Primary d) (di : d ≠ base i) (da : d ≠ a) : d = b := by
  obtain ⟨j,rfl⟩ := ha
  obtain ⟨k,rfl⟩ := hb
  exact remaining k i j (mt (congrArg base) bi) (mt (congrArg base) ab.symm)
    (mt (congrArg base) ai.symm) d hd di da

theorem spare {d e g : C} (hd : ¬Primary d) (he : ¬Primary e) (hg : ¬Primary g)
    (ed : e ≠ d) (gd : g ≠ d) : e = g := by
  rw [primary_iff] at hd he hg
  revert d e g; decide

/-- The triangle on the extreme leaf, together with its adjacent square,
forces the edge U-c to use a primary colour. -/
theorem half (r : Strict p) (i : I) {u y b c : Nat} {α β d e f g : C}
    (ay : p.arc (p.p i) α y) (ab : p.arc (p.p i) β b)
    (yb : p.arc y d b) (yu : p.arc y e u)
    (bc : p.arc b f c) (uc : p.arc u g c)
    (ynb : y ≠ b) (anb : p.p i ≠ b) (any : p.p i ≠ y)
    (anu : p.p i ≠ u) (anc : p.p i ≠ c) (bnu : b ≠ u)
    (ync : y ≠ c) : Primary g := by
  have ma := r.main i _ (.inl ⟨_,ay⟩)
  have mb := r.main i _ (.inl ⟨_,ab⟩)
  have n := different r.ready ay ab ynb
  have ia := freeColour r.ready ay
  have ib := freeColour r.ready ab
  have md : ¬Primary d := by
    intro h
    exact different r.ready (p.rev yb) (p.rev ab) any.symm
      (lastMain ma mb n ia ib h (missing r ay yb)
        (different r.ready yb (p.rev ay) anb.symm))
  have eβ : Primary e → e = β :=
    fun he => lastMain ma mb n ia ib he (missing r ay yu)
      (different r.ready yu (p.rev ay) anu.symm)
  have fα : Primary f → f = α :=
    fun hf => lastMain mb ma n.symm ib ia hf (missing r ab bc)
      (different r.ready bc (p.rev ab) anc.symm)
  have ed := different r.ready yu yb bnu.symm
  have fd := different r.ready bc (p.rev yb) ync.symm
  have eg := different r.ready (p.rev yu) uc ync
  have fg := different r.ready (p.rev bc) (p.rev uc) bnu
  have noPair (he : e = β) (hf : f = α) : False := by
    subst e f
    exact r.ready.guard n ay ab (.inl ⟨_,yu⟩) (.inl ⟨_,bc⟩)
  by_contra mg
  by_cases gd : g = d
  · subst g
    have turn (v : p.has base b e) : False :=
      r.ready.guard ed yu yb (.inl ⟨_,uc⟩) v
    have me : ¬Primary e := by
      intro h
      rw [eβ h] at turn
      exact turn (.inl ⟨_,p.rev ab⟩)
    have mf : ¬Primary f := by
      intro h
      have k := fα h
      subst f
      exact r.ready.guard fd bc (p.rev yb) (.inl ⟨_,p.rev uc⟩) (.inl ⟨_,p.rev ay⟩)
    rw [spare md me mf ed fd] at turn
    exact turn (.inl ⟨_,bc⟩)
  · have me : Primary e := by
      by_contra h
      exact eg (spare md h mg ed gd)
    have mf : Primary f := by
      by_contra h
      exact fg (spare md h mg fd gd)
    exact noPair (eβ me) (fα mf)

theorem blocked (r : Strict p) {u v x y : Nat} {s t g h : C}
    (ou : p.arc (p.p 0) s u) (ov : p.arc (p.p 0) t v)
    (ux : p.arc u g x) (vy : p.arc v h y)
    (n : u ≠ v) (nx : x ≠ p.p 0) (ny : y ≠ p.p 0)
    (mg : Primary g) (mh : Primary h) : False := by
  have ms := r.main 0 _ (.inl ⟨_,ou⟩)
  have mt := r.main 0 _ (.inl ⟨_,ov⟩)
  have ne := different r.ready ou ov n
  have is := freeColour r.ready ou
  have it := freeColour r.ready ov
  have gt := lastMain ms mt ne is it mg (missing r ou ux)
    (different r.ready ux (p.rev ou) nx)
  have hs := lastMain mt ms ne.symm it is mh (missing r ov vy)
    (different r.ready vy (p.rev ov) ny)
  subst g h
  exact r.ready.guard ne ou ov (.inl ⟨_,ux⟩) (.inl ⟨_,vy⟩)

theorem noStrictSix (f : Paint) : ¬Strict (Six.inside f) := by
  intro r
  have arc (x y : Nat) (h : Tree.Linked (Six.edges 0) x y) :
      ∃ a, (Six.inside f).arc x a y := Tree.linked_arc f h
  obtain ⟨_,a0_1⟩ := arc 0 1 (by unfold Tree.Linked; decide)
  obtain ⟨_,a0_2⟩ := arc 0 2 (by unfold Tree.Linked; decide)
  obtain ⟨_,a7_3⟩ := arc 7 3 (by unfold Tree.Linked; decide)
  obtain ⟨_,a7_8⟩ := arc 7 8 (by unfold Tree.Linked; decide)
  obtain ⟨_,a3_8⟩ := arc 3 8 (by unfold Tree.Linked; decide)
  obtain ⟨_,a3_1⟩ := arc 3 1 (by unfold Tree.Linked; decide)
  obtain ⟨_,a8_4⟩ := arc 8 4 (by unfold Tree.Linked; decide)
  obtain ⟨_,a1_4⟩ := arc 1 4 (by unfold Tree.Linked; decide)
  obtain ⟨_,a14_6⟩ := arc 14 6 (by unfold Tree.Linked; decide)
  obtain ⟨_,a14_13⟩ := arc 14 13 (by unfold Tree.Linked; decide)
  obtain ⟨_,a6_13⟩ := arc 6 13 (by unfold Tree.Linked; decide)
  obtain ⟨_,a6_2⟩ := arc 6 2 (by unfold Tree.Linked; decide)
  obtain ⟨_,a13_5⟩ := arc 13 5 (by unfold Tree.Linked; decide)
  obtain ⟨_,a2_5⟩ := arc 2 5 (by unfold Tree.Linked; decide)
  apply blocked r a0_1 a0_2 a1_4 a2_5 (by decide) (by change 4 ≠ 0; decide) (by change 5 ≠ 0; decide)
  · apply half r 1 a7_3 a7_8 a3_8 a3_1 a8_4 a1_4 <;> simp [Tree.inside,Tree.side,Tree.ports,Six,Tree.first,Tree.last]
  · apply half r 2 a14_6 a14_13 a6_13 a6_2 a13_5 a2_5 <;> simp [Tree.inside,Tree.side,Tree.ports,Six,Tree.first,Tree.last]

theorem noInnerSix : ¬ Inner Six := by
  rintro ⟨f,h⟩
  obtain ⟨σ,r⟩ := (normalized_iff (by decide : Six ≠ .leaf) f).mp h
  exact noStrictSix _ r

end Halin
#print axioms Halin.noInnerSix
