import Facing

namespace Words6.EvenSide
variable {L R : Type} {E : L → R → Prop} {k : ℕ}

/-- Make the selection use both sides. A new side with one index
requires no implication about any other index on that side. -/
theorem use_both (hk : 2 ≤ k) {P : Bool → Fin k → Prop}
    (h : ∀ i, ∃ b, P b i) :
    ∃ c : Fin k → Bool, Function.Surjective c ∧
      ∀ i j, c i = c j → j ≠ i → P (c i) i := by
  choose d hd using h
  by_cases u : Function.Surjective d
  · exact ⟨d,u,fun i _ _ _ => hd i⟩
  obtain ⟨a,ha⟩ := not_forall.mp u
  have nd : ∀ i, d i ≠ a := fun i e => ha ⟨i,e⟩
  let x : Fin k := ⟨0,by omega⟩
  let y : Fin k := ⟨1,by omega⟩
  have yx : y ≠ x := fun e => Nat.one_ne_zero (congrArg Fin.val e)
  let c : Fin k → Bool := fun i => if i = x then a else d i
  have cx : c x = a := if_pos rfl
  have cy : c y = d y := if_neg yx
  refine ⟨c,?_,?_⟩
  · intro b
    by_cases ba : b = a
    · exact ⟨x,cx.trans ba.symm⟩
    have aux : ∀ a b d : Bool, b ≠ a → d ≠ a → d = b := by decide
    exact ⟨y,cy.trans (aux a b (d y) ba (nd y))⟩
  · intro i j e ji
    by_cases eq : i = x
    · subst i
      exact (nd j (((show c j = d j from if_neg ji).symm.trans e.symm).trans cx)).elim
    rw [show c i = d i from if_neg eq]
    exact hd i

def Picked (E : L → R → Prop) (f : Port k ≃ L) (c : Fin k → Bool) (b : Bool) (r : R) :=
  ∀ a i, ¬ E (f (a,i)) r ↔ a = b ∧ c i = b

theorem Omissions.pick (h : Omissions E k) (f : Port k ≃ L)
    {c : Fin k → Bool} (both : Function.Surjective c) (b : Bool) :
    ∃ r, Picked E f c b r := by
  classical
  let I := Finset.univ.filter (fun i => c i = b)
  let D := I.image (fun i => f (b,i))
  obtain ⟨i,hi⟩ := both b
  obtain ⟨j,hj⟩ := both (!b)
  have non : D.Nonempty := ⟨_,Finset.mem_image_of_mem _
    (show i ∈ I by simp [I,hi])⟩
  have nj : j ∉ I := by cases b <;> simp [I,hj]
  have lt : I.card < k := by
    have l := Finset.card_lt_card (show I ⊂ Finset.univ from
      ⟨Finset.subset_univ _,fun sub => nj (sub (Finset.mem_univ j))⟩)
    simpa using l
  obtain ⟨r,hr⟩ := h D non (Finset.card_image_le.trans_lt lt)
  refine ⟨r,fun a t => (hr _).trans ?_⟩
  constructor
  · intro he
    obtain ⟨p,hp,e⟩ := Finset.mem_image.mp he
    have ep := f.injective e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ep
    exact ⟨rfl,(Finset.mem_filter.mp hp).2⟩
  · rintro ⟨rfl,ht⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)

namespace Trace
variable {T : Trace E k} {f : Port k ≃ L} {c : Fin k → Bool}

theorem each_slot (heads : T.Heads f)
    (guard : ∀ i j, c i = c j → j ≠ i → T.Guard f (c i) i)
    {b : Bool} {r : R} (h : Picked E f c b r) (i : Fin k) (ci : c i = b) :
    T.cut r (b,i) (f (b,i)) := by
  obtain ⟨⟨a,j⟩,t⟩ := (T.exactMiss _ _).mp ((h b i).mpr ⟨rfl,ci⟩)
  obtain ⟨e,cj⟩ := (h a j).mp (T.miss (heads _ _ _ t))
  subst a
  by_cases ij : i = j
  · subst j; exact t
  have g := guard j i (cj.trans ci.symm) ij
  rw [cj] at g
  have off := ((h _ _).mp (g r i ij t)).1
  cases b <;> contradiction

theorem absurd_trace [Fintype L] (T : Trace E k) (hk : 3 ≤ k)
    (size : Fintype.card L = 2*k) (om : Omissions E k) : False := by
  obtain ⟨f,heads⟩ := T.saturate size (om.single hk)
  obtain ⟨c,both,guard⟩ := use_both (by omega : 2 ≤ k) (T.facing f heads (om.doubles hk))
  obtain ⟨r,hr⟩ := om.pick f both true
  obtain ⟨q,hq⟩ := om.pick f both false
  obtain ⟨j,cj⟩ := both true
  have ne : r ≠ q := by
    rintro rfl
    exact (by decide : true ≠ false) ((hq true j).mp ((hr true j).mpr ⟨rfl,cj⟩)).1
  apply T.conflict r q ne
  · refine ⟨f (false,j),?_,?_⟩
    · by_contra g
      exact Bool.false_ne_true ((hr _ _).mp g).1
    by_contra g
    exact (by decide : true ≠ false) (cj.symm.trans ((hq _ _).mp g).2)
  intro i
  cases e : c i
  · exact .inr ⟨_,each_slot heads guard hq i e,
      fun cut => Bool.false_ne_true ((hr _ _).mp (T.miss cut)).1⟩
  · exact .inl ⟨_,each_slot heads guard hr i e,
      fun cut => (by decide : true ≠ false) ((hq _ _).mp (T.miss cut)).1⟩

end Trace

theorem lower [Fintype L] (hk : 3 ≤ k)
    (size : Fintype.card L = 2*k) (h : Omissions E k)
    {j : ℕ} (pos : 0 < j) (small : j < k+1) : ¬ Rep E j := by
  intro r
  obtain ⟨x⟩ : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  have cover := (h.single hk).triples (by omega)
  obtain ⟨T⟩ := necessary x cover (by omega : 0 < k) (raise_to r pos (by omega))
  exact T.absurd_trace hk size h

#print axioms Trace.absurd_trace
#print axioms lower
end Words6.EvenSide
