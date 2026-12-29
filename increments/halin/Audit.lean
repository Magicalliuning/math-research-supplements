import Model
namespace Halin
namespace Tree
variable (t : Tree) (o : Bool) (f : Paint)
def ink (f : Paint) (e : Edge) := f (key e.1 e.2)
def hit (x : Nat) (a : C) :=
  t.darts.any (fun e => decide (e.1 = x ∧ ink f e = a)) ||
  ids.any (fun i => decide (t.ports o i = x ∧ base i = a))
def deep (i : I) (a : C) :=
  t.darts.any fun e => decide (e.1 = t.ports o i ∧ ink f e = a) &&
    t.hit o f e.2 (base i)

theorem hit_iff (x : Nat) (a : C) :
    t.hit o f x a = true ↔ (t.side o f).has base x a := by
  simp only [hit, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, Side.has, Seen]
  apply or_congr
  · constructor
    · rintro ⟨⟨u,v⟩,h,rfl,ha⟩
      exact ⟨v,h,ha⟩
    · rintro ⟨v,h,e⟩
      exact ⟨(x,v),h,rfl,e⟩
  · simp only [mem_ids,true_and]
    rfl

theorem deep_iff (i : I) (a : C) :
    t.deep o f i a = true ↔ Long (t.side o f) base i a := by
  simp only [deep, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, hit_iff]
  constructor
  · rintro ⟨⟨u,v⟩,h,⟨e,rfl⟩,d⟩
    change u = _ at e
    subst u
    exact ⟨v,⟨h,rfl⟩,d⟩
  · rintro ⟨v,⟨h,e⟩,d⟩
    exact ⟨(_,v),h,⟨rfl,e⟩,d⟩

def audit :=
  (t.darts.all fun e =>
    (ids.all fun i => decide (t.ports o i = e.1 → ink f e ≠ base i)) &&
    (t.darts.all fun d => if e.1 = d.1 then
      if ink f e = ink f d then decide (e.2 = d.2)
      else !(t.hit o f e.2 (ink f d) && t.hit o f d.2 (ink f e))
      else true))

theorem audit_ok (h : t.audit o f = true) : Ready (t.side o f) base := by
  simp only [audit,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  constructor
  · rintro x a y z ⟨e,u⟩ ⟨d,v⟩
    have w := (h (x,y) e).2 (x,z) d
    have he : ink f (x,y) = ink f (x,z) := u.trans v.symm
    simpa only [if_pos he, if_true, decide_eq_true_eq] using w
  · rintro i y ⟨e,u⟩
    exact (h (_,y) e).1 i (mem_ids _) rfl u
  · rintro x a y b z ne ⟨e,rfl⟩ ⟨d,rfl⟩ v w
    have k := (h (x,y) e).2 (x,z) d
    change ink f (x,y) ≠ ink f (x,z) at ne
    have va : t.hit o f y (ink f (x,z)) := (hit_iff ..).mpr v
    have wa : t.hit o f z (ink f (x,y)) := (hit_iff ..).mpr w
    simp only [if_true, if_neg ne, va, wa] at k
    contradiction

def sepTest := decide (∀ i j : I, t.ports o i = t.ports o j → i = j)
def mainTest := decide (∀ (i : I) (a : C), t.hit false f (t.ports false i) a → a.val < 3)
def shortTest (allow : I → I → Bool) := decide (∀ (i j : I), i ≠ j →
  t.deep false f i (base j) → allow i j)

theorem profile_ok (allow : I → I → Bool)
    (ha : t.audit false f = true) (hs : t.sepTest false = true)
    (hm : t.mainTest f = true) (hl : t.shortTest f allow = true) :
    Profile (t.inside f) (fun i j => allow i j = true) := by
  simp only [sepTest, mainTest, shortTest, decide_eq_true_eq] at hs hm hl
  refine ⟨audit_ok _ _ _ ha,fun _ _ => hs _ _,?_,?_⟩
  · exact fun i b h => (primary_iff b).mpr (hm i b ((hit_iff ..).mpr h))
  · exact fun i j ne h => hl i j ne ((deep_iff ..).mpr h)

def oldTest := decide (∀ (i j : I), i ≠ j →
  t.deep true f i (base j) ≠ true ∧
  (t.hit true f (t.ports true i) (base j) →
    t.hit true f (t.ports true j) (base i) ≠ true))

theorem old_ok (ha : t.audit true f = true) (hs : t.sepTest true = true)
    (ht : t.oldTest f = true) : Star (Join (t.outside f) cap base) := by
  simp only [sepTest,oldTest,decide_eq_true_eq] at hs ht
  apply (cut_iff _ _ _ base_inj).mpr
  refine ⟨audit_ok _ _ _ ha,⟨?_,?_,?_⟩,?_,?_,separated (u:=t.outside f)
    (fun _ _ => hs _ _) _ _,?_⟩
  · intro x a y z e
    cases e
  · exact fun _ _ h => h
  · intro x a y b z ne e
    cases e
  · rintro i b ne d (⟨_,h⟩|⟨j,_,rfl⟩)
    · cases h
    · exact (ht i j (mt (congrArg base) ne)).1 ((deep_iff ..).mpr d)
  · rintro i b ne ⟨_,h,_⟩
    cases h
  · intro i j ne _ u v
    exact (ht i j (mt (congrArg base) ne)).2 ((hit_iff ..).mpr u) ((hit_iff ..).mpr v)

end Tree
end Halin
