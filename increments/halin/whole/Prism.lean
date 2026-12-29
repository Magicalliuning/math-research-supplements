import Plane
/-!
The exceptional prism. In a proposed five-colouring, a matching edge
cannot have the colour opposite to it on either triangle. Moreover, a
colour repeated on two matching edges excludes a triangle colour from
the other triangle. Together these two facts force a sixth colour.
-/

namespace Halin.Whole

variable {V : Type} {E : V → C → V → Prop}

theorem diff5 (p : Proper E) {x y z : V} {a b}
    (e : E x a y) (f : E x b z) (n : y ≠ z) : a ≠ b := by
  rintro rfl
  exact n (p e f)

structure Ring (E : V → C → V → Prop) where
  x : V
  y : V
  z : V
  a : C
  b : C
  c : C
  xy : E x c y
  yz : E y a z
  zx : E z b x
  nxy : x ≠ y
  nyz : y ≠ z
  nzx : z ≠ x

def Ring.rot (r : Ring E) : Ring E :=
  ⟨r.y,r.z,r.x,r.b,r.c,r.a,r.yz,r.zx,r.xy,r.nyz,r.nzx,r.nxy⟩

structure Prism (E : V → C → V → Prop) where
  t : Ring E
  u : Ring E
  d : C
  e : C
  f : C
  xx : E t.x d u.x
  yy : E t.y e u.y
  zz : E t.z f u.z
  cross : ∀ v w, (v = t.x ∨ v = t.y ∨ v = t.z) →
    (w = u.x ∨ w = u.y ∨ w = u.z) → v ≠ w

def Prism.rot (p : Prism E) : Prism E where
  t := p.t.rot
  u := p.u.rot
  d := p.e
  e := p.f
  f := p.d
  xx := p.yy
  yy := p.zz
  zz := p.xx
  cross := by
    intro v w h k
    apply p.cross v w
    · rcases h with h|h|h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · exact .inl h
    · rcases k with k|k|k
      · exact .inr (.inl k)
      · exact .inr (.inr k)
      · exact .inl k

abbrev Reverse (E : V → C → V → Prop) := ∀ ⦃x a y⦄, E x a y → E y a x

def Prism.flip (p : Prism E) (rev : Reverse E) : Prism E :=
  ⟨p.u,p.t,p.d,p.e,p.f,rev p.xx,rev p.yy,rev p.zz,fun v w a b => (p.cross w v b a).symm⟩

def Dist (a b c : C) := a ≠ b ∧ b ≠ c ∧ c ≠ a
def Off (x a b c : C) := x ≠ a ∧ x ≠ b ∧ x ≠ c

private theorem six (a b c d e f : C) (h : Dist a b c)
    (u : Off d a b c) (v : Off e a b c) (w : Off f a b c)
    (de : d ≠ e) (ef : e ≠ f) (fd : f ≠ d) : False := by
  unfold Dist Off at *
  revert a b c d e f
  decide +kernel

variable (s : Star E) (rev : Reverse E)
include s rev

theorem distinct (r : Ring E) : Dist r.a r.b r.c :=
  ⟨diff5 s.1 (rev r.yz) r.zx r.nxy.symm,
   diff5 s.1 (rev r.zx) r.xy r.nyz.symm,
   diff5 s.1 (rev r.xy) r.yz r.nzx.symm⟩

theorem incident (p : Prism E) : p.d ≠ p.t.b ∧ p.d ≠ p.t.c :=
  ⟨diff5 s.1 p.xx (rev p.t.zx) (p.cross _ _ (.inr (.inr rfl)) (.inl rfl)).symm,
   diff5 s.1 p.xx p.t.xy (p.cross _ _ (.inr (.inl rfl)) (.inl rfl)).symm⟩

theorem opposite (p : Prism E) : p.d ≠ p.t.a := by
  intro h
  have xx : E p.t.x p.t.a p.u.x := h ▸ p.xx
  have ab := (distinct s rev p.t).1
  have ca := (distinct s rev p.t).2.2
  have u1 : ¬ Seen E p.u.x p.t.c :=
    s.2 ca p.t.xy xx ⟨_,p.t.yz⟩
  have u2 : ¬ Seen E p.u.x p.t.b :=
    s.2 ab.symm (rev p.t.zx) xx ⟨_,rev p.t.yz⟩
  have t1 : ¬ Seen E p.t.y p.t.b :=
    s.2 ab.symm p.t.zx (rev p.t.yz) ⟨_,xx⟩
  have t2 : ¬ Seen E p.t.z p.t.c :=
    s.2 ca (rev p.t.xy) p.t.yz ⟨_,xx⟩
  have h1 : Off p.u.b p.t.a p.t.b p.t.c :=
    ⟨fun eq => (incident s rev (p.flip rev)).1 (h.trans eq.symm),
     fun eq => u2 ⟨_,eq ▸ rev p.u.zx⟩, fun eq => u1 ⟨_,eq ▸ rev p.u.zx⟩⟩
  have h2 : Off p.u.c p.t.a p.t.b p.t.c :=
    ⟨fun eq => (incident s rev (p.flip rev)).2 (h.trans eq.symm),
     fun eq => u2 ⟨_,eq ▸ p.u.xy⟩, fun eq => u1 ⟨_,eq ▸ p.u.xy⟩⟩
  have h3 : Off p.e p.t.a p.t.b p.t.c :=
    ⟨(incident s rev p.rot).2,fun eq => t1 ⟨_,eq ▸ p.yy⟩,(incident s rev p.rot).1⟩
  have h4 : Off p.f p.t.a p.t.b p.t.c :=
    ⟨(incident s rev p.rot.rot).1,(incident s rev p.rot.rot).2,fun eq => t2 ⟨_,eq ▸ p.zz⟩⟩
  have bc := (distinct s rev p.u).2.1
  have eb : p.e = p.u.b := by
    by_contra n
    exact six _ _ _ _ _ _ (distinct s rev p.t) h1 h2 h3 bc
      (Ne.symm (incident s rev (p.flip rev).rot).1) n
  have fc : p.f = p.u.c := by
    by_contra n
    exact six _ _ _ _ _ _ (distinct s rev p.t) h1 h2 h4 bc (Ne.symm n)
      (incident s rev (p.flip rev).rot.rot).2
  exact s.2 bc (rev p.u.zx) p.u.xy ⟨_,fc ▸ rev p.zz⟩ ⟨_,eb ▸ rev p.yy⟩

theorem off (p : Prism E) : Off p.d p.t.a p.t.b p.t.c :=
  ⟨opposite s rev p,incident s rev p⟩
theorem offSecond (p : Prism E) : Off p.e p.t.a p.t.b p.t.c :=
  ⟨(off s rev p.rot).2.2,(off s rev p.rot).1,(off s rev p.rot).2.1⟩
theorem offThird (p : Prism E) : Off p.f p.t.a p.t.b p.t.c :=
  ⟨(off s rev p.rot.rot).2.1,(off s rev p.rot.rot).2.2,(off s rev p.rot.rot).1⟩

theorem ban (p : Prism E) (h : p.d = p.e) : Off p.t.c p.u.a p.u.b p.u.c := by
  have ex : ¬ Seen E p.u.x p.t.c :=
    s.2 (incident s rev p).2.symm p.t.xy p.xx ⟨_,h.symm ▸ p.yy⟩
  have ey : ¬ Seen E p.u.y p.t.c :=
    s.2 (offSecond s rev p).2.2.symm (rev p.t.xy) p.yy ⟨_,h ▸ p.xx⟩
  exact ⟨fun e => ey ⟨_,e.symm ▸ p.u.yz⟩,fun e => ex ⟨_,e.symm ▸ rev p.u.zx⟩,
    fun e => ex ⟨_,e.symm ▸ p.u.xy⟩⟩

theorem noCopy (p : Prism E) : p.d ≠ p.e := by
  intro h
  have b := ban s rev p h
  have ef : p.e = p.f := by
    by_contra n
    exact six _ _ _ _ _ _ (distinct s rev p.u) (offSecond s rev (p.flip rev))
      (offThird s rev (p.flip rev)) b n (offThird s rev p).2.2 (offSecond s rev p).2.2.symm
  exact six _ _ _ _ _ _ (distinct s rev p.u) (off s rev (p.flip rev)) b
    ⟨(ban s rev p.rot ef).2.2,(ban s rev p.rot ef).1,(ban s rev p.rot ef).2.1⟩ (off s rev p).2.2 (distinct s rev p.t).2.2 (off s rev p).1.symm

theorem prism_impossible (p : Prism E) : False :=
  six _ _ _ _ _ _ (distinct s rev p.t) (off s rev p) (offSecond s rev p) (offThird s rev p)
    (noCopy s rev p) (noCopy s rev p.rot) (noCopy s rev p.rot.rot)

end Halin.Whole
#print axioms Halin.Whole.prism_impossible
