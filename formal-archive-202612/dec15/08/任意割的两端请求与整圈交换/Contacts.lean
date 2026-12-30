import Std
set_option autoImplicit false
namespace Contacts

/-- In a cut, the new tip k of the second source cannot be an endpoint of
    the base of the first, since that would use an occupied blue edge. -/
theorem mixed {A B : Type} (used : A → B → Prop)
    (u a k : A) (z : B) (hu : used u z) (ha : used a z) (free : ¬ used k z) :
    k ≠ u ∧ k ≠ a := by
  constructor <;> rintro rfl <;> contradiction

/-- At one end, two distinct old tips have different base neighbours.
    A record at the other end must agree in the tip with one of them. -/
theorem twoAgainst {X Y : Type}
    (a b d : X) (u v z : Y)
    (different : a ≠ b)
    (first : a = d ∨ u = z) (second : b = d ∨ v = z) :
    z = u ∨ z = v := by
  rcases first with h | h
  · rcases second with g | g
    · exact False.elim (different (h.trans g.symm))
    · exact Or.inr g.symm
  · exact Or.inl h.symm

/-- Full two-port bound on the projection to request red labels. -/
theorem twoTips {X Y : Type} (L R : X → Y → Prop)
    (cross : ∀ a u b v, L a u → R b v → a = b ∨ u = v)
    (funcL : ∀ a u v, L a u → L a v → u = v)
    (funcR : ∀ a u v, R a u → R a v → u = v)
    (a b : X) (u v : Y) (left : L a u) (right : R b v) :
    ∃ i j : Y, ∀ d z, L d z ∨ R d z → z = i ∨ z = j := by
  classical
  by_cases h : ∃ c w, L c w ∧ u ≠ w
  · obtain ⟨c,w,lc,ne⟩ := h
    have ac : a ≠ c := by
      intro eq
      subst c
      exact ne (funcL a u w left lc)
    have rw : ∀ d z, R d z → z = u ∨ z = w := by
      intro d z r
      exact twoAgainst a c d u w z ac
        (cross a u d z left r) (cross c w d z lc r)
    refine ⟨u,w,?_⟩
    intro d z t
    rcases t with l | r
    · by_cases db : d = b
      · subst d
        by_cases ab : a = b
        · subst b
          exact Or.inl (funcL a z u l left)
        · have uv : u = v := (cross a u b v left right).resolve_left ab
          by_cases cb : c = b
          · subst b
            exact Or.inr (funcL c z w l lc)
          · have wv : w = v := (cross c w b v lc right).resolve_left cb
            exact False.elim (ne (uv.trans wv.symm))
      · have zv : z = v := (cross d z b v l right).resolve_left db
        subst z
        exact rw b v right
    · exact rw d z r
  · by_cases rex : ∃ z, R a z
    · obtain ⟨w,rw⟩ := rex
      refine ⟨u,w,?_⟩
      intro d z t
      rcases t with l | r
      · exact Or.inl (Classical.byContradiction fun ne =>
          h ⟨d,z,l,Ne.symm ne⟩)
      · by_cases ad : a = d
        · subst d
          exact Or.inr (funcR a z w r rw)
        · exact Or.inl ((cross a u d z left r).resolve_left ad).symm
    · refine ⟨u,v,?_⟩
      intro d z t
      rcases t with l | r
      · exact Or.inl (Classical.byContradiction fun ne =>
          h ⟨d,z,l,Ne.symm ne⟩)
      · have ad : a ≠ d := by
          rintro rfl
          exact rex ⟨z,r⟩
        exact Or.inl ((cross a u d z left r).resolve_left ad).symm

/-- At equality in both incidence bounds, all local deficits vanish. -/
theorem core (r labels inc leftLoss rightLoss : Nat)
    (byVertex : inc+leftLoss=2*r)
    (byLabel : inc=2*labels+rightLoss)
    (atLeast : r ≤ labels) :
    labels=r ∧ leftLoss=0 ∧ rightLoss=0 := by omega

theorem spare (n r labels : Nat) (nr : r ≤ n) (small : labels < r) :
    n-r+labels+1 ≤ n := by omega

theorem budget (p b s₀ s₁ s₂ h c j cost : Nat)
    (part : p = b+s₀+s₁+s₂+h)
    (pay : cost+c ≤ p+2*b+j+s₂) :
    cost+h+s₀+s₁+c ≤ 2*p+b+j := by omega

theorem necessary (p b s₀ s₁ h c j packing cover innerPack innerCover slack gain : Nat)
    (fail : 2*packing < cover)
    (glue : cover+h+s₀+s₁+c ≤ 2*p+b+j+innerCover)
    (sig : innerCover+slack=2*innerPack)
    (lam : packing=p+innerPack+gain) :
    1+h+s₀+s₁+c+slack+2*gain ≤ b+j := by omega

/-- Equality of the two outside unordered labels would force the
    middle label. The oriented order in the first pair ends at u. -/
def SamePair {V : Type} (a b c d : V) : Prop :=
    (a=c ∧ b=d) ∨ (a=d ∧ b=c)

theorem pathLabels {V : Type} (d u v g : V) (diff : u ≠ v)
    (first : ¬ SamePair d u u v) : ¬ SamePair d u v g := by
  rintro (⟨h,_⟩|⟨_,h⟩)
  · exact first (Or.inr ⟨h,rfl⟩)
  · exact diff h

/-- A fourth distinct base is impossible if all four intersect.
    Noncentral outside bases run through b and c. -/
theorem twoBases {V : Type} (a b c x y : V)
    (ba : b ≠ a) (ca : c ≠ a) (bc : b ≠ c)
    (xa : x ≠ a) (ya : y ≠ a)
    (distinct : ¬ SamePair b x c y) :
    (b ≠ a ∧ b ≠ c ∧ x ≠ a ∧ x ≠ c) ∨
    (c ≠ a ∧ c ≠ b ∧ y ≠ a ∧ y ≠ b) := by
  by_cases xc : x = c
  · exact Or.inr ⟨ca,Ne.symm bc,ya,fun yb => distinct (Or.inr ⟨yb.symm,xc⟩)⟩
  · exact Or.inl ⟨ba,bc,xa,xc⟩

/-- A two-edge path with exclusive endpoints forces the middle
    vertex to have no other label at either port. -/
theorem monochrome (outerL outerR midL midR : Prop)
    (l : outerL) (r : outerR)
    (leftLink : ¬ (outerL ∧ midR)) (rightLink : ¬ (outerR ∧ midL)) :
    ¬ midL ∧ ¬ midR :=
  ⟨fun h => rightLink ⟨r,h⟩, fun h => leftLink ⟨l,h⟩⟩

theorem halfCore (r labels triples incidences : Nat)
    (lo : 4*labels ≤ incidences+triples)
    (hi : incidences+triples ≤ 2*r) : labels ≤ r/2 := by omega

theorem peelCore (single isolated r labels : Nat)
    (remain : r = 0 → 0 < isolated)
    (bound : labels ≤ r/2) :
    1 ≤ isolated+(r+1)/2 ∧
    single+labels+isolated+(r+1)/2 ≤ single+isolated+r := by omega

#print axioms mixed
#print axioms twoAgainst
#print axioms twoTips
#print axioms core
#print axioms spare
#print axioms budget
#print axioms necessary
#print axioms pathLabels
#print axioms twoBases
#print axioms monochrome
#print axioms halfCore
#print axioms peelCore
end Contacts
