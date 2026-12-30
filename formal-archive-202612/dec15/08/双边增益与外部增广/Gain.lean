import Std
namespace StarGain

/-- With h outside triangles and d in the centre, adding both pages
    surpasses the optimum k. This guards the one-triangle error. -/
theorem count_two_extra (d h k : Nat) (old : k = d + h + 1) :
    d + h + 2 = k + 1 ∧ k < d + h + 2 := by omega

/-- The graph argument supplies pack and restore. The two simultaneous
    purchases exhaust the budget even after restoring the third base. -/
theorem joint_pair (a h k n t u : Nat) (old : k = a + h + 1)
    (pack : n + h + 2 ≤ k) (base : 2*a ≤ u)
    (restore : u ≤ t + 2) (proper : t ≤ 2*n) :
    n + 1 = a ∧ t + 2 = 2*a ∧ u = 2*a := by omega

/-- A block L sees only colour p. An external p page bounds L with q,r
    restored, while an incident p page bounds X+q+r with one spoke removed. -/
theorem monochrome (k l x b n cL cX : Nat) (old : k = l + x + 1)
    (outside : x + 1 + b ≤ k) (incident : n + l + 1 ≤ k)
    (tight : 2*k ≤ cL + cX) (left : cL ≤ 2*b) (right : cX ≤ 1 + 2*n) :
    False := by omega

/-- In a two by two support covering its four vertices, there is a
    perfect matching. A, B, C, D meet the indicated pairs of positions. -/
theorem nonstar_matching {ac ad bc bd : Prop} (a : ac ∨ ad) (b : bc ∨ bd)
    (c : ac ∨ bc) (d : ad ∨ bd) : (ac ∧ bd) ∨ (ad ∧ bc) := by
  by_cases u : ac
  · by_cases v : bd
    · exact .inl ⟨u,v⟩
    · exact .inr ⟨d.resolve_right v, b.resolve_right v⟩
  · exact .inr ⟨a.resolve_left u, c.resolve_left u⟩

/-- After two faces with distinct tips have been found, the opposite
    q positions cannot carry extra tips. X and Y are on the same base. -/
theorem forced_two_tips {Tip : Type} (X Y : Tip → Prop)
    (x y : Tip) (hx : X x) (hy : Y y) (xy : x ≠ y)
    (unique : ∀ z, X z → Y z → False)
    (atA : ∀ z, X z → x ≠ y → z ≠ x → z ≠ y → False)
    (atB : ∀ z, Y z → y ≠ x → z ≠ y → z ≠ x → False) :
    (∀ z, X z ↔ z = x) ∧ (∀ z, Y z ↔ z = y) := by
  constructor
  · intro z
    constructor
    · intro hz
      apply Classical.byContradiction
      exact fun ne => atA z hz xy ne (fun eq => unique y (eq ▸ hz) hy)
    · intro e
      exact e.symm ▸ hx
  · intro z
    constructor
    · intro hz
      apply Classical.byContradiction
      exact fun ne => atB z hz xy.symm ne (fun eq => unique x hx (eq ▸ hz))
    · intro e
      exact e.symm ▸ hy

#print axioms count_two_extra
#print axioms joint_pair
#print axioms monochrome
#print axioms nonstar_matching
#print axioms forced_two_tips

/-- A full and a baseline choice on A, and one optimum on the rest. -/
theorem fixed_gain_or_switch {U L : Type} (inA : U → Prop)
    (leaf : U → L) (P Q : U → Prop) (s : U)
    (noP : ∀ z, P z → ¬ inA z)
    (fixedFails : ∀ w, Q w → inA w)
    (switchFails : ∀ z w, P z → z ≠ s → ¬ inA z →
      Q w → inA w → leaf z = leaf w)
    (i j : L) (ij : i ≠ j)
    (alive : ∀ l, l = i ∨ l = j →
      (∃ z, P z ∧ leaf z = l) ∧ (∃ w, Q w ∧ leaf w = l)) :
    False := by
  obtain ⟨⟨x,px,lx⟩,⟨y,qy,ly⟩⟩ := alive i (.inl rfl)
  obtain ⟨⟨u,pu,lu⟩,⟨v,qv,lv⟩⟩ := alive j (.inr rfl)
  by_cases h : x = s
  · have us : u ≠ s := fun e => ij (lx.symm.trans
      ((congrArg leaf (h.trans e.symm)).trans lu))
    have c := switchFails u y pu us (noP _ pu) qy (fixedFails _ qy)
    exact ij (ly.symm.trans (c.symm.trans lu))
  · have c := switchFails x v px h (noP _ px) qv (fixedFails _ qv)
    exact ij (lx.symm.trans (c.trans lv))

/-- An external optimum avoiding a P contact excludes every Q contact
    on the gain side outside the specified leaf. -/
theorem compulsory_if_two {L R : Type} (leaf : L) (first second : L)
    (diff : first ≠ second) (uses : R → Prop)
    (one : ∀ r, ¬ uses r → leaf = first)
    (two : ∀ r, ¬ uses r → leaf = second) :
    ∀ r, uses r := by
  intro r
  apply Classical.byContradiction
  intro miss
  exact diff ((one r miss).symm.trans (two r miss))

/-- Combining the old path lower bound with a gain in A. -/
theorem complement_exact (x a t h k : Nat)
    (base : k = x + h) (path : x ≤ a + t + 1)
    (gain : a + 1 + t + h ≤ k) :
    x = a + t + 1 ∧ k < (a + 1) + t + h + 1 ∧
      k < a + t + h + 2 := by omega

/-- A surviving Q mark away from the split leg eliminates the even
    lower-left cover value in the four-graph profile. -/
theorem odd_profile (h rest tau : Nat)
    (one : 2*h ≤ tau + 1) (forced : rest + 1 = h)
    (pay : tau ≤ 1 + 2*rest) : tau + 1 = 2*h := by omega

#print axioms fixed_gain_or_switch
#print axioms compulsory_if_two
#print axioms complement_exact
#print axioms odd_profile
end StarGain
