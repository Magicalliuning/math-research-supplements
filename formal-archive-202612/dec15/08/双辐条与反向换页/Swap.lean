import Std
set_option autoImplicit false
namespace Swap

/-- A drop at ux touches a group containing x. The two other
    vertices of the replacement cannot be in this group. -/
theorem outside {V : Type} (Q : V → Prop) (adj blue : V → V → Prop)
    (u v x y : V) (xq : Q x) (pu : ¬ Q u) (old : blue v x)
    (neq : x ≠ y) (sep : ¬ adj x y)
    (clique : ∀ a z, Q a → Q z → a ≠ z → adj a z)
    (red : ∀ z a, Q z → Q a → ¬ blue z a) :
    ¬ Q u ∧ ¬ Q v ∧ ¬ Q y :=
  ⟨pu, fun h => red v x h xq old, fun h => sep (clique x y xq h neq)⟩

/-- A common base endpoint v yields a surviving direction xx'.
    Its equality with either request direction is ruled out separately. -/
theorem third {V : Type} (active : V → V → Prop)
    (x x' v u w : V) (blue : V → V → Prop)
    (old : blue v x) (old' : blue v x')
    (pack : x ≠ x')
    (close : x ≠ x' → blue v x → blue v x' → active x x')
    (two : active x x' → (blue u x ∧ blue u x') ∨
                          (blue w x ∧ blue w x'))
    (no₁ : blue u x → blue u x' → blue v x → blue v x' → False)
    (no₂ : blue w x → blue w x' → blue v x → blue v x' → False) :
    False := by
  rcases two (close pack old old') with h | h
  · exact no₁ h.1 h.2 old old'
  · exact no₂ h.1 h.2 old old'

/-- In a reversal at least one of the two selected tips would be
    a blue neighbour of the other unless the orientations disagree. -/
theorem reverse {V : Type} (blue : V → V → Prop)
    (u v y u' v' y' : V) (left : blue u y) (right : blue u' y')
    (ban : ¬ blue u u') (ban' : ¬ blue u' u)
    (hit : y = u' ∨ y = v') (hit' : y' = u ∨ y' = v)
    (oriented : y = v' → y' ≠ v) : False := by
  rcases hit with a | a
  · exact ban (a ▸ left)
  rcases hit' with b | b
  · exact ban' (b ▸ right)
  exact oriented a b

/-- For each collision bucket. -/
theorem buckets (x y : Nat) : x+y ≤ 2 * max x y := by omega

/-- At most one removed spoke of a selected page leaves a distinct
    witness whenever a direction survives. -/
theorem otherPage {P D : Type} (old : P) (spokes : P → D → Prop)
    (kept : D → Prop) (p : P) (a b : D)
    (ha : spokes old a) (hb : spokes old b)
    (keep : kept a ∨ kept b) (surv : ∀ z, spokes p z → ¬ kept z) :
    p ≠ old := by
  rintro rfl
  exact keep.elim (surv a ha) (surv b hb)

theorem budget (t m d f e released packing cover : Nat)
    (pack : 3*t+m+d ≤ packing) (raw : cover ≤ 3*t+3*m)
    (pay : cover+released ≤ 9*t+4*d+m+f+e)
    (room : f+e ≤ released+1) : cover ≤ 2*packing := by omega

/-- Edges of the second centre xyq, xya, xzr, xzs outside its bases.
    Shared ax is 0, six nonshared spokes are 1 through 6, ay is 7. -/
def both (bought : List Nat) : Bool :=
  let free := fun x y => !bought.contains x && !bought.contains y
  (free 1 2 || free 0 7) && (free 3 4 || free 5 6)

theorem activation : both [0,1,2,3,4] = false ∧
                     both [1,2,3,4] = true := by decide

/-- Count pages before buying the matching resources.  If the original page
    itself survives, the release rule already provides a second page. -/
theorem twoPages {P D : Type} (old p : P) (r : D) (spokes : P → D → Prop)
    (available : P → Prop) (released : D → Prop)
    (has : spokes old r) (present : available p)
    (survives : spokes p r → released r)
    (eligible : released r → ∃ q, available q ∧ q ≠ old) :
    ∃ q, available q ∧ q ≠ old := by
  by_cases same : p = old
  · subst p
    exact eligible (survives has)
  · exact ⟨p,present,same⟩

/-- Two old pages, with or without free alternatives in both directions.
    The fee and the initial number of doubly supported groups are separate. -/
def feeAndCount (alt : Bool) (paid : List Nat) : Bool × Nat :=
  let open₁ := alt || (!paid.contains 1 && !paid.contains 2)
  let open₂ := alt || (!paid.contains 3 && !paid.contains 4)
  (open₁ && open₂, if alt then 1 else 0)

theorem forbiddenDrop :
    feeAndCount true [] = (true,1) ∧
    feeAndCount false [1,2,3,4] = (false,0) ∧
    feeAndCount false [] = (true,0) := by decide

theorem weights (base restored released blocked total kept : Nat)
    (active : 2*restored ≤ base + blocked)
    (chosen : kept+blocked = 2*released)
    (half : total ≤ 2*kept) (sufficient : 2*base ≤ total+7) :
    restored ≤ released+1 := by omega

/-- Numeric obstruction at eight; no assertion of graph realizability. -/
theorem eight :
    ∃ base restored released blocked total kept : Nat,
      2*restored ≤ base + blocked ∧ kept+blocked = 2*released ∧
      total ≤ 2*kept ∧ 2*base ≤ total+8 ∧ restored > released+1 :=
  ⟨4,2,0,0,0,0,by decide⟩

theorem saved (base restored released blocked total kept : Nat)
    (active : 2*restored ≤ base + blocked)
    (chosen : kept+blocked = 2*released)
    (half : total ≤ 2*kept) (sufficient : 2*base ≤ total) :
    restored ≤ released := by omega

#print axioms outside
#print axioms third
#print axioms reverse
#print axioms buckets
#print axioms otherPage
#print axioms budget
#print axioms activation
#print axioms twoPages
#print axioms forbiddenDrop
#print axioms weights
#print axioms eight
#print axioms saved
end Swap
