import Std

namespace SameBase
variable {I : Type}

/-- Contract the edges of a fixed perfect matching. A step i -> j
    means that the right member of i conflicts with the left member of j. -/
inductive Reaches (arc : I → I → Prop) (start : I → Prop) : I → Prop where
  | seed {i : I} : start i → Reaches arc start i
  | more {i j : I} : Reaches arc start i → arc i j → Reaches arc start j

/-- Exact choice/path dichotomy for the two options in each matched pair. -/
theorem switch_iff (arc : I → I → Prop) (start stop : I → Prop) :
    (∃ w : I → Prop, (∀ i, start i → w i) ∧ (∀ i, stop i → ¬ w i) ∧
        (∀ i j, arc i j → w i → w j)) ↔
    ¬ ∃ j, Reaches arc start j ∧ stop j := by
  constructor
  · rintro ⟨w, beginIn, endOut, closed⟩ ⟨j,path,hit⟩
    apply endOut j hit
    clear hit
    induction path with
    | seed h => exact beginIn _ h
    | more _ e ih => exact closed _ _ e ih
  · intro none
    exact ⟨Reaches arc start, fun _ h => .seed h,
      fun j h p => none ⟨j,p,h⟩, fun _ _ e p => .more p e⟩

theorem splice (w : I → Prop) (arc : I → I → Prop)
    (closed : ∀ i j, arc i j → w i → w j) :
    (∀ i j, arc i j → ¬ w i ∨ w j) ∧
    (∀ i j, arc i j → ¬ (w i ∧ ¬ w j)) := by
  classical
  constructor
  · intro i j e
    by_cases h : w i
    · exact .inr (closed i j e h)
    · exact .inl h
  · exact fun i j e c => c.2 (closed i j e c.1)

/-- Restoration of a minimal non-purchasable set. Nonempty I has size t. -/
theorem restoration (s t b c u : Nat)
    (fail : b < c+s) (removeOne : c+(s-1) ≤ b)
    (pos : 0 < s) (lo : b ≤ u+(s-t)) (hi : u+(s-t) ≤ b) (sub : t ≤ s) :
    c+s=b+1 ∧ u+s=b+t := by omega

/-- The rank of a residual packing after an additional joint avoidance. -/
theorem joint_bound (a s c w n : Nat) (fail : c+s=2*a+1)
    (budget : c ≤ w+2*n) : a ≤ n+(s-1+w)/2 := by omega

/-- Values of the two alternative extensions. The bound on their union
    is supplied by appending the external page to the actual packing. -/
theorem two_extensions (a d up nuU nuP nuBoth tauP : Nat)
    (base : d+1=a) (single : nuU=a)
    (miss : up=2*a) (del : up ≤ tauP+1)
    (pay : tauP ≤ 2*d+1) (hered : tauP ≤ 2*nuP)
    (mono : nuP ≤ nuBoth) (pack : nuBoth ≤ a) :
    nuU=nuP ∧ nuP=nuBoth ∧ nuP=a ∧ tauP+1=2*a := by omega

#print axioms switch_iff
#print axioms splice
#print axioms restoration
#print axioms joint_bound
#print axioms two_extensions
end SameBase
