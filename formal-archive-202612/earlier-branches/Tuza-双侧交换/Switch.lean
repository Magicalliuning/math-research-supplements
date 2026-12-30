import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace TerminalSwitch

variable {V : Type*}

/-- Reachability after the separator has been deleted. The seed gives
a path of length zero if a resource bears both marks. -/
inductive Reach (adj : V → V → Prop) (left cut : V → Prop) : V → Prop
  | seed (x) : left x → ¬cut x → Reach adj left cut x
  | step {x y} : Reach adj left cut x → adj x y → ¬cut y → Reach adj left cut y

/-- Boolean true is the region where old owners must be preserved.
Other uncut regions are swapped. -/
theorem choose_switch (adj : V → V → Prop) (left right cut : V → Prop)
    (symm : ∀ a b, adj a b → adj b a)
    (sep : ∀ a, Reach adj left cut a → ¬right a) :
    ∃ keep : V → Bool,
      (∀ a, ¬cut a → left a → keep a = true) ∧
      (∀ a, ¬cut a → right a → keep a = false) ∧
      ∀ a b, ¬cut a → ¬cut b → adj a b → keep a = keep b := by
  classical
  refine ⟨fun a => decide (Reach adj left cut a), ?_, ?_, ?_⟩
  · intro a ha la
    exact decide_eq_true (Reach.seed a la ha)
  · intro a _ ra
    exact decide_eq_false (fun h => sep a h ra)
  · intro a b ha hb edge
    have iff : Reach adj left cut a ↔ Reach adj left cut b :=
      ⟨fun h => Reach.step h edge hb, fun h => Reach.step h (symm a b edge) ha⟩
    simp only [iff]

def owner (keep old : Bool) : Bool := if keep then old else !old

/-- Opposite old owners yield opposite new owners on each uncut
conflict. This avoids a packing collision and pays a base triangle
once in each of the two covers. -/
theorem opposite (ka kb i j : Bool) (same : ka=kb) (ne : i ≠ j) :
    owner ka i ≠ owner kb j ∧ ∀ t, owner ka i=t ∨ owner kb j=t := by
  subst kb
  cases ka <;> cases i <;> cases j <;> simp_all [owner]

/-- After mixing, the u side of output t comes from old t and the v
side from old !t. An endpoint requiring one of those owners goes to
the appropriate output. -/
theorem marks (keep i : Bool) (u v : Prop)
    (hu : u → keep=true) (hv : v → keep=false) :
    (u → owner keep i = i) ∧ (v → owner keep i = !i) := by
  constructor
  · intro h; simp [owner,hu h]
  · intro h; simp [owner,hv h]

/-- An exclusive item has weight zero or two when cut and weight one
otherwise. The two identities below apply to arbitrary finite sets. -/
def contributes (duplicate cut keep old dest : Bool) : ℤ :=
  if cut then (if duplicate then 1 else 0) else (if owner keep old = dest then 1 else 0)

theorem local_account (cut keep old : Bool) :
    contributes false cut keep old true + contributes false cut keep old false =
      1 - (cut.toNat : ℤ) ∧
    contributes true cut keep old true + contributes true cut keep old false =
      1 + (cut.toNat : ℤ) := by
  cases cut <;> cases keep <;> cases old <;> decide

theorem total_account (s : Finset V) (cut keep old : V → Bool) :
    (∑ x ∈ s, (contributes false (cut x) (keep x) (old x) true +
      contributes false (cut x) (keep x) (old x) false)) =
       ∑ x ∈ s, (1 - ((cut x).toNat : ℤ)) ∧
    (∑ x ∈ s, (contributes true (cut x) (keep x) (old x) true +
      contributes true (cut x) (keep x) (old x) false)) =
       ∑ x ∈ s, (1 + ((cut x).toNat : ℤ)) := by
  constructor
  · exact Finset.sum_congr rfl (fun x _ => (local_account (cut x) (keep x) (old x)).1)
  · exact Finset.sum_congr rfl (fun x _ => (local_account (cut x) (keep x) (old x)).2)

/-- The off-diagonal inequalities use different signs for the common
base graph's residual packing number and forced cover cost. -/
theorem packing_cut (p q m n losses bypass : ℤ)
    (rearrange : m+n = 2*p-losses-bypass)
    (first : m ≤ q) (second : n ≤ q) :
    2*(p-q) ≤ losses+bypass := by omega

theorem packing_profile (p m n a b cut direct : ℤ)
    (sum : m+n = 2*p-cut-direct)
    (first : m ≤ p-a) (second : n ≤ p-b) :
    a+b ≤ cut+direct := by omega

theorem cover_profile (c m n a b cut : ℤ)
    (sum : m+n = 2*c+cut)
    (first : c+a ≤ m) (second : c+b ≤ n) :
    a+b ≤ cut := by omega

/-- In a minimum strict counterexample, each page pair is a blocker
and admits a common minimum cover. -/
theorem same_page (k t p c q d : ℤ)
    (strict : 2*k<t) (restore : t≤c+1) (proper : c≤2*p)
    (mono : p≤k) (page : q+1≤k) (remove : c≤d+2) (sub : d≤2*q) :
    c=2*k ∧ p=k ∧ t=2*k+1 ∧ q=k-1 ∧ d=c-2 := by omega

theorem mixed_pair (p t r : ℤ)
    (strict : 2*p<t) (mono : r≤p) (lift : t≤2*r+2) :
    r=p := by omega

theorem two_cuts (a b cut direct : ℤ) (h : a+b ≤ cut+direct)
    (costA : 1 ≤ a) (costB : 1 ≤ b) (noBypass : direct=0) :
    2 ≤ cut := by omega

/-- Common vertices can be assigned one of the two labels x,y.
In a crossed optimum the sets of u- and v-vertices in the same
packing are disjoint. The same disjointness holds for kept u- and
v-spokes of opposite covers. -/
theorem disjoint_labels (U V' : V → Prop) {x y : V}
    (common : ∀ z, U z → V' z → z=x ∨ z=y)
    (notY : ¬ U y) (notX : ¬ V' x) :
    ∀ z, U z → ¬ V' z := by
  intro z u v
  rcases common z u v with h|h
  · exact notX (h ▸ v)
  · exact notY (h ▸ u)

/-- Each colour class within a two-page cover pair omits one of the
two common vertices. This rules out double marking of any edge. -/
theorem no_double_mark (L R : V → Prop) {x y : V}
    (common : ∀ v, L v → R v → v=x ∨ v=y) (absent : ¬ L x)
    {a b : V} (ne : a≠b) (la : L a) (lb : L b) (ra : R a) (rb : R b) :
    False := by
  have ha := common a la ra
  have hb := common b lb rb
  grind

/-- A path between the two marks has at least three vertices if there
is no common mark and no mark-to-mark edge. -/
theorem three_vertices {a b : V} (L R : V → Prop) (edge : V → V → Prop)
    (noCommon : ∀ v, L v → ¬ R v)
    (noEdge : ∀ x y, L x → R y → ¬ edge x y)
    (la : L a) (rb : R b) : a ≠ b ∧ ¬edge a b := by
  refine ⟨?_,noEdge a b la rb⟩
  intro h
  exact noCommon b (h ▸ la) rb

end TerminalSwitch

#print axioms TerminalSwitch.choose_switch
#print axioms TerminalSwitch.opposite
#print axioms TerminalSwitch.marks
#print axioms TerminalSwitch.local_account
#print axioms TerminalSwitch.total_account
#print axioms TerminalSwitch.packing_cut
#print axioms TerminalSwitch.packing_profile
#print axioms TerminalSwitch.cover_profile
#print axioms TerminalSwitch.same_page
#print axioms TerminalSwitch.mixed_pair
#print axioms TerminalSwitch.two_cuts
#print axioms TerminalSwitch.disjoint_labels
#print axioms TerminalSwitch.no_double_mark
#print axioms TerminalSwitch.three_vertices
