import Mathlib.Tactic

namespace SpokeSavings
open Finset

variable {V : Type*}
inductive Role (V : Type*) where
| single (target : V)
| sink
| middle (tip : V)

open Role

-- Necessary compatibility of two opposite source occurrences.
def compatible : Role V → Role V → Prop
| single a, middle h => a=h
| middle h, single b => b=h
| middle _, middle _ => True
| _, _ => False

theorem sink_alone (R : Role V) : ¬ compatible sink R := by
  cases R <;> simp [compatible]

theorem sink_opposite (L : Role V) : ¬ compatible L sink := by
  cases L <;> simp [compatible]

theorem distinct_sides (a b : V) : ¬ compatible (single a) (single b) := by
  simp [compatible]

theorem unique_left {a b : V} {R : Role V}
    (ha : compatible (single a) R) (hb : compatible (single b) R) : a=b := by
  cases R <;> simp [compatible] at *
  exact ha.trans hb.symm

theorem unique_right {a b : V} {L : Role V}
    (ha : compatible L (single a)) (hb : compatible L (single b)) : a=b := by
  cases L <;> simp [compatible] at *
  exact ha.trans hb.symm

def on3 (a b c u : V) : Prop := u=a ∨ u=b ∨ u=c
def separated (A B : V → Prop) : Prop := ∀ u v, A u → A v → B u → B v → u=v

theorem leaf_page_cross {z j t x a : V}
    (xj : x≠j) (xt : x≠t) (aj : a≠j) (atip : a≠t) :
    separated (on3 z j t) (on3 x z a) := by
  unfold separated on3
  grind

theorem leaf_page_side {z j t x p h : V}
    (zx : z≠x) (zp : z≠p) (zh : z≠h) (jx : j≠x) (jp : j≠p) (jh : j≠h) :
    separated (on3 z j t) (on3 x p h) := by
  unfold separated on3
  grind

theorem sink_middle_pages {u v r z j t : V} (adj : V → Prop)
    (aj : adj j) (rn : ¬ adj r)
    (zu : z≠u) (zv : z≠v) (zr : z≠r) (ju : j≠u) (jv : j≠v) :
    separated (on3 u v r) (on3 z j t) := by
  unfold separated on3
  grind

theorem five_exchange (m : ℕ) (outer : m≤2) :
    3+m ≤ 5 ∧ 3+m < 4+m := by omega

section Independent
variable {E : Type*} [DecidableEq E]

theorem independent_by_deletion {I : Type*} (S : Finset E) (J : Finset I)
    (left right : I → E) (u : ℕ) (count : S.card=2*u) (matching : 2*J.card≤u) :
    ∃ A ⊆ S, 3*u≤2*A.card ∧ ∀ i ∈ J, ¬(left i ∈ A ∧ right i ∈ A) := by
  refine ⟨S \ J.image left, sdiff_subset, ?_, ?_⟩
  · have il : (J.image left).card ≤ J.card := card_image_le
    have sub : S ⊆ (S \ J.image left) ∪ J.image left := by
      intro e he
      by_cases a : e ∈ J.image left
      · exact mem_union_right _ a
      · exact mem_union_left _ (mem_sdiff.mpr ⟨he,a⟩)
    have b := (card_le_card sub).trans (card_union_le _ _)
    omega
  intro i hi h
  exact (mem_sdiff.mp h.1).2 (mem_image_of_mem _ hi)

omit [DecidableEq E] in
theorem transfer_independence {Z : Type*} (A : Finset E) (tail head : E → Z)
    (link : Z → Z → Prop) (J : E → E → Prop)
    (no3 : ∀ x a b c, link x a → link x b → link x c →
      link a b → link a c → link b c → False)
    (spoke : ∀ e ∈ A, link (tail e) (head e))
    (record : ∀ e ∈ A, ∀ f ∈ A, J e f →
      tail e=tail f ∧ link (head e) (head f)) :
    ∀ e ∈ A, ∀ f ∈ A, ∀ g ∈ A, J e f → J e g → J f g → False := by
  intro e he f hf g hg ef eg fg
  obtain ⟨a,h1⟩ := record e he f hf ef
  obtain ⟨b,h2⟩ := record e he g hg eg
  exact no3 _ _ _ _ (spoke e he) (a.symm ▸ spoke f hf)
    (b.symm ▸ spoke g hg) h1 h2 (record f hf g hg fg).2

theorem from_records (B W I : Finset E) (p u : ℕ)
    (base : B.card=p) (spokes : W.card=p+u) (sub : I⊆W)
    (F : Finset E → Prop)
    (record : ∀ Q, F Q →
       (∃ e ∈ Q, e ∈ B) ∨ (∃ e ∈ Q, ∃ f ∈ Q, e ∈ W ∧ f ∈ W ∧ ¬(e∈I ∧ f∈I))) :
    ∃ C : Finset E, C.card+I.card ≤ 2*p+u ∧
       ∀ Q, F Q → ∃ e ∈ Q, e ∈ C := by
  refine ⟨B ∪ (W \ I), ?_, ?_⟩
  · have h := card_union_le B (W \ I)
    have t := card_le_card sub
    rw [card_sdiff_of_subset sub] at h
    omega
  intro Q hQ
  rcases record Q hQ with ⟨e,he,b⟩ | ⟨e,he,f,hf,we,wf,miss⟩
  · exact ⟨e,he,mem_union_left _ b⟩
  by_cases ei : e∈I
  · exact ⟨f,hf,mem_union_right _ (mem_sdiff.mpr ⟨wf,fun fi => miss ⟨ei,fi⟩⟩)⟩
  exact ⟨e,he,mem_union_right _ (mem_sdiff.mpr ⟨we,ei⟩)⟩
end Independent

theorem save_third (p u a b t : ℕ)
    (twice : 3*u≤2*a) (ramsey : b≤a) (fee : t+a≤2*p+u) :
    t+(b+2)/3≤2*p := by omega

theorem elementary (p u a s : ℕ)
    (twice : 3*u≤2*a) (gap : s+u=a)
    (ramsey : 2*(p+u)≤a*(a+3)) :
    2*p≤9*s^2+5*s := by
  have le : u≤2*s := by omega
  nlinarith [Nat.mul_le_mul_right (s+u) le, Nat.mul_le_mul_right s le]

theorem restore (p r t s : ℕ)
    (fee : t+s≤2*p) (exceptions : r≤s) :
    t+3*r≤2*(p+r) := by omega

theorem sufficient (p s r : ℕ)
    (upper : 2*p≤9*s^2+5*s)
    (threshold : 9*(r-1)^2+5*(r-1) < 2*p) : r≤s := by
  by_contra! h
  have le : s≤r-1 := by omega
  nlinarith [Nat.pow_le_pow_left le 2]

theorem example_size (p t old pages : ℕ)
    (crossings : 1≤t) (owners : old+2*t≤p) (anchor : pages≤1) :
    t+old+pages≤p := by omega

#print axioms sink_alone
#print axioms sink_opposite
#print axioms distinct_sides
#print axioms unique_left
#print axioms unique_right
#print axioms leaf_page_cross
#print axioms leaf_page_side
#print axioms sink_middle_pages
#print axioms five_exchange
#print axioms independent_by_deletion
#print axioms transfer_independence
#print axioms from_records
#print axioms save_third
#print axioms elementary
#print axioms restore
#print axioms sufficient
#print axioms example_size

end SpokeSavings
