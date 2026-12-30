import ExchangeBank

/-!
A row of reflected pairs. At position i choose two entries with sum
D or D+w i. The other two entries remain in the row. A complete sequence
of differences supplies a whole integer interval. Liuning Peng with
OpenAI Codex.
-/
namespace ExchangeBank
open Finset
variable {l D q g K : ℕ}

def tile (D a w : ℕ) : Bag :=
  ({a} : Bag)+{a+w}+{D-a}+{D-(a+w)}

lemma tile_size (D a w : ℕ) : (tile D a w).card=4 := by
  simp [tile]

lemma tile_weight {a w : ℕ} (fit : a+w ≤ D) : (tile D a w).sum=2*D := by
  simp only [tile,Multiset.sum_add,Multiset.sum_singleton];omega

lemma tile_choice {a w : ℕ} (fit : a+w ≤ D) (d : ℕ) (allowed : d=0 ∨ d=w) :
    ∃ P Q : Bag, tile D a w=P+Q ∧ P.card=2 ∧ P.sum=D+d := by
  rcases allowed with rfl|h
  · refine ⟨({a} : Bag)+{D-a},({a+w} : Bag)+{D-(a+w)},?_,by simp,?_⟩
    · unfold tile;ac_rfl
    · simp only [Multiset.sum_add,Multiset.sum_singleton];omega
  · subst d
    refine ⟨({a+w} : Bag)+{D-a},({a} : Bag)+{D-(a+w)},?_,by simp,?_⟩
    · unfold tile;ac_rfl
    · simp only [Multiset.sum_add,Multiset.sum_singleton];omega

def bank (D q l g : ℕ) (w : ℕ → ℕ) : Bag :=
  ∑ i ∈ range l, tile D (i*q+g) (w i)

lemma bank_size (w : ℕ → ℕ) : (bank D q l g w).card=l*4 := by
  rw [bank,Multiset.card_sum]
  simp [tile_size]

lemma bank_weight (w : ℕ → ℕ) (fit : ∀ i < l, i*q+g+w i ≤ D) :
    (bank D q l g w).sum=l*(2*D) := by
  rw [bank,Multiset.sum_sum]
  calc
    _ = ∑ _ ∈ range l, 2*D :=
      sum_congr rfl fun i hi => tile_weight (fit _ (mem_range.mp hi))
    _ = _ := by simp

/-- No monotonicity of the jump sizes is required for the coverage lemma. -/
theorem intervals (w : ℕ → ℕ) (fit : ∀ i < l, i*q+g+w i ≤ D)
    (cover : ∀ i < l, w i ≤ (∑ j ∈ range i, w j)+1)
    (wide : K ≤ ∑ i ∈ range l, w i) :
    Flex (l*2) (l*D) K (bank D q l g w) := by
  intro d hd
  replace hd := hd.trans wide
  clear wide
  induction l generalizing d with
  | zero =>
    simp only [range_zero,sum_empty] at hd
    refine ⟨0,0,by simp [bank],by simp,by simp [show d=0 by omega]⟩
  | succ l ih =>
    rw [sum_range_succ] at hd
    let s := ∑ j ∈ range l, w j
    let p := if d ≤ s then 0 else w l
    have small : d-p ≤ s := by
      have := cover l (by omega)
      unfold p s;split <;> omega
    have dp : p ≤ d := by
      have := cover l (by omega)
      unfold p s;split <;> omega
    have hp : p=0 ∨ p=w l := by unfold p;split <;> simp
    obtain ⟨A,B,e,ca,wa⟩ := ih (fun i hi => fit i (by omega))
      (fun i hi => cover i (by omega)) (d-p) small
    obtain ⟨P,Q,f,cp,wp⟩ := tile_choice (fit l (by omega)) p hp
    have split : bank D q (l+1) g w=bank D q l g w+tile D (l*q+g) (w l) := by
      rw [bank,bank,sum_range_succ]
    refine ⟨A+P,B+Q,?_,?_,?_⟩
    · rw [split,e,f];ac_rfl
    · rw [Multiset.card_add,ca,cp,Nat.succ_mul]
    · rw [Multiset.sum_add,wa,wp,Nat.succ_mul];omega
end ExchangeBank
