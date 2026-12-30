import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Finite conflict graph calculation. The reduction from triangle packings is in README.md. -/
namespace TuzaTransfer
open Finset
variable {V : Type*} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

def Indep (A : Finset V) : Prop := ∀ x ∈ A, ∀ y ∈ A, ¬R x y

private theorem block (sym : ∀ {x y}, R x y → R y x) (irr : ∀ x, ¬R x x)
    (tri : ∀ {x y z}, R x y → R x z → ¬R y z)
    (s : Finset V) (ne : s.Nonempty)
    (deg : ∀ x ∈ s, (s.filter (R x)).card ≤ 2) :
    ∃ A B : Finset V, A.Nonempty ∧ A ⊆ B ∧ B ⊆ s ∧ Indep R A ∧
      (∀ x ∈ A, ∀ y ∈ s, R x y → y ∈ B) ∧ 2 * B.card ≤ 5 * A.card := by
  by_cases h : ∃ x ∈ s, 1 < (s.filter (R x)).card
  · obtain ⟨x, hx, h⟩ := h
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
    obtain ⟨ha, hxa⟩ := mem_filter.mp ha
    obtain ⟨hb, hxb⟩ := mem_filter.mp hb
    let N := s.filter (R a) ∪ s.filter (R b)
    have hn : N ⊆ s := union_subset (filter_subset _ _) (filter_subset _ _)
    have hn3 : N.card ≤ 3 := by
      have hi : 0 < (s.filter (R a) ∩ s.filter (R b)).card :=
        card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_filter.mpr ⟨hx,sym hxa⟩,
          mem_filter.mpr ⟨hx,sym hxb⟩⟩⟩
      dsimp [N]
      have he := card_union_add_card_inter (s.filter (R a)) (s.filter (R b))
      have h1 := deg a ha
      have h2 := deg b hb
      omega
    refine ⟨{a,b}, {a,b} ∪ N, by simp, subset_union_left,
      union_subset (Finset.insert_subset ha (singleton_subset_iff.mpr hb)) hn, ?_, ?_, ?_⟩
    · intro u hu v hv
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
      · exact irr _
      · exact tri hxa hxb
      · exact tri hxb hxa
      · exact irr _
    · intro u hu v hv huv
      apply mem_union_right
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨hv,huv⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hv,huv⟩)
    · have hc : ({a,b} : Finset V).card = 2 := by simp [hab]
      have := card_union_le ({a,b} : Finset V) N
      omega
  · obtain ⟨a, ha⟩ := ne
    have hd : (s.filter (R a)).card ≤ 1 := Nat.le_of_not_lt (fun hl => h ⟨a,ha,hl⟩)
    refine ⟨{a}, {a} ∪ s.filter (R a), by simp, subset_union_left,
      union_subset (by simpa) (filter_subset _ _), ?_, ?_, ?_⟩
    · simpa [Indep] using irr a
    · intro x hx y hy hxy
      rw [mem_singleton.mp hx] at hxy
      exact mem_union_right _ (mem_filter.mpr ⟨hy,hxy⟩)
    · have := card_union_le ({a} : Finset V) (s.filter (R a))
      simp only [card_singleton] at *
      omega

theorem two_fifths (sym : ∀ {x y}, R x y → R y x) (irr : ∀ x, ¬R x x)
    (tri : ∀ {x y z}, R x y → R x z → ¬R y z)
    (s : Finset V) (deg : ∀ x ∈ s, (s.filter (R x)).card ≤ 2) :
    ∃ I ⊆ s, Indep R I ∧ 2 * s.card ≤ 5 * I.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      exact ⟨∅, by simp [Indep]⟩
    obtain ⟨A,B,hn,ha,hb,hi,hnbr,hcount⟩ := block R sym irr tri s h deg
    have sub : s \ B ⊆ s := sdiff_subset
    have lt : s \ B ⊂ s := by
      obtain ⟨x,hx⟩ := hn
      exact ⟨sub, fun e => (mem_sdiff.mp (e (hb (ha hx)))).2 (ha hx)⟩
    obtain ⟨I,his,hii,hsize⟩ := ih _ lt (fun x hx =>
      (card_le_card (filter_subset_filter _ sub)).trans (deg x (sub hx)))
    have dis : Disjoint A I :=
      disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (his hy)).2 (ha hx))
    have cross : ∀ x ∈ A, ∀ y ∈ I, ¬R x y :=
      fun x hx y hy hxy => (mem_sdiff.mp (his hy)).2 (hnbr x hx y (sub (his hy)) hxy)
    refine ⟨A ∪ I, union_subset (Subset.trans ha hb) (Subset.trans his sub), ?_, ?_⟩
    · intro x hx y hy
      rcases mem_union.mp hx with h1|h1 <;> rcases mem_union.mp hy with h2|h2
      · exact hi _ h1 _ h2
      · exact cross _ h1 _ h2
      · exact fun hxy => cross _ h2 _ h1 (sym hxy)
      · exact hii _ h1 _ h2
    · rw [card_union_of_disjoint dis]
      have := card_sdiff_add_card_eq_card hb
      omega

theorem slot_bound (sym : ∀ {x y}, R x y → R y x) (irr : ∀ x, ¬R x x)
    (tri : ∀ {x y z}, R x y → R x z → ¬R y z)
    (s : Finset V) (deg : ∀ x ∈ s, (s.filter (R x)).card ≤ 2)
    (j i l c : ℕ) (full : ∀ I ⊆ s, Indep R I → I.card ≤ c)
    (count : 2*j + c ≤ i + l + s.card) : 4*j ≤ 2*i + 2*l + 3*c := by
  obtain ⟨I, sub, ind, h⟩ := two_fifths R sym irr tri s deg
  have := full I sub ind
  omega
end TuzaTransfer

namespace TuzaTransfer
/- A slot is the set of two endpoints in a root, along a chosen transfer.
   An edge of the conflict graph has two disjoint slots in the same cell.
   A "rainbow" triangle on three distinct cells is excluded by the packing
   exchange proved in the note. No graph library conventions are required. -/
theorem no_three_cycle {V Cell Point : Type*} (R : V → V → Prop)
    (sym : ∀ {x y}, R x y → R y x) (irr : ∀ x, ¬R x x)
    (cell : V → V → Cell) (slot : V → V → Point → Prop)
    (inside : Cell → Point → Prop)
    (rev : ∀ {x y}, R x y → cell x y = cell y x)
    (unique : ∀ {x y z}, R x y → R x z → y ≠ z → cell x y ≠ cell x z)
    (inc : ∀ {x y p}, R x y → slot x y p → inside (cell x y) p)
    (opp : ∀ {x y p}, R x y → slot x y p → ¬slot y x p)
    (contact : ∀ {x y z}, R x y → R x z → y ≠ z → ∃ p, slot x y p ∧ slot x z p)
    (noRainbow : ∀ {a b c p q r}, a ≠ b → b ≠ c → c ≠ a →
      p ≠ q → q ≠ r → r ≠ p → inside a p → inside a q →
      inside b q → inside b r → inside c r → ¬inside c p) :
    ∀ {x y z}, R x y → R x z → ¬R y z := by
  intro x y z xy xz yz
  have ne : ∀ {u v}, R u v → u ≠ v := by
    intro u v huv he
    subst v
    exact irr _ huv
  have yx := sym xy
  have zx := sym xz
  have zy := sym yz
  obtain ⟨p,pxy,pxz⟩ := contact xy xz (ne yz)
  obtain ⟨q,qyz,qyx⟩ := contact yz yx (ne zx)
  obtain ⟨r,rzx,rzy⟩ := contact zx zy (ne xy)
  have ab : cell x y ≠ cell y z := by rw [rev xy]; exact unique yx yz (ne xz)
  have bc : cell y z ≠ cell z x := by rw [rev yz]; exact unique zy zx (ne yx)
  have ca : cell z x ≠ cell x y := by rw [rev zx]; exact unique xz xy (ne zy)
  apply noRainbow ab bc ca (p := p) (q := q) (r := r)
  · exact fun h => opp xy pxy (h.symm ▸ qyx)
  · exact fun h => opp yz qyz (h.symm ▸ rzy)
  · exact fun h => opp zx rzx (h.symm ▸ pxz)
  · exact inc xy pxy
  · rw [rev xy]; exact inc yx qyx
  · exact inc yz qyz
  · rw [rev yz]; exact inc zy rzy
  · exact inc zx rzx
  · rw [rev zx]; exact inc xz pxz
end TuzaTransfer

namespace TuzaTransfer
/-- Omit one vertex per tetrahedron. For a triangle whose edges lie in
three distinct blocks, maximality would require at least one of the
corresponding three faces to meet its assigned edge. -/
theorem rainbow_exchange {Cell Point : Type*} [DecidableEq Cell]
    (inside : Cell → Point → Prop)
    (initial : Cell → Point) (valid : ∀ c, inside c (initial c))
    (maximal : ∀ omitted : Cell → Point, (∀ c, inside c (omitted c)) →
      ∀ {a b c p q r}, a ≠ b → b ≠ c → c ≠ a → p ≠ q → q ≠ r → r ≠ p →
      inside a p → inside a q → inside b q → inside b r → inside c r → inside c p →
      (p ≠ omitted a ∧ q ≠ omitted a) ∨ (q ≠ omitted b ∧ r ≠ omitted b) ∨
      (r ≠ omitted c ∧ p ≠ omitted c)) :
    ∀ {a b c p q r}, a ≠ b → b ≠ c → c ≠ a → p ≠ q → q ≠ r → r ≠ p →
      inside a p → inside a q → inside b q → inside b r → inside c r → ¬inside c p := by
  intro a b c p q r ab bc ca pq qr rp ap aq bq br cr cp
  let skipVertex := fun d => if d = a then p else if d = b then q else if d = c then r else initial d
  have h : ∀ d, inside d (skipVertex d) := by
    intro d
    dsimp [skipVertex]
    split_ifs with ha hb hc
    · exact ha.symm ▸ ap
    · exact hb.symm ▸ bq
    · exact hc.symm ▸ cr
    · exact valid d
  have he := maximal skipVertex h ab bc ca pq qr rp ap aq bq br cr cp
  simp [skipVertex, ab.symm, ca, bc.symm] at he
end TuzaTransfer
