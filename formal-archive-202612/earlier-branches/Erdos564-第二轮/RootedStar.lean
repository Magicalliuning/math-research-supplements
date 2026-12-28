import Mathlib.Tactic
import Mathlib.Combinatorics.Pigeonhole

/-! A monochromatic clique whose first vertex has one common outgoing tag.
Only the first pivot of each basic colour pays for thinning by the tag. -/

namespace RootedStar
open Finset

variable {V C W : Type*}

theorem many_out [DecidableEq V] (D : V → V → Bool)
    (total : ∀ x y, x ≠ y → D x y = true ∨ D y x = true)
    (X : Finset V) (k : ℕ) (large : 4 * k ≤ X.card) (pos : 0 < k) :
    ∃ x ∈ X, k ≤ (X.filter (fun y => y ≠ x ∧ D x y = true)).card := by
  classical
  let a : V → V → ℕ := fun x y => if y ≠ x ∧ D x y = true then 1 else 0
  have cover (x y : V) : 1 ≤ a x y + a y x + (if y = x then 1 else 0) := by
    by_cases e : x = y
    · subst y
      simp [a]
    · rcases total x y e with h | h <;> simp [a, e, Ne.symm e, h]
  have both : X.card * X.card ≤ (∑ x ∈ X, ∑ y ∈ X, a x y) +
      (∑ x ∈ X, ∑ y ∈ X, a y x) + X.card := by
    have h := sum_le_sum (s := X) (fun x _ => sum_le_sum (s := X) (fun y _ => cover x y))
    simp only [sum_add_distrib] at h
    have diag : ∑ x ∈ X, ∑ y ∈ X, (if y = x then 1 else 0 : ℕ) = X.card := by
      calc
        _ = ∑ _x ∈ X, (1 : ℕ) := by
          apply sum_congr rfl
          intro x hx
          simp [hx]
        _ = _ := by simp
    rw [diag] at h
    simpa using h
  have swap : (∑ x ∈ X, ∑ y ∈ X, a y x) = (∑ x ∈ X, ∑ y ∈ X, a x y) := sum_comm
  rw [swap] at both
  by_contra! bad
  have b : (∑ x ∈ X, ∑ y ∈ X, a x y) ≤ X.card * k := by
    calc
      _ ≤ ∑ _x ∈ X, k := by
        apply sum_le_sum
        intro x hx
        simpa [a, ← sum_filter] using (bad x hx).le
      _ = _ := by simp
  nlinarith

private theorem fibre [Fintype C] [Nonempty C] [DecidableEq C] (f : V → C) (X : Finset V)
    (k : ℕ) (large : Fintype.card C * k ≤ X.card) :
    ∃ c, k ≤ (X.filter (fun y => f y = c)).card := by
  classical
  obtain ⟨c,_,h⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := X) (t := univ) (f := f) (n := k) (fun _ _ => mem_univ _) univ_nonempty
    (by simpa using large)
  exact ⟨c,h⟩

def Result (E : V → V → C) (D : V → V → Bool) (tag : V → V → W)
    (X : Finset V) (fresh : Finset C) (k : C → ℕ) : Prop :=
  ∃ c, ∃ Y ⊆ X, k c ≤ Y.card ∧
    (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → E x y = c) ∧
    (c ∈ fresh → ∃ x ∈ Y, ∃ w, ∀ y ∈ Y, y ≠ x → D x y = true ∧ tag x y = w)

theorem extract [Fintype C] [Nonempty C] [Fintype W] [Nonempty W]
    (E : V → V → C) (D : V → V → Bool) (tag : V → V → W)
    (sym : ∀ x y, E x y = E y x)
    (total : ∀ x y, x ≠ y → D x y = true ∨ D y x = true)
    (X : Finset V) (fresh : Finset C) (k : C → ℕ) (n : ℕ)
    (fuel : ∑ c, k c ≤ n)
    (room : (4 * Fintype.card C)^n * (Fintype.card W)^fresh.card ≤ X.card) :
    Result E D tag X fresh k := by
  classical
  have pc := Fintype.card_pos (α := C)
  have pw := Fintype.card_pos (α := W)
  induction n using Nat.strong_induction_on generalizing X fresh k with
  | h n ih =>
    by_cases all : ∀ c, 0 < k c
    case neg =>
      push Not at all
      obtain ⟨c,hc⟩ := all
      obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) room)
      refine ⟨c,{x},singleton_subset_iff.mpr hx,by omega,?_,?_⟩
      · simp
      · exact fun _ => ⟨x,by simp,Classical.arbitrary W,by simp⟩
    have sn : 0 < n := lt_of_lt_of_le (lt_of_lt_of_le (all (Classical.arbitrary C))
      (single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ _))) fuel
    let rest := (4 * Fintype.card C)^(n-1) * (Fintype.card W)^fresh.card
    have rpos : 0 < rest := by unfold rest; positivity
    have enough : 4 * (Fintype.card C * rest) ≤ X.card := by
      unfold rest
      rw [show (4 * Fintype.card C)^n =
        4 * Fintype.card C * (4 * Fintype.card C)^(n-1) by
          conv => lhs; arg 2; rw [← Nat.succ_pred_eq_of_pos sn]
          exact pow_succ' _ _] at room
      simpa only [mul_assoc] using room
    obtain ⟨x,hx,big⟩ := many_out D total X _ enough (by positivity)
    let N := X.filter (fun y => y ≠ x ∧ D x y = true)
    obtain ⟨e,he⟩ := fibre (E x) N rest big
    let B := N.filter (fun y => E x y = e)
    have step : ∃ Z ⊆ B, (4 * Fintype.card C)^(n-1) *
        Fintype.card W ^ (fresh.erase e).card ≤ Z.card ∧
        (e ∈ fresh → ∃ w, ∀ y ∈ Z, tag x y = w) := by
      by_cases new : e ∈ fresh
      · let b := (4 * Fintype.card C)^(n-1) * Fintype.card W ^ (fresh.erase e).card
        have enoughTag : Fintype.card W * b ≤ B.card := by
          unfold b
          have add : (fresh.erase e).card + 1 = fresh.card := card_erase_add_one new
          change rest ≤ B.card at he
          unfold rest at he
          rw [← add, pow_succ] at he
          convert he using 1
          ring
        obtain ⟨w,hw⟩ := fibre (tag x) B _ enoughTag
        exact ⟨_,filter_subset _ _,hw,fun _ => ⟨w,fun y hy => (mem_filter.mp hy).2⟩⟩
      · exact ⟨B,Subset.refl _,by rw [erase_eq_of_notMem new]; exact he,
          fun h => (new h).elim⟩
    obtain ⟨Z,sub,bound,lab⟩ := step
    have edge (y : V) (hy : y ∈ Z) : y ∈ X ∧ y ≠ x ∧ D x y = true ∧ E x y = e := by
      obtain ⟨yn,ye⟩ := mem_filter.mp (sub hy)
      obtain ⟨yx,ne,win⟩ := mem_filter.mp yn
      exact ⟨yx,ne,win,ye⟩
    let l := fun c => k c - if c = e then 1 else 0
    have lsum : ∑ c, l c ≤ n-1 := by
      have eq : ∑ c, k c = ∑ c, (l c + if c = e then 1 else 0) := by
        apply sum_congr rfl
        intro c _
        by_cases eq : c = e
        · simp [l,eq,Nat.sub_add_cancel (all e)]
        · simp [l,eq]
      rw [sum_add_distrib] at eq
      simp at eq
      omega
    obtain ⟨c,Y,zy,sz,cl,root⟩ := ih (n-1) (by omega) Z (fresh.erase e) l lsum bound
    have yx : Y ⊆ X := fun y hy => (edge y (zy hy)).1
    by_cases same : c = e
    · subst c
      have ne : x ∉ Y := fun h => (edge x (zy h)).2.1 rfl
      refine ⟨e,insert x Y,insert_subset hx yx,?_,?_,?_⟩
      · rw [card_insert_of_notMem ne]
        simp [l] at sz
        omega
      · intro a ha b hb ab
        rcases mem_insert.mp ha with rfl | h <;> rcases mem_insert.mp hb with rfl | h'
        · exact (ab rfl).elim
        · exact (edge b (zy h')).2.2.2
        · rw [sym]
          exact (edge a (zy h)).2.2.2
        · exact cl a h b h' ab
      · intro h
        obtain ⟨w,hw⟩ := lab h
        refine ⟨x,mem_insert_self _ _,w,?_⟩
        intro y hy yn
        have yy := zy ((mem_insert.mp hy).resolve_left yn)
        exact ⟨(edge y yy).2.2.1,hw y yy⟩
    · exact ⟨c,Y,yx,by simpa [l,same] using sz,cl,fun h => root (mem_erase.mpr ⟨same,h⟩)⟩

/-- In a pair of complementary sets, orient towards a set of size
at least half. Ties may be accepted in both directions. -/
theorem masked (m : ℕ) (E : V → V → Bool × Bool)
    (B : V → V → Finset (Fin m)) (F : Finset (Fin m))
    (sym : ∀ x y, E x y = E y x)
    (part : ∀ x y, x ≠ y → (B x y).card + (B y x).card = F.card)
    (X : Finset V) (room : 2^(20*m) ≤ X.card) :
    ∃ c, ∃ Y ⊆ X, m ≤ Y.card ∧
      (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → E x y = c) ∧
      ∃ x ∈ Y, ∃ w, ∀ y ∈ Y, y ≠ x → F.card ≤ 2 * (B x y).card ∧ B x y = w := by
  classical
  let D := fun x y => decide (F.card ≤ 2 * (B x y).card)
  have total : ∀ x y, x ≠ y → D x y = true ∨ D y x = true := by
    intro x y h
    have h' := part x y h
    simp only [D,decide_eq_true_eq]
    omega
  have raw := extract E D B sym total X univ (fun _ => m) (4*m)
    (by simp [Fintype.card_prod]) (by
      simp only [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_finset,
        Fintype.card_fin]
      have eq : (4 * (2 * 2))^(4*m) * (2^m)^(2*2) = (2:ℕ)^(20*m) := by
        rw [show (4 * (2 * 2) : ℕ) = 2^4 by decide, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
      exact eq.symm ▸ room)
  simpa [Result,D] using raw

#print axioms masked
#print axioms many_out
#print axioms extract
end RootedStar
