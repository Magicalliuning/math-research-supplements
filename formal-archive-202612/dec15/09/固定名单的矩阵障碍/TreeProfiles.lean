import Mathlib.Tactic
namespace Erdos564TreeProfiles

open Finset
variable {α X Y : Type*}

/-- For a split, the profiles consist of constant vectors and
extensions on the two sides. Three sets meet only at the base vector. -/
theorem merge [Fintype α] [DecidableEq X] [DecidableEq Y]
    (a : α → X) (b : α → Y) (ha : Function.Injective a)
    (hb : Function.Injective b) (c : α)
    (A : Finset X) (B : Finset Y) (ac : a c ∈ A) (bc : b c ∈ B) :
    ((univ.image (fun i => (a i,b i))) ∪
      A.image (fun x => (x,b c)) ∪ B.image (fun y => (a c,y))).card + 2 =
        Fintype.card α + A.card + B.card := by
  classical
  let T := univ.image (fun i => (a i,b i))
  let L := A.image (fun x => (x,b c))
  let R := B.image (fun y => (a c,y))
  have et : T.card = Fintype.card α :=
    (card_image_of_injective _ (fun i j h => ha (congrArg Prod.fst h))).trans card_univ
  have el : L.card = A.card :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have er : R.card = B.card :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have tl : T ∩ L = {(a c,b c)} := by
    ext p
    simp only [T, L, mem_inter, mem_image, mem_singleton]
    constructor
    · rintro ⟨⟨i, _, rfl⟩, ⟨x, _, hx⟩⟩
      have h : c = i := hb (congrArg Prod.snd hx)
      rw [h]
    · rintro rfl
      exact ⟨⟨c, mem_univ _, rfl⟩, ⟨_, ac, rfl⟩⟩
  have tr : (T ∪ L) ∩ R = {(a c,b c)} := by
    ext p
    simp only [T,L,R,mem_inter,mem_union,mem_image,mem_singleton]
    constructor
    · rintro ⟨h, y, _, rfl⟩
      rcases h with ⟨i, _, hi⟩ | ⟨x, _, hx⟩
      · have e : i = c := ha (congrArg Prod.fst hi)
        exact hi.symm.trans (by rw [e])
      · have e : b c = y := congrArg Prod.snd hx
        rw [e]
    · rintro rfl
      exact ⟨Or.inl ⟨c, mem_univ _, rfl⟩, ⟨_, bc, rfl⟩⟩
  have e₁ := card_union_add_card_inter T L
  have e₂ := card_union_add_card_inter (T ∪ L) R
  rw [tl, card_singleton] at e₁
  rw [tr, card_singleton] at e₂
  change (T ∪ L ∪ R).card + 2 = _
  omega

theorem formula (l r t : ℕ) (hl : 1 ≤ l) (hr : 1 ≤ r) :
    1 + (2*l-1)*t + (1 + (2*r-1)*t) + (t+1) =
      1 + (2*(l+r)-1)*t + 2 := by
  have e : 2*(l+r)-1 = (2*l-1) + (2*r-1) + 1 := by omega
  rw [e, add_mul, add_mul, one_mul]
  omega

theorem no_two_columns (r : ℕ) (h : 3 ≤ r) : 1 + 3*(r-1) < r^2 := by
  have e : r = r-1+1 := by omega
  nlinarith [Nat.mul_le_mul_right (r-1) h]

/-- In a binary trie, a split consumes a fair coin while an
unsplit level does not. This identity bounds the exceptional heads. -/
theorem few_misses {X : Type*} (S : Finset X) (miss : X → ℕ) (g h : ℕ)
    (mass : ∑ x ∈ S, 2 ^ miss x ≤ (2:ℕ) ^ h) :
    (S.filter (fun x => g ≤ miss x)).card * 2 ^ g ≤ 2 ^ h := by
  let D := S.filter (fun x => g ≤ miss x)
  calc
    D.card * 2 ^ g = ∑ _x ∈ D, (2:ℕ) ^ g := by simp
    _ ≤ ∑ x ∈ D, (2:ℕ) ^ miss x := by
      exact sum_le_sum (fun x hx => Nat.pow_le_pow_right (by decide) (mem_filter.mp hx).2)
    _ ≤ ∑ x ∈ S, (2:ℕ) ^ miss x :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ 2 ^ h := mass

#print axioms merge
#print axioms formula
#print axioms no_two_columns
#print axioms few_misses
end Erdos564TreeProfiles
