import Mathlib

/-! Finite identities used to locate the physical endpoints of a sum row. -/

namespace Erdos66TruncatedRows

open Finset Polynomial

/-- The height displacement is linear in the difference of the two colour
labels once their sum is specified. -/
theorem endpoint_height {F : Type*} [Field F] (t i j x v z : F)
    (first : x^2 = (t+i)*v) (second : (-x)^2 = (t+j)*(2*z-v)) :
    (2*t+i+j)*(v-z) = (j-i)*z := by
  linear_combination second - first

/-- Completing the square turns an ordered pair of parabolic points into
exactly the radical equation used for a general horizontal target. -/
theorem radical_equation {F : Type*} [Field F] (u v a b x : F)
    (hu : u ≠ 0) (hv : v ≠ 0) (hs : u+v ≠ 0) :
    (x^2/u + (a-x)^2/v = b) ↔
      ((u+v)*x-u*a)^2 = u*v*((u+v)*b-a^2) := by
  have identity :
      ((u+v)*x-u*a)^2-u*v*((u+v)*b-a^2) =
      (u+v)*(u*v)*(x^2/u+(a-x)^2/v-b) := by
    field_simp
    ring
  rw [← sub_eq_zero, ← sub_eq_zero (a := ((u+v)*x-u*a)^2), identity]
  exact ⟨fun h => by rw [h, mul_zero], fun h =>
    (mul_eq_zero.mp h).resolve_left (mul_ne_zero hs (mul_ne_zero hu hv))⟩

/-- Distinct solutions at equal height give a nontrivial signed slope
unless both horizontal coordinates were zero. -/
theorem collision_line {F : Type*} [Field F] (x y a b : F)
    (sameSum : x+y = a*x+b*y) : (1-a)*x = (b-1)*y := by
  linear_combination sameSum

private def linePairs {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a b : F) : Finset ((F × F) × (F × F)) :=
  (univ.filter fun z : F × F => (1-a)*z.1 = (b-1)*z.2).image
    (fun z => (z, (a*z.1, b*z.2)))

private theorem linePairs_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a b : F} (hne : a ≠ 1 ∨ b ≠ 1) : (linePairs a b).card ≤ Fintype.card F := by
  apply card_image_le.trans
  change _ ≤ (univ : Finset F).card
  rcases hne with ha | hb
  · apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
    intro x hx y hy h
    apply Prod.ext _ h
    apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm ha))
    rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2, h]
  · apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
    intro x hx y hy h
    apply Prod.ext h
    apply mul_left_cancel₀ (sub_ne_zero.mpr hb)
    rw [← (mem_filter.mp hx).2, ← (mem_filter.mp hy).2, h]

/-- For any two different label ratios, at most `4p` ordered double
representations share their sum and first height off the axes. This
counts the actual four coordinates in any finite field. -/
theorem equal_height_collisions {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (U V : F) (different : U ≠ 1 ∨ V ≠ 1) :
    (univ.filter (fun z : (F × F) × (F × F) =>
      z.1.1 ≠ 0 ∧ z.1.2 ≠ 0 ∧ z.1.1+z.1.2=z.2.1+z.2.2 ∧
      z.2.1^2=U*z.1.1^2 ∧ z.2.2^2=V*z.1.2^2)).card ≤ 4 * Fintype.card F := by
  classical
  let S := univ.filter (fun z : (F × F) × (F × F) =>
    z.1.1 ≠ 0 ∧ z.1.2 ≠ 0 ∧ z.1.1+z.1.2=z.2.1+z.2.2 ∧
    z.2.1^2=U*z.1.1^2 ∧ z.2.2^2=V*z.1.2^2)
  change S.card ≤ _
  by_cases hn : S.Nonempty
  · obtain ⟨z,hz⟩ := hn
    obtain ⟨hx,hy,_,hr,hs⟩ := (mem_filter.mp hz).2
    let a := z.2.1/z.1.1
    let b := z.2.2/z.1.2
    have ha : a^2 = U := by dsimp [a]; rw [div_pow,hr]; field_simp
    have hb : b^2 = V := by dsimp [b]; rw [div_pow,hs]; field_simp
    let T : Finset (F × F) := ({a,-a} : Finset F) ×ˢ {b,-b}
    have cover : S ⊆ T.biUnion (fun w => linePairs w.1 w.2) := by
      intro w hw
      obtain ⟨hx',hy',eq,h1,h2⟩ := (mem_filter.mp hw).2
      let c := w.2.1/w.1.1
      let d := w.2.2/w.1.2
      have hc : c^2=a^2 := by dsimp [c]; rw [ha,div_pow,h1]; field_simp
      have hd : d^2=b^2 := by dsimp [d]; rw [hb,div_pow,h2]; field_simp
      have hcw : c*w.1.1 = w.2.1 := div_mul_cancel₀ _ hx'
      have hdw : d*w.1.2 = w.2.2 := div_mul_cancel₀ _ hy'
      apply mem_biUnion.mpr
      refine ⟨(c,d), ?_, ?_⟩
      · simpa [T, sq_eq_sq_iff_eq_or_eq_neg] using And.intro hc hd
      · apply mem_image.mpr
        refine ⟨w.1,mem_filter.mpr ⟨mem_univ _,collision_line _ _ _ _ ?_⟩,?_⟩
        · simpa only [hcw,hdw] using eq
        · exact Prod.ext rfl (Prod.ext hcw hdw)
    have bound (w : F × F) (hw : w ∈ T) : (linePairs w.1 w.2).card ≤ Fintype.card F := by
      apply linePairs_card
      by_contra! bad
      obtain ⟨hu,hv⟩ := mem_product.mp hw
      have h1 : w.1^2=a^2 := by
        apply sq_eq_sq_iff_eq_or_eq_neg.mpr
        simpa using hu
      have h2 : w.2^2=b^2 := by
        apply sq_eq_sq_iff_eq_or_eq_neg.mpr
        simpa using hv
      rw [bad.1, ha, one_pow] at h1
      rw [bad.2, hb, one_pow] at h2
      exact different.elim (fun ne => ne h1.symm) (fun ne => ne h2.symm)
    have small : T.card ≤ 4 := by
      rw [show T.card = ({a,-a} : Finset F).card * ({b,-b} : Finset F).card by simp [T]]
      have pair (x : F) : ({x,-x} : Finset F).card ≤ 2 := by
        simpa using card_insert_le x ({-x} : Finset F)
      exact Nat.mul_le_mul (pair a) (pair b)
    calc
      S.card ≤ (T.biUnion (fun w => linePairs w.1 w.2)).card := card_le_card cover
      _ ≤ ∑ w ∈ T, (linePairs w.1 w.2).card := card_biUnion_le
      _ ≤ ∑ _w ∈ T, Fintype.card F := sum_le_sum bound
      _ = T.card * Fintype.card F := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ small
  · simp [not_nonempty_iff_eq_empty.mp hn]

/-- Complementing the copy digits sends all `s` copies of a non-axis pair
to the same integer sum before reducing the vertical coordinate. -/
theorem straight_carry {p s x x' c y y' : ℕ} (pair : x+x'=p) (hc : c<s) :
    (x+p*c+s*p*y)+(x'+p*(s-1-c)+s*p*y') = s*p*(y+y'+1) := by
  have slots : c+(s-1-c)+1=s := by omega
  calc
    _ = (x+x') + p*(c+(s-1-c)) + s*p*(y+y') := by ring
    _ = p*(c+(s-1-c)+1) + s*p*(y+y') := by rw [pair]; ring
    _ = _ := by rw [slots]; ring

/-- A bounded relation among reciprocal frequencies is tested by this
numerator after the denominators are cleared. -/
noncomputable def numerator {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (b : F) (c : F → F) : F[X] :=
  C b * ∏ j ∈ S, (X-C j) + ∑ j ∈ S, C (c j) * ∏ l ∈ S.erase j, (X-C l)

theorem eval_at_pole {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (b : F) (c : F → F) {a : F} (ha : a ∈ S) :
    (numerator S b c).eval a = c a * ∏ l ∈ S.erase a, (a-l) := by
  classical
  simp only [numerator, eval_add, eval_mul, eval_prod, eval_finsetSum,
    eval_sub, eval_X, eval_C]
  have zeroProd (T : Finset F) (h : a ∈ T) : ∏ j ∈ T, (a-j) = 0 :=
    prod_eq_zero h (sub_self a)
  rw [zeroProd S ha, mul_zero, zero_add, sum_eq_single a]
  · intro j hj hja
    rw [zeroProd (S.erase j) (mem_erase.mpr ⟨Ne.symm hja, ha⟩), mul_zero]
  · exact fun h => (h ha).elim

theorem nonzero_numerator {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (b : F) (c : F → F)
    (h : b ≠ 0 ∨ ∃ a ∈ S, c a ≠ 0) : numerator S b c ≠ 0 := by
  classical
  by_cases hc : ∃ a ∈ S, c a ≠ 0
  · obtain ⟨a,ha,hn⟩ := hc
    intro e
    have he := eval_at_pole S b c ha
    rw [e, eval_zero] at he
    exact (mul_ne_zero hn (prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (Ne.symm (mem_erase.mp hj).1))) he.symm
  · have hz : ∀ a ∈ S, c a = 0 := by simpa only [not_exists, not_and, not_not] using hc
    have hs : (∑ j ∈ S, C (c j) * ∏ l ∈ S.erase j, (X-C l) : F[X]) = 0 := by
      apply sum_eq_zero
      intro i hi
      simp [hz i hi]
    rw [numerator, hs, add_zero]
    exact mul_ne_zero (C_ne_zero.mpr (h.resolve_right hc))
      (prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero i)

/-- Double counting the incidences between changed endpoints and damaged
rows bounds the minimum number of required edits. -/
theorem edit_incidence {R E : Type*} (rows : Finset R) (edits : Finset E)
    (hit : R → E → Prop) [∀ r e, Decidable (hit r e)] (loss degree : ℕ)
    (need : ∀ r ∈ rows, loss ≤ (edits.filter (hit r)).card)
    (cap : ∀ e ∈ edits, (rows.filter fun r => hit r e).card ≤ degree) :
    rows.card * loss ≤ edits.card * degree := by
  calc
    _ = ∑ _r ∈ rows, loss := by simp
    _ ≤ ∑ r ∈ rows, (edits.filter (hit r)).card := sum_le_sum need
    _ = ∑ e ∈ edits, (rows.filter fun r => hit r e).card := by
      simp only [card_filter]
      exact sum_comm
    _ ≤ ∑ _e ∈ edits, degree := sum_le_sum cap
    _ = _ := by simp

/-- Reflecting a whole test set converts an unintended sum into an old
difference test at the shift given by the two targets. -/
theorem reflected_test (B S : Finset ℤ) (m n : ℤ) :
    B.filter (fun x => m-x ∈ S.image (fun z => n-z)) =
    B.filter (fun x => x-(m-n) ∈ S) := by
  ext x
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨hb,z,hz,he⟩
    exact ⟨hb, by rwa [show x-(m-n)=z by omega]⟩
  · rintro ⟨hb,hz⟩
    exact ⟨hb, x-(m-n), hz, by omega⟩

/-- Choosing a quota of reflected large endpoints gives exactly that
number of one-direction representations with the designated small set. -/
theorem exact_quota (S Y : Finset ℤ) (n : ℤ)
    (eligible : Y ⊆ S.image (fun x => n-x)) :
    (S.filter (fun x => n-x ∈ Y)).card = Y.card := by
  let f : ℤ → ℤ := fun x => n-x
  have inj : Function.Injective f := by intro x y h; dsimp [f] at h; omega
  have im : (S.filter (fun x => n-x ∈ Y)).image f = Y := by
    ext y
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨x,⟨_,hy⟩,rfl⟩
      exact hy
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (eligible hy)
      exact ⟨x,⟨hx,hy⟩,rfl⟩
  calc
    _ = ((S.filter (fun x => n-x ∈ Y)).image f).card :=
      (card_image_of_injective _ inj).symm
    _ = _ := congrArg Finset.card im

end Erdos66TruncatedRows

#print axioms Erdos66TruncatedRows.endpoint_height
#print axioms Erdos66TruncatedRows.radical_equation
#print axioms Erdos66TruncatedRows.collision_line
#print axioms Erdos66TruncatedRows.equal_height_collisions
#print axioms Erdos66TruncatedRows.straight_carry
#print axioms Erdos66TruncatedRows.eval_at_pole
#print axioms Erdos66TruncatedRows.nonzero_numerator
#print axioms Erdos66TruncatedRows.edit_incidence
#print axioms Erdos66TruncatedRows.reflected_test
#print axioms Erdos66TruncatedRows.exact_quota
