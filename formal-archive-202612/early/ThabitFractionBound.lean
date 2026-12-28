import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! A small integer outside a proper root group, found by counting reduced fractions. -/
namespace ThabitFractionBound
open Finset

private def box (b : ℕ) := Icc 1 b ×ˢ Icc 1 b
private def reduced (b : ℕ) := (box b).filter fun z => z.1.Coprime z.2
private def multBox (b d : ℕ) := (box (b/d)).image (fun z => (d*z.1,d*z.2))

private theorem box_card (b : ℕ) : (box b).card = b^2 := by simp [box,pow_two]

private theorem telescope (b k : ℕ) (hk : 0<k) :
    b^2/(k+1) + (b/(k+1))^2 ≤ b^2/k := by
  apply (Nat.le_div_iff_mul_le hk).mpr
  apply Nat.le_of_mul_le_mul_right (c := k+1) _ (by omega)
  have ht := Nat.div_mul_le_self b (k+1)
  have hx := (Nat.mul_le_mul_left (b/(k+1)) (show k ≤ k+1 by omega)).trans ht
  have h1 := Nat.mul_le_mul_right k (Nat.div_mul_le_self (b^2) (k+1))
  have h2 := Nat.mul_le_mul hx ht
  nlinarith only [h1,h2]

private theorem sum_tail (b m : ℕ) :
    (∑ i ∈ range m, (b/(i+3))^2) + b^2/(m+2) ≤ b^2/2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have ht := telescope b (m+2) (by omega)
    change b^2/(m+3)+(b/(m+3))^2 ≤ _ at ht
    change _ + b^2/(m+3) ≤ _
    omega

/-- At least a quarter of the ordered pairs in the positive square are coprime. -/
private theorem quarter (b : ℕ) (hb : 2≤b) : b^2 ≤ 4*(reduced b).card := by
  have incl : box b \ reduced b ⊆ (range (b-1)).biUnion (fun i => multBox b (i+2)) := by
    rintro ⟨x,y⟩ hz
    obtain ⟨hxy,hbad⟩ := mem_sdiff.mp hz
    obtain ⟨⟨hx,hxb⟩,⟨hy,hyb⟩⟩ := (show (1 ≤ x ∧ x ≤ b) ∧ 1 ≤ y ∧ y ≤ b by simpa [box] using hxy)
    let d := x.gcd y
    have hd0 : 0 < d := Nat.gcd_pos_of_pos_left y hx
    have hd : 2 ≤ d := by
      by_contra! h
      exact hbad (mem_filter.mpr ⟨hxy,show d=1 by omega⟩)
    have dx : d ∣ x := Nat.gcd_dvd_left ..
    have dy : d ∣ y := Nat.gcd_dvd_right ..
    have small := Nat.le_of_dvd hx dx
    apply mem_biUnion.mpr
    refine ⟨d-2, mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel hd]
    apply mem_image.mpr
    refine ⟨(x/d,y/d),?_,?_⟩
    · simp only [box,mem_product,mem_Icc]
      exact ⟨⟨Nat.div_pos small hd0,Nat.div_le_div_right hxb⟩,
        Nat.div_pos (Nat.le_of_dvd hy dy) hd0,Nat.div_le_div_right hyb⟩
    · exact Prod.ext (Nat.mul_div_cancel' dx) (Nat.mul_div_cancel' dy)
  have bound : (box b \ reduced b).card ≤ ∑ i ∈ range (b-1), (b/(i+2))^2 := by
    apply (card_le_card incl).trans
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro i _
    exact (card_image_le).trans (le_of_eq (box_card _))
  have hsum := sum_tail b (b-2)
  rw [show b-1=b-2+1 by omega,sum_range_succ'] at bound
  have t : 4*(b/2)^2 ≤ b^2 := by have := Nat.pow_le_pow_left (Nat.div_mul_le_self b 2) 2; nlinarith only [this]
  have part := card_sdiff_add_card_eq_card (filter_subset (fun z : ℕ×ℕ => z.1.Coprime z.2) (box b))
  change (box b \ reduced b).card + (reduced b).card = (box b).card at part
  rw [box_card] at part
  change (box b \ reduced b).card ≤ (∑ i ∈ range (b-2), (b/(i+3))^2) + (b/2)^2 at bound
  have tail : (∑ i ∈ range (b-2), (b/(i+3))^2) ≤ b^2/2 := (Nat.le_add_right ..).trans hsum
  omega

private theorem reduced_eq {a b c d : ℕ} (ha : 0<a) (h₁ : a.Coprime b)
    (h₂ : c.Coprime d) (h : a*d=c*b) : (a,b)=(c,d) := by
  have hac : a ∣ c := h₁.dvd_of_dvd_mul_right (h ▸ dvd_mul_right a d)
  have hca : c ∣ a := h₂.dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_right c b)
  obtain rfl := Nat.dvd_antisymm hac hca
  exact Prod.ext rfl ((Nat.eq_of_mul_eq_mul_left ha h).symm)

/-- If `B²` is below the prime modulus, distinct reduced fractions with both
coordinates in `[1,B]` remain distinct modulo that prime. If `B² > 4k`, some
integer in `[2,B]` therefore has `k`-th power different from one. -/
theorem exists_small_base {r k B : ℕ} (hr : r.Prime) (hk : 0<k) (hb : 2 ≤ B)
    (hsmall : B^2 < r) (hcount : 4*k < B^2) :
    ∃ a, 2 ≤ a ∧ a ≤ B ∧ (a:ZMod r)^k ≠ 1 := by
  classical
  let _ : Fact r.Prime := ⟨hr⟩
  by_contra! hall
  have hB : B < r := by nlinarith
  have nz {x : ℕ} (hx : 0 < x) (hu : x ≤ B) : (x:ZMod r) ≠ 0 := by
    intro hz
    exact (not_le_of_gt (hu.trans_lt hB)) (Nat.le_of_dvd hx ((ZMod.natCast_eq_zero_iff ..).mp hz))
  have one {x : ℕ} (hx : 0 < x) (hu : x ≤ B) : (x:ZMod r)^k = 1 := by
    by_cases h : x = 1
    · simp [h]
    · exact hall x (by omega) hu
  have coords (z : ↥(reduced B)) : (1 ≤ z.val.1 ∧ z.val.1 ≤ B) ∧
      (1 ≤ z.val.2 ∧ z.val.2 ≤ B) ∧ z.val.1.Coprime z.val.2 := by
    have hz := mem_filter.mp z.property
    exact ⟨(mem_Icc.mp (mem_product.mp hz.1).1), (mem_Icc.mp (mem_product.mp hz.1).2),hz.2⟩
  let roots := Polynomial.nthRootsFinset k (1:ZMod r)
  let f (z : ↥(reduced B)) : ↥roots := ⟨(z.val.1:ZMod r)/(z.val.2:ZMod r), by
    obtain ⟨a,b,_⟩ := coords z
    exact (Polynomial.mem_nthRootsFinset hk _).mpr (by rw [div_pow,one a.1 a.2,one b.1 b.2,div_one])⟩
  have inj : Function.Injective f := by
    intro u v he
    obtain ⟨a,b,e⟩ := coords u
    obtain ⟨c,d,g⟩ := coords v
    have eq : (u.val.1:ZMod r)/(u.val.2:ZMod r) = (v.val.1:ZMod r)/(v.val.2:ZMod r) := congrArg Subtype.val he
    have h := (div_eq_div_iff (nz b.1 b.2) (nz d.1 d.2)).mp eq
    have uncast (x y : ℕ) (hx : x ≤ B) (hy : y ≤ B) : x*y < r := by
      exact (Nat.mul_le_mul hx hy).trans_lt (by simpa only [pow_two] using hsmall)
    have heq : u.val.1*v.val.2 = v.val.1*u.val.2 := by
      have h' : ((u.val.1*v.val.2 : ℕ):ZMod r) = ((v.val.1*u.val.2:ℕ):ZMod r) := by simpa only [Nat.cast_mul] using h
      have h'' := congrArg ZMod.val h'
      simpa only [ZMod.val_natCast_of_lt (uncast _ _ a.2 d.2),ZMod.val_natCast_of_lt (uncast _ _ c.2 b.2)] using h''
    exact Subtype.ext (reduced_eq a.1 e g heq)
  have low : (reduced B).card ≤ roots.card := by simpa using Fintype.card_le_of_injective f inj
  have high : roots.card ≤ k := by
    dsimp only [roots]; rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have := quarter B hb
  omega

#print axioms exists_small_base
end ThabitFractionBound
