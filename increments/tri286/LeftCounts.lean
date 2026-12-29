import Parity
import Mathlib.Data.Nat.Nth

/-! Both positional discrepancies bounded implies a one-sided density
estimate, for any value. The marks on the left can be reordered. -/
namespace Tri286.Parity
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

def lefts (r : ℕ → ℕ) (n : ℕ) := (range n).filter (fun i => i ≤ r i)

/-- Compare each absolute column number with the number of earlier rays
on its side. The center belongs to the left list. -/
def ranks (r : ℕ → ℕ) (K : ℕ) : Prop := closeRank r K ∧
  ∀ i, i ≤ r i → i+(lefts r i).card ≤ r i+K ∧ r i ≤ i+(lefts r i).card+K

lemma total_count (r : ℕ → ℕ) (x : ℕ) :
    (rights r x).card + (lefts r x).card = x := by
  have h : range x \ lefts r x = rights r x := by
    ext i
    simp [lefts,rights]
    omega
  have b := card_sdiff_add_card_eq_card (show lefts r x ⊆ range x from filter_subset _ _)
  rwa [h,card_range] at b

lemma early {v : ℕ} {r : ℕ → ℕ} (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    {K : ℕ} (h : ranks r K) (x m t : ℕ)
    (ht : t+(2*(rights r x).card+4*K+1) ≤ x) (hm : (rights r x).card+m < t) :
    ∃ i < x, i ≤ r i ∧ m ≤ (lefts r i).card ∧ 2*r i-i < t := by
  let g (i : ℕ) := 2*r i-i
  let A := (lefts r x).filter (fun i => g i < t)
  have sub : range t ⊆ (rights r x).image g ∪ A.image g := by
    intro y hy
    obtain ⟨i,hiy⟩ := opposite_rows r hr y
    change g i=y at hiy
    subst y
    have hy' := mem_range.mp hy
    dsimp [g] at hy'
    rcases lt_or_ge (r i) i with hi|hi
    · have hix : i < x := by
        by_contra! hx
        have := barrier (row_inj_Y r hr) h.1 x i hx hi
        omega
      exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hix,hi⟩,rfl⟩)
    exact mem_union_right _ (mem_image.mpr
      ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hi⟩,hy'⟩,rfl⟩)
  have hc := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [card_range] at hc
  have hn : A.Nonempty := card_pos.mp (by omega)
  let i := A.max' hn
  have hi : i ∈ A := max'_mem _ _
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
  obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
  refine ⟨i,mem_range.mp h₃,h₄,?_,h₂⟩
  have hsub : A.erase i ⊆ lefts r i := by
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have hji : j ≤ i := le_max' _ _ hj
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp (mem_filter.mp hj).1).2⟩
  have := card_le_card hsub
  rw [card_erase_of_mem hi] at this
  omega

theorem count_bound {v : ℕ} {r : ℕ → ℕ} (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    {K : ℕ} (h : ranks r K) (x : ℕ) :
    Real.sqrt 2*(lefts r x).card ≤ (x:ℝ)+3*K+1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    let L := (lefts r x).card
    let R := (rights r x).card
    let s := Real.sqrt 2
    have hrx : R+L=x := total_count r x
    change s*L ≤ _
    by_cases hx : x ≤ 3*R+4*K+1
    · have hk : 3*(L:ℝ) ≤ 2*x+4*K+1 := by exact_mod_cast (by omega : 3*L ≤ 2*x+4*K+1)
      have hs : s < 3/2 := sqrt_bounds_Q.2
      linarith [mul_le_mul_of_nonneg_right hs.le (Nat.cast_nonneg (α:=ℝ) L),
        Nat.cast_nonneg (α:=ℝ) K]
    let t := x-(2*R+4*K+1)
    let m := t-R-1
    have ht : t+(2*R+4*K+1)=x := by dsimp [t]; omega
    have hm : R+m+1=t := by dsimp [m]; omega
    obtain ⟨i,hi,hl,hc,hy⟩ := early hr h x m t ht.le (show R+m<t by omega)
    have hpos := (h.2 i hl).1
    have hs : s^2=2 := Real.sq_sqrt (by norm_num)
    have hs' : (0:ℝ) < s := Real.sqrt_pos.2 (by norm_num)
    have u : (m:ℝ)+2*x+4*K+2 = 3*L := by
      exact_mod_cast (by omega : m+2*x+4*K+2=3*L)
    have w : (i:ℝ)+2*m+x+2*K+2 ≤ 2*L := by
      exact_mod_cast (by omega : i+2*m+x+2*K+2 ≤ 2*L)
    have hml : (m:ℝ) ≤ (lefts r i).card := by exact_mod_cast hc
    have hsm := (mul_le_mul_of_nonneg_left hml hs'.le).trans (ih i hi)
    apply (mul_le_mul_iff_right₀ (show 0<2*s+3 by positivity)).mp
    linarith only [w,hsm,congrArg (fun a => (s+2)*a) u,congrArg (fun a => a*(L:ℝ)) hs,
      show 0 ≤ s*(K:ℝ) by positivity]

end Tri286.Parity
