import AdvanceWindow

/-! Only the advance bound in the earlier split is needed. The
positive columns are allowed to lag their ranks by arbitrary amounts. -/
namespace Tri286.Advance
open Finset Tri286.Parity OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

lemma one_count {r : ℕ → ℕ} (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0)
    {u : ℕ → ℕ} (hu : StrictMono u) (he : ∀ i, r (u i)=u i+i)
    {K : ℕ} (advance : rightBound r K) (hk : 0 < K) (x m t : ℕ)
    (ht : t+(2*(rights r x).card+4*(35*K)+1) ≤ x)
    (hm : (rights r x).card + m < t) : u m+2*m < t := by
  by_contra! h
  let g (i : ℕ) := 2*r i-i
  let b (i : ℕ) := u i+2*i
  have sub : range t ⊆ (rights r x).image g ∪ (range m).image b := by
    intro y hy
    obtain ⟨i,hiy⟩ := opposite_rows r hr y
    change g i=y at hiy
    subst y
    have hy' := mem_range.mp hy
    dsimp [g] at hy'
    rcases lt_or_ge (r i) i with hi|hi
    · have hix : i < x := by
        by_contra! hx
        have := Advance.barrier hr advance hk x i hx hi
        omega
      exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hix,hi⟩,rfl⟩)
    obtain ⟨p,rfl⟩ := (zero_lists r hr u hu he).1 i hi
    have hp : p < m := by
      by_contra! hp'
      have := hu.monotone hp'
      have := he p
      omega
    exact mem_union_right _ (mem_image.mpr ⟨p,mem_range.mpr hp,by dsimp [b,g]; rw [he]; omega⟩)
  have hcard := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [card_range,card_range] at hcard
  omega

theorem one_lower {r : ℕ → ℕ} (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0)
    {u : ℕ → ℕ} (hu : StrictMono u) (he : ∀ i, r (u i)=u i+i)
    {K : ℕ} (advance : rightBound r K) (hk : 0 < K) (j : ℕ) :
    Real.sqrt 2*j ≤ (u j:ℝ)+2*(35*K)+1 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let x := u j
    let R := (rights r x).card
    have hrj : R+j=x := (zero_lists r hr u hu he).2 j
    by_cases hx : x ≤ 3*R+4*(35*K)+1
    · have hk : 3*(j:ℝ) ≤ 2*x+4*(35*K)+1 := by exact_mod_cast (by omega : 3*j ≤ 2*x+4*(35*K)+1)
      change _ ≤ (x:ℝ)+2*(35*K)+1
      linarith [mul_le_mul_of_nonneg_right sqrt_bounds_Q.2.le (Nat.cast_nonneg (α:=ℝ) j)]
    let t := x-(2*R+4*(35*K)+1)
    let m := t-R-1
    have ht : t+(2*R+4*(35*K)+1)=x := by dsimp [t]; omega
    have hm : R+m+1=t := by dsimp [m]; omega
    have hy := one_count hr hu he advance hk x m t ht.le (show R+m<t by omega)
    have prev : Real.sqrt 2*m ≤ (u m:ℝ)+2*((35*K:ℕ):ℝ)+1 := by
      push_cast
      exact ih m (by omega)
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using contract x j (u m) m t R (35*K) hrj ht hm hy prev

theorem one_floor {r : ℕ → ℕ} (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0)
    {K : ℕ} (advance : rightBound r K) (hk : 0 < K) (j s : ℕ) (h : V (s+j) (-(j:ℤ))=0) :
    Real.sqrt 2*j ≤ (s:ℝ)+2*(35*K)+1 := by
  obtain ⟨u,hu,he⟩ := nonpositive_Q r hr
  rw [OMA.R_oeis_a286297_R1_H2_R1_H1_R1.label_cell] at h
  have hn := actual_left_injective (hr s).1 (by omega : s≤2*(s+j)) ((hr s).2.trans h.symm)
  have heq : u j=s := projection_inj_Y r hr _ _ (Or.inl (by have := he j; omega))
  rw [← heq]
  exact one_lower hr hu he advance hk j

theorem one_zero (bound : ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0) →
    ∃ K, rightBound r K) : OMA.R_oeis_a286297_R1_H2_R1_H1_R1.H1 := by
  choose r hr using fun i => actual_left_rays i 0
  obtain ⟨K,hK⟩ := bound r hr
  have ha : rightBound r (K+1) := fun i hi => (hK i hi).trans (by omega)
  refine ⟨2*((35*(K+1):ℕ):ℝ)+1,by positivity,fun j s h => ?_⟩
  have b := one_floor hr ha (by omega) j s h
  push_cast at b ⊢
  linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 4 j)]

end Tri286.Advance
