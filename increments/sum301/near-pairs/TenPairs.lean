import TermDensityDichotomy
import LocalResidue
import Actual
import ZeroCost

/-!
# Ten translations detect even sparse exceptional ranges

Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6).
The forward differences below count distinct attained values, independent
of the order of the indices. Only the left endpoint is cut off. In
particular, the pairs at a smaller scale are still counted at a larger one.
-/

namespace Sum301.TenPairs
open OMA.S_oeis_a301743 Sum301.TermDensityDichotomy
open Sum301.StuckTransfer Sum301.PrefixDensityClosure
open OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R2
open scoped Classical
noncomputable section

def H (a : ℕ → ℕ) (n : ℕ) : ℕ := (termsBelow a n).card
def A (a : ℕ → ℕ) (n : ℕ) : ℕ := (prefSet (postSeedPref a) n).card

def starts (a : ℕ → ℕ) (n d : ℕ) : Finset ℕ :=
  (termsBelow a n).filter fun x => ∃ i, a i=x+(d+1)

def pairs (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ d ∈ Finset.range 10, (starts a n d).card

theorem pairs_bound (a : ℕ → ℕ) (n : ℕ) : pairs a n ≤ 10*H a n := by
  calc
    pairs a n ≤ ∑ _d ∈ Finset.range 10, H a n :=
      Finset.sum_le_sum (fun d _ => Finset.card_filter_le _ _)
    _ = 10*H a n := by simp

theorem one_pair {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ} (hn : 0 < n) :
    0 < pairs a n := by
  have h1 : a 0=1 := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).2
  have h8 : a 3=8 := by
    have h := (actual_queue ha).1.1 3 (by decide)
    exact h
  have mem : 1 ∈ starts a n 6 :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.one_lt_pow hn.ne' (by decide)),0,h1⟩,3,h8⟩
  exact (Finset.card_pos.mpr ⟨1,mem⟩).trans_le (Finset.single_le_sum
    (f:=fun d => (starts a n d).card) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by decide : 6<10)))

theorem step {a : ℕ → ℕ} (ha : IsLexEarliest a) (j : ℕ) :
    A a (j+1) ≤ A a j + 9*(H a j+1) :=
  Sum301.ZeroCost.prefix_step (Sum301.actual_guards ha) j

def flagged (a : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range 10).biUnion (starts a n)

theorem flagged_le (a : ℕ → ℕ) (n : ℕ) :
    (flagged a n).card ≤ pairs a n := Finset.card_biUnion_le

theorem separate {a : ℕ → ℕ} {n x y : ℕ} (hx : x ∈ termsBelow a n)
    (hy : y ∈ termsBelow a n) (ok : x ∉ flagged a n) (lt : x < y) :
    x+10 < y := by
  by_contra! no
  obtain ⟨_,i,e⟩ := Finset.mem_filter.mp hy
  apply ok
  refine Finset.mem_biUnion.mpr ⟨y-x-1,Finset.mem_range.mpr (by omega),?_⟩
  exact Finset.mem_filter.mpr ⟨hx,i,by omega⟩

theorem close_eq {a : ℕ → ℕ} {n x y : ℕ} (hx : x ∈ termsBelow a n)
    (hy : y ∈ termsBelow a n) (ax : x ∉ flagged a n) (ay : y ∉ flagged a n)
    (lx : x ≤ y+10) (ly : y ≤ x+10) : x=y := by
  rcases lt_trichotomy x y with l|e|g
  · exact (ly.not_gt (separate hx hy ax l)).elim
  · exact e
  · exact (lx.not_gt (separate hy hx ay g)).elim

/-- At least three digits, outside the seed and with no neighbour to
its right at distance 1 through 10. -/
def kept (a : ℕ → ℕ) (j n : ℕ) : Finset ℕ :=
  termsBelow a (j+2) \ (Finset.range 100 ∪ (Finset.range 12).image a ∪ flagged a n)

def clean (a : ℕ → ℕ) (j n : ℕ) : Finset ℕ :=
  (kept a j n).filter (fun x => x/10 ∉ flagged a n)

theorem facts {a : ℕ → ℕ} {j n x : ℕ} (jn : j+2 ≤ n) (hx : x ∈ kept a j n) :
    100 ≤ x ∧ x < 10^(j+2) ∧ x ∈ termsBelow a n ∧ x ∉ flagged a n ∧
    postSeedPref a x := by
  obtain ⟨t,h⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨l,i,e⟩ := Finset.mem_filter.mp t
  have lo := Finset.mem_range.mp l
  have big : 100 ≤ x := by
    by_contra! small
    exact h (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr small)))
  have late : 12 ≤ i := by
    by_contra! sm
    exact h (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr sm,e⟩)))
  exact ⟨big,lo, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (lo.trans_le (Nat.pow_le_pow_right (by decide) jn)),i,e⟩,
    fun hf => h (Finset.mem_union_right _ hf), i,late,by rw [e]⟩

theorem charge {a : ℕ → ℕ} {j n : ℕ} (jn : j+2 ≤ n) :
    H a (j+2) ≤ (clean a j n).card + 112 + 2*pairs a n := by
  let V := kept a j n \ clean a j n
  have inj : Set.InjOn (fun x : ℕ => x/10) V := by
    intro x hx y hy eq
    obtain ⟨_,_,tx,nx,_⟩ := facts jn (Finset.mem_sdiff.mp hx).1
    obtain ⟨_,_,ty,ny,_⟩ := facts jn (Finset.mem_sdiff.mp hy).1
    change x/10 = y/10 at eq
    exact close_eq tx ty nx ny (by omega) (by omega)
  have sb : V.image (fun x => x/10) ⊆ flagged a n := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨yes,no⟩ := Finset.mem_sdiff.mp hx
    by_contra miss
    exact no (Finset.mem_filter.mpr ⟨yes,miss⟩)
  have h1 := Finset.card_le_card sb
  rw [Finset.card_image_of_injOn inj] at h1
  have cover : termsBelow a (j+2) ⊆ (clean a j n ∪ V) ∪
      (Finset.range 100 ∪ (Finset.range 12).image a ∪ flagged a n) := by
    intro x hx
    by_cases h : x ∈ Finset.range 100 ∪ (Finset.range 12).image a ∪ flagged a n
    · exact Finset.mem_union_right _ h
    apply Finset.mem_union_left
    by_cases c : x ∈ clean a j n
    · exact Finset.mem_union_left _ c
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hx,h⟩,c⟩)
  have c := (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))))
  rw [Finset.card_range] at c
  have q := flagged_le a n
  have e : ((Finset.range 12).image a).card ≤ 12 :=
    Finset.card_image_le.trans (Finset.card_range _).le
  unfold H
  omega

theorem columns {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {j n x : ℕ} (jn : j+2 ≤ n) (hx : x ∈ clean a j n) :
    x/100 ∈ prefSet (postSeedPref a) j ∧
    ((x/10)%10 ≠ 0 → x/100 ∈ termsBelow a j) ∧
    (x%10 ≠ 0 → x/10 ∈ termsBelow a n) := by
  obtain ⟨big,small,mem,_,pre⟩ := facts jn (Finset.mem_filter.mp hx).1
  have lt : x/100 < 10^j := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 100)).mpr
    rw [pow_add] at small
    exact small
  have child (z : ℕ) (hz : 10 ≤ z) (p : postSeedPref a z) (nz : z%10 ≠ 0) :
      ∃ i, a i = z/10 := by
    apply guarded_nz_ext_implies_mem_range ha (by omega : 0 < z/10)
      (by omega : 1 ≤ z%10) (by omega)
    rwa [Nat.add_comm,Nat.mod_add_div]
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,trunc (pref_closed a) pre 2⟩,?_,?_⟩
  · intro nz
    have h := child (x/10) (by omega) (pref_closed a x pre) nz
    rw [Nat.div_div_eq_div_mul] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,h⟩
  · intro nz
    have h := Finset.mem_range.mp (Finset.mem_filter.mp mem).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),child x (by omega) pre nz⟩

/-- In one hundred, at most one surviving value has nonzero units.
Its parent would otherwise have another unflagged parent within nine.
The five extra labels are for separated multiples of ten and occur
only above an attained hundred-prefix. -/
theorem six_labels {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {j n : ℕ} (jn : j+2 ≤ n) :
    (clean a j n).card ≤ A a j + 5*H a j := by
  let label := fun x : ℕ =>
    if x/100 ∈ termsBelow a j ∧ x%10=0 then (x/10)%10/2+1 else 0
  let f := fun x : ℕ => (x/100,label x)
  have inj : Set.InjOn f (clean a j n) := by
    intro x hx y hy eq
    obtain ⟨_,_,tx,nx,_⟩ := facts jn (Finset.mem_filter.mp hx).1
    obtain ⟨_,_,ty,ny,_⟩ := facts jn (Finset.mem_filter.mp hy).1
    obtain ⟨_,cx,px⟩ := columns ha jn hx
    obtain ⟨_,cy,py⟩ := columns ha jn hy
    have eq1 : x/100=y/100 := congrArg Prod.fst eq
    have eq2 : label x=label y := congrArg Prod.snd eq
    unfold label at eq2
    rw [eq1] at eq2 cx
    by_cases hit : y/100 ∈ termsBelow a j
    · simp only [hit,true_and] at eq2
      by_cases lx : x%10=0
      · rw [if_pos lx] at eq2
        by_cases ly : y%10=0
        · rw [if_pos ly] at eq2
          exact close_eq tx ty nx ny (by omega) (by omega)
        rw [if_neg ly] at eq2
        omega
      rw [if_neg lx] at eq2
      have ly : y%10 ≠ 0 := by
        intro e
        rw [if_pos e] at eq2
        omega
      have ax := (Finset.mem_filter.mp hx).2
      have ay := (Finset.mem_filter.mp hy).2
      have same := close_eq (px lx) (py ly) ax ay (by omega) (by omega)
      exact close_eq tx ty nx ny (by omega) (by omega)
    · have a1 : (x/10)%10=0 := by by_contra h;exact hit (cx h)
      have a2 : (y/10)%10=0 := by by_contra h;exact hit (cy h)
      exact close_eq tx ty nx ny (by omega) (by omega)
  have sub : (clean a j n).image f ⊆
      (prefSet (postSeedPref a) j ×ˢ {0}) ∪ (termsBelow a j ×ˢ Finset.Icc 1 5) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    by_cases h : x/100 ∈ termsBelow a j ∧ x%10=0
    · apply Finset.mem_union_right
      refine Finset.mem_product.mpr ⟨h.1,?_⟩
      change label x ∈ Finset.Icc 1 5
      rw [show label x = (x/10)%10/2+1 by unfold label; rw [if_pos h]]
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    apply Finset.mem_union_left
    exact Finset.mem_product.mpr ⟨(columns ha jn hx).1,
      Finset.mem_singleton.mpr (show label x=0 by unfold label;rw [if_neg h])⟩
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injOn inj,Finset.card_product,Finset.card_singleton,
    mul_one,Finset.card_product,Nat.card_Icc] at h
  change (clean a j n).card ≤ (prefSet (postSeedPref a) j).card + 5*(termsBelow a j).card
  rw [Nat.mul_comm 5]
  exact h

theorem two_steps {a : ℕ → ℕ} (ha : IsLexEarliest a) {j n : ℕ} (jn : j+2 ≤ n) :
    H a (j+2) ≤ A a j + 5*H a j + 112 + 2*pairs a n :=
  (charge jn).trans (Nat.add_le_add_right (Nat.add_le_add_right (six_labels ha jn) _) _)

end
end Sum301.TenPairs
