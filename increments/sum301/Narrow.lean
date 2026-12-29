import WordsResidues

/-!
# Failed descent in every terminal class
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
The distinction between a failed deletion and a least representative
uses the public A303462 descent comparison of Liuning Peng with Codex:
https://github.com/Magicalliuning/math-research-supplements/blob/3089333880abb3ed4954e238f787849bb808a7ff/increments/erase303/Average.lean
Here we preserve the actual terminal digits and exact decimal length,
and transfer to every intermediate family of A301743.
-/

namespace Sum301
open OMA.S_oeis_a301743
open scoped Classical

/-- Failure to find any strictly smaller representative keeping all but
the first decimal position, even when the first digit may change. -/
def StuckAt (P : ℕ → Prop) (d x : ℕ) : Prop :=
  P x ∧ 10^d ≤ x ∧ x < 10^(d+1) ∧
    ∀ y < x, y % 10^d = x % 10^d → ¬ P y

def Stuck (P : ℕ → Prop) (x : ℕ) := ∃ d, StuckAt P d x

theorem stuck_loss {P : ℕ → Prop} {d x : ℕ} (h : StuckAt P d x) : Loss P x := by
  obtain ⟨hp,lo,hi,none⟩ := h
  exact ⟨hp,d,hi,none _ ((Nat.mod_lt _ (by positivity)).trans_le lo) (Nat.mod_mod _ _)⟩

/-- The replacement has exactly the original width and terminal d digits. -/
theorem minimize_loss {P : ℕ → Prop} {x : ℕ} (h : Loss P x) :
    ∃ d y, StuckAt P d y ∧ y ≤ x ∧ x < 10^(d+1) ∧ y % 10^d = x % 10^d := by
  obtain ⟨hp,d,hi,hn⟩ := h
  have ex : ∃ v, P v ∧ v % 10^d = x % 10^d := ⟨x,hp,rfl⟩
  let y := Nat.find ex
  have hey : P y ∧ y % 10^d = x % 10^d := Nat.find_spec ex
  have le : y ≤ x := Nat.find_min' ex ⟨hp,rfl⟩
  have lo : 10^d ≤ y := by
    by_contra! lt
    exact hn (((Nat.mod_eq_of_lt lt).symm.trans hey.2) ▸ hey.1)
  refine ⟨d,y,⟨hey.1,lo,le.trans_lt hi,?_⟩,le,hi,hey.2⟩
  exact fun z hlt hz hP => Nat.find_min ex hlt ⟨hP,hz.trans hey.2⟩

/-- This estimate works even for non-power cutoffs. There are nine
possible first digits, and the replacement retains the width. -/
theorem count_stuck (P : ℕ → Prop) (X : ℕ) :
    (below (Loss P) X).card ≤ 9*(below (Stuck P) X).card := by
  let U := Finset.Ico 1 10 ×ˢ below (Stuck P) X
  let restore := fun z : ℕ × ℕ => z.2 % 10^(Nat.log 10 z.2) + 10^(Nat.log 10 z.2)*z.1
  have sub : below (Loss P) X ⊆ U.image restore := by
    intro x hx
    obtain ⟨hs,h⟩ := Finset.mem_filter.mp hx
    obtain ⟨d,y,sy,le,hi,he⟩ := minimize_loss h
    have pow : 0 < 10^d := by positivity
    have log : Nat.log 10 y = d :=
      (Nat.log_eq_iff (.inr ⟨by decide,(pow.trans_le sy.2.1).ne'⟩)).mpr ⟨sy.2.1,sy.2.2.1⟩
    have lo : 1 ≤ x/10^d := (Nat.le_div_iff_mul_le pow).mpr (by
      rw [one_mul];exact sy.2.1.trans le)
    have high : x/10^d < 10 := (Nat.div_lt_iff_lt_mul pow).mpr (by
      rw [←pow_succ'];exact hi)
    refine Finset.mem_image.mpr ⟨(x/10^d,y),Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨lo,high⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (le.trans_lt (Finset.mem_range.mp hs)),d,sy⟩⟩,?_⟩
    change y % 10^(Nat.log 10 y)+10^(Nat.log 10 y)*(x/10^d)=x
    rw [log,he,Nat.mod_add_div]
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  unfold U
  rw [Finset.card_product,Nat.card_Ico]

theorem loss_iff_stuck_growth (P : ℕ → Prop) :
    FullGrowth (Loss P) ↔ FullGrowth (Stuck P) := by
  constructor
  · apply growth_transfer 9
    intro b hb k hk S hs
    refine ⟨below (Loss P) (b^k),fun _ hx h => Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hx,h⟩,?_⟩
    have sub : below (Stuck P) (b^k) ⊆ S := by
      intro y hy
      obtain ⟨hh,h⟩ := Finset.mem_filter.mp hy
      exact hs y (Finset.mem_range.mp hh) h
    have h9 : 9 ≤ 9*b*k := (Nat.le_mul_of_pos_right _ (by omega : 0<b)).trans
      (Nat.le_mul_of_pos_right _ hk)
    exact (count_stuck P _).trans (Nat.mul_le_mul h9
      ((Finset.card_le_card sub).trans (Nat.le_succ _)))
  · intro g b hb
    obtain ⟨j,hj⟩ := g b hb
    refine ⟨j,fun S hs => hj S ?_⟩
    rintro x hx ⟨d,h⟩
    exact hs x hx (stuck_loss h)

/-- The full conjecture, with only a growth gap for minimum representatives. -/
theorem stuck_growth_test {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {P : ℕ → Prop} (between : Between a P) :
    (Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m, 0 < m → ∃ i, a i = m) ↔
    FullGrowth P ∧ ¬ FullGrowth (Stuck P) := by
  rw [permutation_test ha between,loss_iff_stuck_growth]

/-- A missing value forces arbitrarily wide minimum representatives
in every terminal class, even when a one-digit change would suffice. -/
theorem stuck_everywhere {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {P : ℕ → Prop} (between : Between a P) (words : Disjunctive a)
    {m : ℕ} (hm : 0 < m) (miss : ¬ ∃ i, a i = m)
    (k r D : ℕ) (hr : r < 10^k) :
    ∃ d ≥ D, ∃ y, StuckAt P d y ∧ y%10^k = r := by
  obtain ⟨x,large,hx,he⟩ := failure_everywhere ha between words hm miss k r (10^(k+D)) hr
  obtain ⟨d,y,hy,_,upper,hmod⟩ := minimize_loss hx
  have big : k+D ≤ d := by
    by_contra! h
    exact upper.not_ge ((Nat.pow_le_pow_right (by decide : 0<10) h).trans large)
  refine ⟨d,by omega,y,hy,?_⟩
  have dv := Nat.pow_dvd_pow 10 (show k ≤ d by omega)
  rw [←Nat.mod_mod_of_dvd y dv,hmod,Nat.mod_mod_of_dvd x dv,he]

/-- Exact local descent criterion. The replacement may change the
leading digit without deleting it. Only one terminal class is tested. -/
theorem descent_test {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {P : ℕ → Prop} (between : Between a P) :
    (Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m, 0 < m → ∃ i, a i = m) ↔
      Disjunctive a ∧ ∃ k r D : ℕ, r < 10^k ∧ ∀ d ≥ D, ∀ x,
        P x → 10^d ≤ x → x < 10^(d+1) → x%10^k = r →
        ∃ y < x, P y ∧ y%10^d = x%10^d := by
  constructor
  · intro h
    obtain ⟨words,k,r,N,hr,clean⟩ := (word_test ha between).mp h
    refine ⟨words,k,r,N,hr,?_⟩
    intro d hd x hx lo hi he
    have hn : N ≤ x := hd.trans ((Nat.lt_pow_self (by decide : 1 < 10)).le.trans lo)
    refine ⟨x%10^d,(Nat.mod_lt _ (by positivity)).trans_le lo,?_,Nat.mod_mod _ _⟩
    by_contra bad
    exact clean x hn he ⟨hx,d,hi,bad⟩
  · rintro ⟨words,k,r,D,hr,down⟩
    have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
    refine ⟨hv.2.1,hv.1,?_⟩
    intro m hm
    by_contra miss
    obtain ⟨d,hd,x,⟨hx,lo,hi,st⟩,he⟩ := stuck_everywhere ha between words hm miss k r D hr
    obtain ⟨y,hy,hyP,e⟩ := down d hd x hx lo hi he
    exact st y hy e hyP

end Sum301
