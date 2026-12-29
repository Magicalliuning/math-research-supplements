import ShortPrice

noncomputable section
namespace DelacorteSparse
open Finset
open scoped Classical
variable {n : ℕ}

/-- 1 and primes exceeding half the number of cells have zero profit. -/
def live (i : Rest n) : Prop := 1 < i.val.val+1 ∧ i.val.val+1 ≤ n*n/2
instance liveDec (i : Rest n) : Decidable (live i) := by unfold live; infer_instance

theorem harmless (x : Core n → Cells n) : FreeZeros live (profit x) := by
  intro i hi j
  apply sum_eq_zero
  intro k _
  have ne : i.val ≠ k.val := fun h => i.property (h.symm ▸ k.property)
  have g : W i.val k.val = 1 := by
    rcases not_not.mp i.property with one|prime
    · simp [W,one]
    have bd := Paired.gcdL_le ne
    have h := (prime.eq_one_or_self_of_dvd _ (Paired.gcdL_left i.val k.val)).resolve_right
      (by intro eq; exact hi ⟨prime.one_lt,eq ▸ bd⟩)
    change (Paired.gcdL i.val k.val : ℤ) = 1
    rw [h]; rfl
  rw [g,sub_self,zero_mul]

abbrev Live (n : ℕ) := {i : Rest n // live i}

theorem top_available {x : Core n → Cells n} (inj : Function.Injective x) :
    ∃ S, Top (activeW live (profit x)) S := by
  obtain ⟨e⟩ := holes_equiv x inj
  apply exists_top
  exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
    (Fintype.card_congr e).le

theorem shortlist {x : Core n → Cells n} (inj : Function.Injective x) (T : ℕ)
    {S : Live n → Finset (Holes x)} (top : Top (activeW live (profit x)) S) :
    ¬Obstruction T x ↔ ShortCover (activeW live (profit x)) S (budget (fixedPart x) T) := by
  obtain ⟨e⟩ := holes_equiv x inj
  rw [← shorter _ _ e (harmless x) top, recover inj,not_exists]
  apply forall_congr'
  intro f
  rw [not_le,cutoff]

def HasPrices (T : ℕ) (x : Core n → Cells n) :=
  ∃ S : Live n → Finset (Holes x), Top (activeW live (profit x)) S ∧
    ShortCover (activeW live (profit x)) S (budget (fixedPart x) T)

theorem has_prices {x : Core n → Cells n} (inj : Function.Injective x) (T : ℕ) :
    ¬Obstruction T x ↔ HasPrices T x := by
  constructor
  · intro h
    obtain ⟨S,top⟩ := top_available inj
    exact ⟨S,top,(shortlist inj T top).mp h⟩
  rintro ⟨_,top,cover⟩
  exact (shortlist inj T top).mpr cover

theorem short_grid (n T : ℕ) :
    OMA.S_oeis_a261177.a n ≤ T ↔
    ∀ x : Core n → Cells n, Function.Injective x → Canonical x → HasPrices T x := by
  rw [sparse_grid]
  exact forall_congr' fun _ => forall_congr' fun inj => forall_congr' fun _ => has_prices inj T

theorem short_nine :
    OMA.S_oeis_a261177.a 9 ≤ 298864 ↔
    ∀ x : Core 9 → Cells 9, Function.Injective x → frame x → HasPrices 298864 x := by
  refine DelacorteRadialBound.Nine.five.trans ((restricted frame 298864).trans ?_)
  exact forall_congr' fun _ => forall_congr' fun inj => forall_congr' fun _ => has_prices inj 298864

theorem live_sizes : Fintype.card (Live 8) = 11 ∧ Fintype.card (Live 9) = 12 ∧
    Fintype.card (Live 10) = 15 ∧ Fintype.card (Live 11) = 17 ∧
    Fintype.card (Live 12) = 20 ∧ Fintype.card (Live 13) = 23 := by decide +kernel

end DelacorteSparse
#check DelacorteSparse.short_nine
#print axioms DelacorteSparse.harmless
#print axioms DelacorteSparse.shortlist
#print axioms DelacorteSparse.short_grid
#print axioms DelacorteSparse.short_nine
#print axioms DelacorteSparse.live_sizes
