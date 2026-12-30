import Compatible
noncomputable section
namespace PrimeExchange
open Finset DelacorteSparse DelacorteRadialBound
open scoped Classical
variable {n : ℕ}

theorem trimmed_maximum (C : (Core n → Cells n) → Prop)
    (closed : Closed (fun q => C (restrict q))) (r : Board n)
    (ok : C (restrict r)) (best : ∀ b : Board n, C (restrict b) → siteScore b ≤ siteScore r)
    {S : Live n → Finset (Holes (restrict r))} (t : Top (activeW live (profit (restrict r))) S) :
    ∃ g : Live n → Holes (restrict r), Function.Injective g ∧
      (∀ i, g i ∈ screen (restrict r) S i) ∧
      2*(siteScore r : ℤ) ≤ fixedPart (restrict r) +
        2 * ∑ i, activeW live (profit (restrict r)) i (g i) := by
  obtain ⟨g,ig,m⟩ := improve t (fun i => matched r i.val)
    ((matched r).injective.comp Subtype.val_injective)
  have le : 2*(siteScore r : ℤ) ≤ fixedPart (restrict r) +
      2 * ∑ i, activeW live (profit (restrict r)) i (g i) := by
    rw [decomposition,partial_sum live (profit (restrict r)) (matched r) (harmless _)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (sum_le_sum (fun i _ => (m i).2.2)) (by norm_num)) _
  have inj : Function.Injective (restrict r) := r.injective.comp Subtype.val_injective
  obtain ⟨q,hq,hit,theScore⟩ := realize _ inj g ig
  have qr : siteScore r ≤ siteScore q := by
    by_contra! z
    exact (lt_irrefl _ ((theScore (siteScore q)).mpr (by omega)))
  have top (b : Board n) (h : C (restrict b)) := (best b h).trans qr
  exact ⟨g,ig,passes C closed _ q hq ok top S g hit (fun i => (m i).1),le⟩

theorem screened (C : (Core n → Cells n) → Prop)
    (closed : Closed (fun q => C (restrict q))) (T : ℕ) :
    (∀ b : Board n, C (restrict b) → siteScore b ≤ T) ↔
    ∀ x : Core n → Cells n, Function.Injective x → C x →
      ScreenPrices T x ∨ Overtaken x := by
  constructor
  · intro h x hx c
    exact .inl (keep_cover ((has_prices hx T).mp ((restricted C T).mp h x hx c)))
  intro test b hb
  obtain ⟨r,hr,_,le,top⟩ := best_in_family (fun q => C (restrict q)) closed b hb
  have inj : Function.Injective (restrict r) := r.injective.comp Subtype.val_injective
  rcases test (restrict r) inj hr with ⟨S,t,price⟩|bad
  · obtain ⟨g,ig,inner,lb⟩ := trimmed_maximum C closed r hr top t
    have u := short_pay _ price g ig inner
    have lim := (cutoff _ _ T).mpr u
    omega
  obtain ⟨s,i,j,p,hs,lt,beat⟩ := overtake bad
  have cs : C (restrict s) := by rw [hs];exact hr
  exact False.elim ((beat r rfl).not_ge (top _ (closed s cs i j lt p)))

theorem screened_nine :
    OMA.S_oeis_a261177.a 9 ≤ 298864 ↔
    ∀ x : Core 9 → Cells 9, Function.Injective x → landmark x →
      ScreenPrices 298864 x ∨ Overtaken x :=
  Nine.three.trans (screened landmark Nine.closed_corner _)

theorem screened_all (n T : ℕ) :
    OMA.S_oeis_a261177.a n ≤ T ↔
      ∀ x : Core n → Cells n, Function.Injective x → ScreenPrices T x ∨ Overtaken x := by
  have e : OMA.S_oeis_a261177.a n ≤ T ↔
      ∀ b : Board n, True → siteScore b ≤ T := by
    rw [upper_iff,restricted_iff (fun _ : Board n => True) (fun _ _ _ _ _ _ => trivial) T]
    simp
  refine e.trans ((screened (fun _ => True) (fun _ _ _ _ _ _ => trivial) T).trans ?_)
  simp
end PrimeExchange
#check PrimeExchange.screened_nine
#check PrimeExchange.screened_all
#print axioms PrimeExchange.trimmed_maximum
#print axioms PrimeExchange.screened_nine
#print axioms PrimeExchange.screened_all
