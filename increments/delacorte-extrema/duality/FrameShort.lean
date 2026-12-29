import PrimeLists
import Profiles
noncomputable section
namespace DelacorteSparse
open Finset
open scoped Classical
open DelacorteRadialBound
variable {n : ℕ}

def index (q : Label n ≃ Cell n) (i : Label n) := finProdFinEquiv (q i)
def ordered (q : Label n ≃ Cell n) :=
  ∀ i j, i < j → Paired.Profile i j → index q i < index q j

theorem order_in_family (hn : 3 ≤ n) (ok : (Label n ≃ Cell n) → Prop)
    (closed : ∀ q, ok q → ∀ i j, Paired.Profile i j → ok ((Equiv.swap i j).trans q))
    (q : Label n ≃ Cell n) (oq : ok q) :
    ∃ r, ok r ∧ ordered r ∧ siteScore r = siteScore q := by
  let s := univ.filter (fun r => ok r ∧ siteScore r = siteScore q)
  obtain ⟨r,hr,least⟩ := exists_min_image s (fun r => toLex (index r))
    ⟨q,mem_filter.mpr ⟨mem_univ _,oq,rfl⟩⟩
  obtain ⟨or',er⟩ := (mem_filter.mp hr).2
  refine ⟨r,or',?_,er⟩
  intro i j ij eq
  have ne : index r i ≠ index r j :=
    finProdFinEquiv.injective.ne (r.injective.ne ij.ne)
  refine lt_of_le_of_ne ?_ ne
  let a := (Equiv.swap i j).trans r
  have ha : a ∈ s := mem_filter.mpr ⟨mem_univ _,closed r or' i j eq,(replace_equal hn eq r).trans er⟩
  have l := least a ha
  have same (k : Label n) (ki : k < i) : index r k = index a k := by
    simp only [index,a,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ki.ne (ki.trans ij).ne]
  have b := Pi.apply_le_of_toLex l same
  simpa only [index,a,Equiv.trans_apply,Equiv.swap_apply_left] using b

theorem sole {k : Label n}
    (h : ∀ a, Paired.Profile k a → a = k) {i j : Label n} (p : Paired.Profile i j) :
    Equiv.swap i j k = k := by
  by_cases a : k = i
  · subst i; rw [Equiv.swap_apply_left,h _ p]
  by_cases b : k = j
  · subst j; rw [Equiv.swap_apply_right,h _ (fun d t u => (p d t u).symm)]
  exact Equiv.swap_apply_of_ne_of_ne a b

theorem fixed_markers {i j : Label 9} (p : Paired.Profile i j) :
    Equiv.swap i j 59 = 59 ∧ Equiv.swap i j 71 = 71 ∧ Equiv.swap i j 79 = 79 := by
  refine ⟨sole ?_ p,sole ?_ p,sole ?_ p⟩
  · intro l h
    exact (by decide +kernel : ∀ v : Label 9, 30 ∣ Paired.num v → 20 ∣ Paired.num v → v = 59)
      l ((h 30 (by decide) (by decide)).mp (by decide)) ((h 20 (by decide) (by decide)).mp (by decide))
  · intro l h
    exact (by decide +kernel : ∀ v : Label 9, 36 ∣ Paired.num v → 24 ∣ Paired.num v → v = 71)
      l ((h 36 (by decide) (by decide)).mp (by decide)) ((h 24 (by decide) (by decide)).mp (by decide))
  · intro l h
    exact (by decide +kernel : ∀ v : Label 9, 40 ∣ Paired.num v → 16 ∣ Paired.num v → v = 79)
      l ((h 40 (by decide) (by decide)).mp (by decide)) ((h 16 (by decide) (by decide)).mp (by decide))

theorem stable (q : Label 9 ≃ Cell 9) (h : Nine.remaining q)
    (i j : Label 9) (p : Paired.Profile i j) :
    Nine.remaining ((Equiv.swap i j).trans q) := by
  obtain ⟨a,b,c⟩ := fixed_markers p
  simpa only [Nine.remaining,Equiv.trans_apply,a,b,c] using h

def thinner (x : Core 9 → Cells 9) : Prop :=
  frame x ∧
    finProdFinEquiv (x ⟨26,by decide⟩) < finProdFinEquiv (x ⟨80,by decide⟩) ∧
    finProdFinEquiv (x ⟨31,by decide⟩) < finProdFinEquiv (x ⟨63,by decide⟩) ∧
    ∃ j : Holes x, finProdFinEquiv j.val < finProdFinEquiv (x ⟨48,by decide⟩)

theorem cut_by_order (q : Label 9 ≃ Cell 9) (ok : Nine.remaining q) (ord : ordered q) :
    thinner (restrict q) := by
  have p26 : Paired.Profile (26 : Label 9) 80 := by
    intro d _ h
    exact (by decide +kernel : ∀ r : Fin 41, r.val ∣ 27 ↔ r.val ∣ 81) ⟨d,by change d ≤ 40 at h;omega⟩
  have p31 : Paired.Profile (31 : Label 9) 63 := by
    intro d _ h
    exact (by decide +kernel : ∀ r : Fin 41, r.val ∣ 32 ↔ r.val ∣ 64) ⟨d,by change d ≤ 40 at h;omega⟩
  have p6 : Paired.Profile (6 : Label 9) 48 := by
    intro d _ h
    exact (by decide +kernel : ∀ r : Fin 41, r.val ∣ 7 ↔ r.val ∣ 49) ⟨d,by change d ≤ 40 at h;omega⟩

  have rest : ¬ composite (6 : Label 9) := by decide
  exact ⟨ok,ord _ _ (by decide) p26,ord _ _ (by decide) p31,
    ⟨q 6,(free_at q 6).mp rest⟩,ord _ _ (by decide) p6⟩

/-- The prime 7 can trade with composite 49. A candidate composite
    injection needs at least one earlier hole, but an optimizing completion
    need not keep 7 at any prescribed hole. -/
theorem ordered_nine :
    OMA.S_oeis_a261177.a 9 ≤ 298864 ↔
      ∀ x : Core 9 → Cells 9, Function.Injective x → thinner x → HasPrices 298864 x := by
  rw [Nine.five]
  have eq : (∀ q : Nine.Layout, Nine.remaining q → siteScore q ≤ 298864) ↔
      ∀ q : Nine.Layout, thinner (restrict q) → siteScore q ≤ 298864 := by
    constructor
    · exact fun h q s => h q s.1
    intro h q ok
    obtain ⟨r,hr,ord,same⟩ := order_in_family (by decide : 3 ≤ 9) Nine.remaining stable q ok
    rw [← same]
    exact h r (cut_by_order r hr ord)
  refine eq.trans ((restricted thinner 298864).trans ?_)
  exact forall_congr' fun _ => forall_congr' fun inj => forall_congr' fun _ => has_prices inj 298864

end DelacorteSparse
#check DelacorteSparse.ordered_nine
#print axioms DelacorteSparse.order_in_family
#print axioms DelacorteSparse.fixed_markers
#print axioms DelacorteSparse.cut_by_order
#print axioms DelacorteSparse.ordered_nine
