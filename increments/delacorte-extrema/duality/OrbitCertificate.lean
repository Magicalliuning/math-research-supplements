import Original
import Five

noncomputable section
namespace DelacorteSparse
open Finset
open scoped Classical
open OMA.R_oeis_a261177_R1_H1_R1_H4_R2
open DelacorteRadialBound
variable {n : ℕ}

def restrict (q : Label n ≃ Cell n) (i : Core n) := q i.val

theorem free_at (q : Label n ≃ Cell n) (i : Fin (n*n)) :
    ¬composite i ↔ q i ∉ Set.range (restrict q) := by
  constructor
  · rintro a ⟨j,h⟩
    exact a ((q.injective h : j.val = i) ▸ j.property)
  · intro a b
    exact a ⟨⟨i,b⟩,rfl⟩

def matched (q : Label n ≃ Cell n) : Rest n ≃ Holes (restrict q) :=
  Equiv.subtypeEquiv (p:=fun i => ¬composite i)
    (q:=fun s => s ∉ Set.range (restrict q)) q (free_at q)

theorem pair_split (q : Label n ≃ Cell n) (T : ℕ) :
    T < siteScore q ↔
    2*((T:ℤ)+1) ≤ fixedPart (restrict q) + 2 * ∑ i, profit (restrict q) i (matched q i) := by
  have ds (s t : Cells n) : D s t = D t s := by unfold D;ring
  have ind (i j : Fin (n*n)) (a : ¬composite i) (b : ¬composite j) (ij : i ≠ j) :
      W i j = 1 := by
    rcases not_not.mp a with a|a
    · simp [W,a]
    rcases not_not.mp b with b|b
    · simp [W,b]
    have ne : i.val+1 ≠ j.val+1 := fun u => ij (Fin.ext (Nat.succ.inj u))
    have w : Nat.gcd (i.val+1) (j.val+1) = 1 := (Nat.coprime_primes a b).mpr ne
    simp [W,w]
  have eq := expandPairs composite W D q (fun i j => by unfold W; rw [Nat.gcd_comm])
    ds (fun s => by simp [D]) ind
  change (∑ i, ∑ j, W i j * D (q i) (q j)) =
    fixedPart (restrict q) + 2 * ∑ i, profit (restrict q) i (matched q i) at eq
  rw [as_nat,← eq]
  change T < (∑ i, ∑ j, W i j * D (q i) (q j)).toNat / 2 ↔ _
  omega

theorem extend (x : Core n → Cells n) (inj : Function.Injective x)
    (f : Rest n ≃ Holes x) : ∃ q : Label n ≃ Cell n, restrict q = x ∧
    ∀ T : ℕ, T < siteScore q ↔ 2*((T:ℤ)+1) ≤ fixedPart x + 2 * ∑ i, profit x i (f i) := by
  let a := Equiv.ofInjective x inj
  let q := (Equiv.sumCompl composite).symm.trans
    ((Equiv.sumCongr a f).trans (Equiv.sumCompl (fun s => s ∈ Set.range x)))
  have qc : restrict q = x := by
    funext i
    change q i.val = _
    rw [show i.val = Equiv.sumCompl composite (.inl i) from rfl]
    unfold q;rw [Equiv.trans_apply,Equiv.symm_apply_apply];rfl
  have qp (i : Rest n) : q i.val = (f i).val := by
    rw [show i.val = Equiv.sumCompl composite (.inr i) from rfl]
    unfold q;rw [Equiv.trans_apply,Equiv.symm_apply_apply];rfl
  refine ⟨q,qc,fun T => ?_⟩
  rw [pair_split]
  have h (i : Rest n) : profit (restrict q) i (matched q i) = profit x i (f i) := by
    change (∑ j : Core n, (W _ _ - 1) * D (q i.val) (restrict q j)) = _
    rw [qc,qp]
    rfl
  simp only [h,qc]

/-- With any placement rule on the composite labels, even an empty class,
    the LP obstruction is exactly a violation of the conditional upper bound. -/
theorem restricted (A : (Core n → Cells n) → Prop) (T : ℕ) :
    (∀ q : Label n ≃ Cell n, A (restrict q) → siteScore q ≤ T) ↔
    ∀ x : Core n → Cells n, Function.Injective x → A x → ¬Obstruction T x := by
  constructor
  · intro p x hx ax bad
    obtain ⟨f,hf⟩ := (recover hx T).mp bad
    obtain ⟨q,qc,w⟩ := extend x hx f
    exact ((w T).mpr hf).not_ge (p q (qc.symm ▸ ax))
  · intro h q a
    by_contra! big
    have hi : Function.Injective (restrict q) := q.injective.comp Subtype.val_injective
    exact h _ hi a ((recover hi T).mpr ⟨matched q,(pair_split q T).mp big⟩)

/-- An orbit rule need only represent strict improvers. It can express
    several disjoint or overlapping families of fixed composite positions. -/
theorem uniform (A : (Core n → Cells n) → Prop) (T : ℕ)
    (coverage : ∀ q : Label n ≃ Cell n, T < siteScore q →
        ∃ r : Label n ≃ Cell n, A (restrict r) ∧ siteScore q ≤ siteScore r) :
    OMA.S_oeis_a261177.a n ≤ T ↔
      ∀ x : Core n → Cells n, Function.Injective x → A x → ¬Obstruction T x := by
  rw [← restricted]
  constructor
  · intro h q _
    let σ := q.symm.trans finProdFinEquiv.symm
    have eq : siteScore q = OMA.S_oeis_a261177.val n (fun p => (finProdFinEquiv (σ p)).val+1) := by
      simp only [siteScore,σ,Equiv.trans_apply,Equiv.apply_symm_apply]
    rw [eq]
    exact le_trans (le_sup (f:=fun g : Equiv.Perm (Cells n) =>
      OMA.S_oeis_a261177.val n (fun p => (finProdFinEquiv (g p)).val+1)) (mem_univ σ)) h
  · intro h
    apply Finset.sup_le
    intro σ _
    let q := (σ.trans finProdFinEquiv).symm
    change siteScore q ≤ _
    by_contra! big
    obtain ⟨r,t,e⟩ := coverage q big
    exact big.not_ge (e.trans (h r t))

def frame (x : Core 9 → Cells 9) :=
  let u : Core 9 := ⟨59,by decide⟩
  let v : Core 9 := ⟨71,by decide⟩
  let w : Core 9 := ⟨79,by decide⟩
  x u = (0,0) ∧ ((x v = (0,8) ∧ x w ∈ Nine.western) ∨ (x v = (8,8) ∧ x w = (0,8)))

theorem five_sparse :
    OMA.S_oeis_a261177.a 9 ≤ 298864 ↔
    ∀ x : Core 9 → Cells 9, Function.Injective x → frame x →
      ¬∃ y, Certificate (array (Rest 9) (Holes x))
        (rhs (profit x) (budget (fixedPart x) 298864)) y ∧ suppSize y = 24 := by
  have h := restricted frame 298864
  unfold Obstruction at h
  rw [sizes.2.1] at h
  exact Nine.five.trans h
end DelacorteSparse
#check DelacorteSparse.five_sparse
#print axioms DelacorteSparse.uniform
#print axioms DelacorteSparse.five_sparse
