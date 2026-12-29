import Interface380
import OrbitCertificate

noncomputable section
namespace DelacorteSparse
open Finset
open scoped Classical
open DelacorteRadialBound

/-- Every violating matching is a unit sparse certificate in the original
    numbered format, and the support of every minimal one yields a board. -/
theorem direct {n : ℕ} (x : Core n → Cells n) (inj : Function.Injective x) (T : ℕ) :
    Obstruction T x ↔
    ∃ y, OAI.Optimization.LinearProgramming.Certificate (numbered (array (Rest n) (Holes x)))
      (flat (rhs (profit x) (budget (fixedPart x) T))) y ∧ suppSize y = Fintype.card (Rest n) + 1 := by
  obtain ⟨e⟩ := holes_equiv x inj
  rw [← original_format e, recover inj]
  apply exists_congr
  intro f
  rw [lt_iff_not_ge,← cutoff,not_lt]

theorem direct_decode {n : ℕ} {x : Core n → Cells n} (inj : Function.Injective x) (T : ℕ)
    (y : numRows (Row (Rest n) (Holes x)) → ℚ)
    (c : OAI.Optimization.LinearProgramming.Certificate
      (numbered (array (Rest n) (Holes x))) (flat (rhs (profit x) (budget (fixedPart x) T))) y)
    (k : suppSize y = Fintype.card (Rest n)+1) :
    ∃ f : Rest n ≃ Holes x,
      (∀ i j, y (Fintype.equivFin (Row (Rest n) (Holes x)) (some (i,j))) ≠ 0 ↔ f i = j) ∧
      ∃ q : Label n ≃ Cell n, restrict q = x ∧ T < siteScore q := by
  let z : Row (Rest n) (Holes x) → ℚ := fun j => y (Fintype.equivFin _ j)
  have eq : flat z = y := by funext i; simp [z,flat]
  rw [← eq] at c k
  obtain ⟨f,read,big⟩ := read_board inj T z ((spec _ _ _).mp c) ((count_flat z).symm.trans k)
  obtain ⟨q,h,qr⟩ := extend x inj f
  exact ⟨f,read,q,h,(qr T).mpr big⟩

theorem shape9 (x : Core 9 → Cells 9) (inj : Function.Injective x) :
    Fintype.card (Row (Rest 9) (Holes x)) = 530 ∧
    Fintype.card (Col (Rest 9) (Holes x)) = 46 ∧ Fintype.card (Core 9) = 58 := by
  obtain ⟨e⟩ := holes_equiv x inj
  have s := Fintype.card_congr e
  have n := sizes.2.1
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_sum,← s,n]
  have t : Fintype.card (Core 9) = 58 := by decide +kernel
  exact ⟨rfl,rfl,t⟩

theorem numbered_nine :
    OMA.S_oeis_a261177.a 9 ≤ 298864 ↔
    ∀ x : Core 9 → Cells 9, Function.Injective x → frame x →
      ¬∃ y, OAI.Optimization.LinearProgramming.Certificate
        (numbered (array (Rest 9) (Holes x))) (flat (rhs (profit x) (budget (fixedPart x) 298864))) y ∧
        suppSize y = 24 := by
  rw [five_sparse]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro inj
  apply forall_congr'
  intro _
  have q := direct x inj 298864
  unfold Obstruction at q
  rw [sizes.2.1] at q
  exact not_congr q

end DelacorteSparse
#check DelacorteSparse.numbered_nine
#print axioms DelacorteSparse.direct
#print axioms DelacorteSparse.direct_decode
#print axioms DelacorteSparse.shape9
#print axioms DelacorteSparse.numbered_nine
