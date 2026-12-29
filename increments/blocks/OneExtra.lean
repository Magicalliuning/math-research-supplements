import Padding
import CutWeight
import Chips

/-!
A single exception to a repeated prescribed sum on the set 1,...,l.
Liuning Peng with OpenAI Codex. We use @dataventurex's two-permutation
theorem (OMA PR 395130, isolated in Chips.lean by make_chips.py).
-/
open Finset
namespace PositiveBlocks

lemma band_add (a b : ℕ) :
    row (a+b) = row a + ∑ i : Fin b, ({a+i.val+1} : Bag) := by
  rw [row, sum_range_add,Fin.sum_univ_eq_sum_range (fun i => ({a+i+1} : Bag)) b]
  rfl

lemma triangle_add (M q : ℕ) :
    tri (M+q+q) = tri M + q*(2*M+2*q+1) := by
  nlinarith only [tri_twice (M+q+q), tri_twice M]

lemma realize {q M t : ℕ} (pq : 0 < q)
    (s : Bag) (w : s.sum = q*t)
    (B : Fin q → Bag) (e : (∑ i, B i) = s)
    (gap : ∀ i j, (B i).sum < (B j).sum → ∃ k, (B k).sum = (B i).sum+1) :
    Pack (t+(2*M+2*q+1)) (s +
      (∑ i : Fin q, ({M+i.val+1} : Bag)) +
      (∑ i : Fin q, ({M+q+i.val+1} : Bag))) := by
  have sums : ∑ i : Fin q, ((B i).sum+i.val+i.val) = (t+q-1)*q := by
    have rev : (∑ i : Fin q, i.val) + (∑ i : Fin q, i.val) = (q-1)*q := by
      calc
        _ = ∑ i : Fin q, (i.rev.val+i.val) := by
          rw [sum_add_distrib]
          exact congrArg (fun v : ℕ => v+(∑ i : Fin q, i.val))
            (Equiv.sum_comp Fin.revPerm Fin.val).symm
        _ = ∑ _ : Fin q, (q-1) := sum_congr rfl fun i _ => by rw [Fin.val_rev]; omega
        _ = _ := by simp [mul_comm]
    rw [sum_add_distrib,sum_add_distrib,← Multiset.sum_sum,e,w,add_assoc,rev]
    rw [show t+q-1 = t+(q-1) by omega]; ring
  have perm : ∃ p r : Equiv.Perm (Fin q), ∀ i, (B i).sum+(p i).val+(r i).val = t+q-1 := by
    by_cases many : 2 ≤ q
    · exact OMA.solution q (t+q-1) many (fun i => (B i).sum) gap sums
    · have eq : q = 1 := by omega
      subst q
      refine ⟨Equiv.refl _,Equiv.refl _,?_⟩
      intro i
      have : i = 0 := Subsingleton.elim _ _
      subst i
      simpa using sums
  obtain ⟨p,r,hp⟩ := perm
  rw [← e,← Equiv.sum_comp p (fun i => ({M+i.val+1} : Bag)),
    ← Equiv.sum_comp r (fun i => ({M+q+i.val+1} : Bag)),← sum_add_distrib,← sum_add_distrib]
  apply Pack.batch
  intro i _
  apply Pack.single
  simp only [Multiset.sum_add,Multiset.sum_singleton]
  have := hp i
  omega

/-- One exceptional demand may have any nonnegative size, even larger
than c. The q other demands are all c. -/
theorem one_extra (l c q r : ℕ) (lc : 2*l < c)
    (total : tri l = c*q+r) :
    ∃ A X : Bag, A.sum = r ∧ (r=0 → A=0) ∧ Pack c X ∧ row l = A+X := by
  by_cases z : q = 0
  · subst q
    have e : (row l).sum = r := by simpa [tri] using total
    refine ⟨row l,0,e,?_,Pack.empty,by simp⟩
    intro hz
    have h := (row_length (row l) (fun _ hv => (row_mem.mp hv).1)).1
    exact Multiset.card_eq_zero.mp (by omega)
  have pq : 0 < q := by omega
  have enough : 2*q ≤ l := by
    have t := tri_twice l
    by_contra! bad
    have h := Nat.mul_le_mul (show l+1 ≤ c by omega) (show l+1 ≤ 2*q by omega)
    nlinarith only [t,total,h]
  let M := l-2*q
  have split : l = M+q+q := by dsimp [M]; omega
  let t := c-(2*M+2*q+1)
  have ct : c = t+(2*M+2*q+1) := by dsimp [t]; omega
  have lb : 2*q ≤ t := by omega
  have rem : tri M = q*t+r := by
    rw [split,triangle_add,ct] at total
    nlinarith only [total]
  obtain ⟨s,A,n,hole,cover,w,run,nt⟩ := carve (M:=M) pq lb (by omega)
  have wa : A.sum = r := by
    have e : s.sum + A.sum = tri M := by rw [← Multiset.sum_add,cover]; rfl
    omega
  have za : r = 0 → A = 0 := by
    intro h
    have pos (i) (hi : i ∈ A) : 1 ≤ i := by
      apply (row_mem (n:=M)).mp ?_ |>.1
      rw [← cover]; exact Multiset.mem_add.mpr (Or.inr hi)
    have := (row_length A pos).1
    exact Multiset.card_eq_zero.mp (by omega)
  have mean : n*q ≤ s.sum := by rw [w,mul_comm q t]; exact Nat.mul_le_mul_right _ nt
  obtain ⟨B,e,gap⟩ := Hole.packets run pq mean
  have h := realize (M:=M) pq s w B e gap
  rw [← ct] at h
  refine ⟨A,_,wa,za,h,?_⟩
  rw [split,band_add,band_add,← cover]
  ac_rfl
end PositiveBlocks
