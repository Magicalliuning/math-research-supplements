import Thick
/-!
# Finite temporal tests from the obstruction interval

Liuning Peng (Magicalliuning), with OpenAI Codex.
Index k is zero-based in the predicates below, so the value is a(k+1).
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

/-- Test only the first B terms for a cheaper representative. -/
def Waiting (B x : ℕ) : Prop :=
  ∃ d, 10^d ≤ x ∧ x < 10^(d+1) ∧ 0 < x%10^d ∧
    ∀ j < B, a (j+1) < x → a (j+1)%10^d ≠ x%10^d

def Record (k : ℕ) : Prop := Waiting k (a (k+1))
def OpenAt (B x : ℕ) : Prop := (∃ i < B, a (i+1) = x) ∧ Waiting B x

theorem persists {x : ℕ} (h : Stuck x) (B : ℕ) : Waiting B x := by
  obtain ⟨d,l,u,nz,miss⟩ := h
  exact ⟨d,l,u,nz,fun j _ lt e => miss _ lt e (Or.inr ⟨j,rfl⟩)⟩

/-- Remove one nonzero unit. An entire interval at depth s+1 therefore
gives an entire interval at depth s with its parent indices earlier. -/
theorem take_parent {x j d : ℕ} (xp : 0 < x) (dp : 0 < d) (ds : d < 10)
    (h : a (j+1) = 10*x+d) : ∃ i < j, a (i+1) = x := by
  apply append_earlier dp xp
  have len : (word d).length = 1 := by
    rw [word,List.length_reverse]
    have lo := headsize dp
    rw [word,List.length_reverse] at lo
    have hi := (Nat.digits_length_le_iff (k:=1) (by decide : 1 < 10) d).mpr (by simpa using ds)
    omega
  rwa [appendBlock,len,pow_one]

theorem earlier_levels {x H : ℕ} (xp : 0 < x)
    (top : ∀ w < 10^H, InImage (10^H*x+w)) :
    ∀ d ≤ H, ∀ w < 10^d, InImage (10^d*x+w) := by
  induction H with
  | zero =>
    intro d hd
    rw [show d=0 by omega]
    exact top
  | succ H ih =>
    have lower (w : ℕ) (hw : w < 10^H) : InImage (10^H*x+w) := by
      obtain ⟨j,e⟩ := top (10*w+1) (by rw [pow_succ'];omega)
      rw [show 10^(H+1)*x+(10*w+1) = 10*(10^H*x+w)+1 by rw [pow_succ'];ring] at e
      obtain ⟨i,_,hi⟩ := take_parent (by positivity : 0 < 10^H*x+w) (by decide : 0 < 1)
        (by decide) e
      exact ⟨i,hi⟩
    intro d hd
    rcases hd.eq_or_lt with eq|lt
    · rw [eq];exact top
    exact ih lower d (by omega)

/-- Every omission forces complete decimal trees of *permanent* failures.
The root may be taken above any given numerical threshold. -/
theorem full_failure_tree {m : ℕ} (hm : 0 < m) (miss : ∀ i, 1 ≤ i → a i ≠ m)
    (H M : ℕ) : ∃ z > M, ∀ d ≤ H, ∀ w < 10^d,
      InImage (10^d*z+w) ∧ Stuck (10^d*z+w) := by
  obtain ⟨x,_,sx,all⟩ := thick_stuck hm miss (H+M)
  let z := 10^(M+1)*x+10^M
  have big : M < z := lt_of_lt_of_le (lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide : 2 ≤ 10) M)) (Nat.le_add_left _ _)
  have repr (d w : ℕ) : 10^d*z+w = 10^(d+M+1)*x+(10^(d+M)+w) := by
    unfold z
    rw [Nat.add_assoc d M 1,pow_add 10 d (M+1),pow_add 10 d M]
    ring
  have range' (d w : ℕ) (hw : w < 10^d) : 10^(d+M)+w < 10^(d+M+1) := by
    have le : 10^d ≤ (10:ℕ)^(d+M) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ 10 (d+M)]
    omega
  have top (w) (hw : w < 10^H) : InImage (10^H*z+w) := by
    rw [repr]
    exact (all _ (by omega) (range' _ _ hw)).1
  refine ⟨z,big,?_⟩
  intro d hd w hw
  refine ⟨earlier_levels (by omega) top d hd w hw,?_⟩
  rw [repr]
  exact extend_stuck sx (by omega : 10^(d+M) ≤ 10^(d+M)+w) (range' d w hw)

theorem later_than {B z : ℕ}
    (h : (Finset.range B).sup (fun j => a (j+1)) < z) {i : ℕ} (e : a (i+1) = z) : B ≤ i := by
  by_contra! lt
  have v := Finset.le_sup (f:=fun j => a (j+1)) (Finset.mem_range.mpr lt)
  exact h.not_ge (e ▸ v)

/-- A sufficient test using no eventual membership decisions. For one
fixed nonzero digit it is enough to rule out arbitrarily late pairs
of records related by appending this digit. -/
theorem pair_suffices {d : ℕ} (dp : 0 < d) (ds : d < 10)
    (test : ∃ B : ℕ, ∀ i ≥ B, ∀ j > i, a (j+1) = 10*a (i+1)+d →
      Record i → ¬Record j) : OMA.S_oeis_a303462.Target := by
  obtain ⟨B,h⟩ := test
  apply OMA.R_oeis_a303462_R1.main OMA.solution
  by_contra fail
  unfold H2 at fail
  push Not at fail
  obtain ⟨m,hm,miss⟩ := fail
  obtain ⟨x,big,all⟩ := full_failure_tree hm miss 1 ((Finset.range B).sup (fun j => a (j+1)))
  have parent := (all 0 (by decide) 0 (by decide)).2
  have child := all 1 le_rfl d (by simpa using ds)
  simp only [pow_zero,one_mul,add_zero] at parent
  rw [pow_one] at child
  obtain ⟨⟨j,ej⟩,sj⟩ := child
  obtain ⟨i,ij,ei⟩ := take_parent (by omega) dp ds ej
  apply h i (later_than big ei) j ij (by rw [ei,ej])
  · rw [Record,ei];exact persists parent i
  · rw [Record,ej];exact persists sj j

/-- In a counterexample one fixed interval of any prescribed length
would remain unresolved at every sufficiently late snapshot. -/
theorem persistent_interval {m : ℕ} (hm : 0 < m) (miss : ∀ i, 1 ≤ i → a i ≠ m)
    (H M : ℕ) : ∃ start > M, ∃ B, ∀ T ≥ B, ∀ j < H, OpenAt T (start+j) := by
  obtain ⟨x,big,all⟩ := full_failure_tree hm miss H M
  let start := 10^H*x
  have l : M < start := big.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have p : H < (10:ℕ)^H := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _)
  have ex (j : ℕ) (hj : j < H) : ∃ i, a (i+1) = start+j := (all H le_rfl j (by omega)).1
  have uniform (t : ℕ) (ht : t ≤ H) : ∃ B, ∀ j < t, ∃ i < B, a (i+1) = start+j := by
    induction t with
    | zero => exact ⟨0,by intro j hj;omega⟩
    | succ t ih =>
      obtain ⟨B,hB⟩ := ih (by omega)
      obtain ⟨i,hi⟩ := ex t ht
      refine ⟨B+i+1,?_⟩
      intro j hj
      rcases lt_or_eq_of_le (show j ≤ t by omega) with lt|rfl
      · obtain ⟨q,hq,e⟩ := hB j lt
        exact ⟨q,by omega,e⟩
      · exact ⟨i,by omega,hi⟩
  obtain ⟨B,hB⟩ := uniform H le_rfl
  refine ⟨start,l,B,?_⟩
  intro T ht j hj
  obtain ⟨i,hi,e⟩ := hB j hj
  exact ⟨⟨i,by omega,e⟩,persists (all _ le_rfl j (by omega)).2 T⟩

theorem checkpoint_suffices (test : ∃ H : ℕ, ∀ B, ∃ T ≥ B, ∀ start : ℕ, ∃ j < H,
    ¬ OpenAt T (start+j)) : OMA.S_oeis_a303462.Target := by
  obtain ⟨H,h⟩ := test
  apply OMA.R_oeis_a303462_R1.main OMA.solution
  by_contra fail
  unfold H2 at fail
  push Not at fail
  obtain ⟨m,hm,miss⟩ := fail
  obtain ⟨start,_,B,hB⟩ := persistent_interval hm miss H 0
  obtain ⟨T,ht,q⟩ := h B
  obtain ⟨j,hj,e⟩ := q start
  exact e (hB T ht j hj)
end
end Suffix303
#print axioms Suffix303.full_failure_tree
#print axioms Suffix303.pair_suffices
#print axioms Suffix303.persistent_interval
#print axioms Suffix303.checkpoint_suffices

namespace Suffix303
/-- Just one nonzero terminal digit can be used for the arrival test. -/
theorem digit_suffices {d : ℕ} (dp : 0 < d) (ds : d < 10)
    (test : ∃ B : ℕ, ∀ i ≥ B, a (i+1)%10=d → ¬Record i) :
    OMA.S_oeis_a303462.Target := by
  obtain ⟨B,h⟩ := test
  apply pair_suffices dp ds
  refine ⟨B,?_⟩
  intro i hi j hj e _
  apply h j (by omega)
  rw [e,Nat.mul_add_mod,Nat.mod_eq_of_lt ds]

/-- The digit missing from a snapshot's unresolved set can vary. -/
theorem changing_digit_suffices
    (test : ∀ M, ∃ B ≥ M, ∃ d < 10, ∀ x, OpenAt B x → x%10 ≠ d) :
    OMA.S_oeis_a303462.Target := by
  apply checkpoint_suffices
  refine ⟨10,?_⟩
  intro M
  obtain ⟨B,b,d,l,h⟩ := test M
  refine ⟨B,b,?_⟩
  intro start
  by_cases c : start%10 ≤ d
  · exact ⟨d-start%10,by omega,fun e => h _ e (by omega)⟩
  exact ⟨d+10-start%10,by omega,fun e => h _ e (by omega)⟩
end Suffix303
#print axioms Suffix303.digit_suffices
#print axioms Suffix303.changing_digit_suffices
