import OffsetBound
import LengthPairs

/-!
# A single phase for all widths and almost every delay

Liuning Peng (@Magicalliuning), with OpenAI Codex.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303.Heads
noncomputable section
open scoped Classical

def Regular (p : ℕ) : Prop :=
  ∀ B : ℕ, ∃ j ≥ B, ∀ r a : ℕ, 0 < r → r ≤ 2^j →
    (gaps p r a ((2^j)^2)).card < 10^r*(6*j+6)

/-- The same starting phase works for all widths, origins and accuracies. -/
theorem regular_exists : ∃ p < 2, Regular p := by
  let P := fun (p : Fin 2) (j : ℕ) =>
    ∀ r a : ℕ, 0 < r → r ≤ 2^j →
      (gaps p.val r a ((2^j)^2)).card < 10^r*(6*j+6)
  have large (j : ℕ) : ∃ p, P p j := by
    let q := 2*2^(3*j)+1
    have odd : Odd q := ⟨2^(3*j),rfl⟩
    obtain ⟨p,hp,h⟩ := grid_bound odd
    refine ⟨⟨p,hp⟩,?_⟩
    intro r a pos small
    have qp : 0 < 2^(3*j) := by positivity
    have fit : r*(2^j)^2 ≤ q := by
      have u : 2^j*(2^j)^2 = 2^(3*j) := by
        rw [←pow_mul,←pow_add,show j+j*2=3*j by omega]
      exact (Nat.mul_le_mul_right _ small).trans (by rw [u];unfold q;omega)
    have cap : q ≤ 2^(3*j+2) := by
      rw [pow_add]
      unfold q
      omega
    have next : 2*q^2 ≤ 2^(6*j+5) := by
      apply (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left cap 2)).trans
      rw [←pow_mul,←pow_succ',show (3*j+2)*2+1 = 6*j+5 by omega]
    have l := Nat.log_mono_right (b:=2) next
    rw [Nat.log_pow (by decide : 1 < 2)] at l
    exact (h r a _ pos fit).trans_le (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨p,rep⟩ := fixed_color P (fun j =>
    by obtain ⟨p,ok⟩ := large j;exact ⟨p,j,le_rfl,ok⟩)
  exact ⟨p.val,p.isLt,rep⟩

theorem regular_sparse {p : ℕ} (reg : Regular p) {r : ℕ} (pos : 0 < r)
    (K M : ℕ) : ∃ n ≥ M, ∀ a, K*(gaps p r a n).card < n := by
  obtain ⟨j,big,e⟩ := reg (M+r+K*10^r*6)
  have pow : j < 2^j := Nat.lt_two_pow_self
  have npos : 1 ≤ 2^j := by omega
  have sq : 2^j ≤ (2^j)^2 := by rw [pow_two];exact Nat.le_mul_of_pos_left _ npos
  refine ⟨(2^j)^2,by omega,?_⟩
  intro a
  have small := e r a pos (by omega)
  calc
    _ ≤ K*(10^r*(6*j+6)) := Nat.mul_le_mul_left _ small.le
    _ = (K*10^r*6)*(j+1) := by ring
    _ < (j+1)*(j+1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ ≤ (2^j)^2 := by rw [←pow_two];exact Nat.pow_le_pow_left pow 2

/-- Every progression of shifts contains a common offset for all words
of a given length, arbitrarily far out. -/
theorem common_progression {p : ℕ} (reg : Regular p) (r a d B : ℕ)
    (hr : 0 < r) (hd : 0 < d) :
    ∃ i ≥ B, ∀ f : ℕ → ℕ, (∀ j, f j < 10) → Late p r (a+d*i) f := by
  let t := d*r
  have tp : 0 < t := Nat.mul_pos hd hr
  have rt : r ≤ t := Nat.le_mul_of_pos_left _ hd
  obtain ⟨n,_,rare⟩ := regular_sparse reg tp 1 1
  have short : (gaps p t (a+d*B) n).card < (Finset.range n).card := by
    simpa using rare (a+d*B)
  obtain ⟨j,hj,no⟩ := Finset.exists_mem_notMem_of_card_lt_card short
  have universal : ¬ FailsAt p t (a+d*B+t*j) :=
    fun h => no (Finset.mem_filter.mpr ⟨hj,h⟩)
  refine ⟨B+r*j,by omega,?_⟩
  intro f hf b
  have recurring : Late p t (a+d*B+t*j) f := by
    by_contra bad
    exact universal ⟨f,hf,bad⟩
  obtain ⟨k,hk,phase,hit⟩ := recurring b
  refine ⟨k,hk,phase,?_⟩
  rw [show a+d*(B+r*j) = a+d*B+t*j by unfold t;ring]
  exact fun i hi => hit i (hi.trans_le rt)

def PairGap (p t s : ℕ) : Prop :=
  ∃ q : ℕ, q < 2 ∧ ∃ f : ℕ → ℕ, (∀ j, f j < 10) ∧
    ¬Ending p q t (2*(s+t)+p-q) f

def missedPairs (p t a n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun j => PairGap p t (a+(t+1)*j))

theorem pair_subset {m p t a n : ℕ} (hm : 0 < m)
    (miss : ∀ i, 1 ≤ i → OMA.S_oeis_a303462.a i ≠ m)
    (big : (word m).length+2 ≤ a) :
    missedPairs p t a n ⊆ gaps p (t+1) a n := by
  intro j mem
  obtain ⟨small,q,hq,f,hf,no⟩ := Finset.mem_filter.mp mem
  let u := fun i => if i < t then f (q+2*i) else 1
  have du (i) : u i < 10 := by
    unfold u
    split
    · exact hf _
    · decide
  refine Finset.mem_filter.mpr ⟨small,u,du,?_⟩
  intro h
  exact no (cut_pair hm miss h (by simp [u]) (by omega) hq f hf
    (fun i hi => (if_pos hi).symm))

theorem dense_pairs_or_coverage : Target ∨
    ∃ p < 2, ∃ L : ℕ, ∀ t K B : ℕ, ∃ n ≥ B, ∀ a ≥ L,
      K*(missedPairs p t a n).card < n := by
  by_cases full : H2
  · exact .inl (OMA.R_oeis_a303462_R1.main OMA.solution full)
  unfold H2 at full
  push Not at full
  obtain ⟨m,hm,miss⟩ := full
  obtain ⟨p,hp,reg⟩ := regular_exists
  right
  refine ⟨p,hp,(word m).length+2,?_⟩
  intro t K B
  obtain ⟨n,hn,e⟩ := regular_sparse reg (show 0 < t+1 by omega) K B
  exact ⟨n,hn,fun a ha =>
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Finset.card_le_card (pair_subset hm miss ha))) (e a)⟩
end
end Suffix303.Heads
#print axioms Suffix303.Heads.regular_exists
#print axioms Suffix303.Heads.regular_sparse
#print axioms Suffix303.Heads.common_progression
#print axioms Suffix303.Heads.dense_pairs_or_coverage
