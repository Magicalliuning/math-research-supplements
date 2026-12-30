import UniformBatches

/-!
The two moment identities determine the two-plateau multiplicities at
c=(p+1)j+1 up to an integer factor. Liuning Peng with OpenAI Codex.
-/
namespace UniformStrip
open Finset OMA.S_finance_monotone_count_vector_blocks
variable {c p j m a b : ℕ}

def Flat (c j : ℕ) (y : ℕ → ℕ) := ∀ v, v≤c → y v = if v≤j then y 0 else y c

lemma index_sum (j : ℕ) : 2*(∑ i ∈ range (j+1), i) = j*(j+1) := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ];nlinarith

lemma flat_moments (hc : c=p*j+j+1) (y : ℕ → ℕ) (flat : Flat c j y)
    (sz : ∑ v ∈ range (c+1), y v=(p+1)*m)
    (wt : ∑ v ∈ range (c+1), v*y v=c*m) :
    m=(p*j+1)*y c ∧ (j+1)*y 0=p*(p*j+1)*y c := by
  let l := p*j+1
  have split : c+1=j+1+l := by unfold l;omega
  have mass : (j+1)*y 0+l*y c=(p+1)*m := by
    rw [← sz,split,sum_range_add]
    have small : ∑ i ∈ range (j+1), y i=(j+1)*y 0 := by
      calc
        _ = ∑ _i ∈ range (j+1), y 0 := by
          apply sum_congr rfl;intro i hi
          have := mem_range.mp hi
          rw [flat i (by omega),if_pos (by omega)]
        _ = _ := by simp
    have large : ∑ i ∈ range l, y (j+1+i)=l*y c := by
      calc
        _ = ∑ _i ∈ range l, y c := by
          apply sum_congr rfl;intro i hi
          have := mem_range.mp hi
          rw [flat (j+1+i) (by omega),if_neg (by omega)]
        _ = _ := by simp
    rw [small,large]
  have moment : (j*(j+1))*y 0 + (j+1+c)*l*y c=2*(c*m) := by
    rw [← wt,split,sum_range_add,Nat.mul_add 2]
    have small : 2*(∑ i ∈ range (j+1), i*y i) = j*(j+1)*y 0 := by
      rw [← index_sum, mul_assoc,sum_mul]
      congr 1
      apply sum_congr rfl;intro i hi
      have := mem_range.mp hi
      rw [flat i (by omega),if_pos (by omega)]
    have count : 2*(∑ i ∈ range l, (j+1+i)) = (j+1+c)*l := by
      have eq := index_sum c
      conv_lhs at eq => rhs;arg 1;rw [split]
      rw [sum_range_add] at eq
      have k := index_sum j
      have form : c=j+l := by omega
      rw [form] at eq ⊢
      nlinarith only [eq,k]
    have large : 2*(∑ i ∈ range l, (j+1+i)*y (j+1+i))=(j+1+c)*l*y c := by
      rw [← count,mul_assoc,sum_mul]
      congr 1
      apply sum_congr rfl;intro i hi
      have := mem_range.mp hi
      rw [flat _ (by omega),if_neg (by omega)]
    rw [small,large]
  have e : (c+1)*m=(c+1)*(l*y c) := by
    have a := congrArg (fun z => j*z) mass
    have b := congrArg (fun z => z*m) hc
    nlinarith only [a,b,moment]
  have number := Nat.eq_of_mul_eq_mul_left (show 0<c+1 by omega) e
  refine ⟨number,?_⟩
  rw [number] at mass
  change (j+1)*y 0=p*l*y c
  nlinarith only [mass]

lemma solve_multiple (hc : c=p*j+j+1) (y : ℕ → ℕ) (flat : Flat c j y)
    (sz : ∑ v ∈ range (c+1), y v=(p+1)*m)
    (wt : ∑ v ∈ range (c+1), v*y v=c*m)
    (mult : j+1 ∣ y c) : Sol p c m y := by
  obtain ⟨number,mass⟩ := flat_moments hc y flat sz wt
  obtain ⟨d,e⟩ := mult
  have lo : y 0=d*(p*(p*j+1)) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<j+1 by omega)
    rw [mass,e];ring
  have eq : countMultiset c y=d • strip p c j := by
    rw [← strip_count (by omega) (by omega),countMultiset,countMultiset,dist]
    apply sum_congr rfl; intro i hi
    have := mem_range.mp hi
    rw [Multiset.nsmul_replicate,flat i (by omega),e,lo]
    congr 1
    unfold low high
    split_ifs <;> first | omega | ring
  obtain ⟨F,ok,cover⟩ := strip_blocks (show p*j≤c by omega)
  have copies (r : ℕ) :
      ∃ G : Fin (r*((j+1)*(p*j+1))) → Bag, (∀ i, IsBlock (p+1) c c (G i)) ∧
        ∑ i, G i=r • strip p c j := by
    induction r with
    | zero =>
      rw [zero_mul,zero_nsmul]
      exact ⟨fun _ => 0,fun i => Fin.elim0 i,by simp⟩
    | succ r ih =>
      obtain ⟨G,g,ge⟩ := ih
      rw [Nat.succ_mul,succ_nsmul]
      exact append G F g ok ge cover
  have m' : m=d*((j+1)*(p*j+1)) := by rw [number,e];ring
  unfold Sol;rw [eq,m'];exact copies d
end UniformStrip
