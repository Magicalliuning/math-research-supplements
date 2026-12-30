import ReserveGap
import StarProbability

/-! If a k-column array has width at most k+t+1 and every column has
more than k entries, at most t rows have load below k/(t+1). -/
namespace OMA.S_half_connected_spanning_subgraphs.Reserve
open SimpleGraph Finset Stars FairStates Tune
open scoped Classical
variable {n k t : ℕ} {U : Fans n k}

def adjacentTips (U : Fans n k) (x : Fin n) := univ.filter fun i => x∈U i

def thin (U : Fans n k) (t : ℕ) :=
  univ.filter fun x => (t+1)*(adjacentTips U x).card < k

lemma total_missed (hn : n ≤ k+t+1) (hu : ∀ i, k < (U i).card) :
    ∑ x, (k-(adjacentTips U x).card) ≤ k*t := by
  have he (x : Fin n) : k-(adjacentTips U x).card =
      ∑ i : Fin k, if x∈U i then 0 else (1:ℕ) := by
    have h := card_filter_add_card_filter_not (s:=(univ : Finset (Fin k))) (p:=fun i => x∈U i)
    rw [card_univ,Fintype.card_fin] at h
    simp_rw [← ite_not (x∈U _)]
    rw [sum_boole,Nat.cast_id]
    unfold adjacentTips
    omega
  simp_rw [he]
  rw [sum_comm]
  have h (i : Fin k) : (∑ x : Fin n, if x∈U i then 0 else (1:ℕ)) ≤ t := by
    have ht := hu i
    have heq : (univ.filter (fun x : Fin n => x∉U i))= (U i)ᶜ := by ext;simp
    simp_rw [← ite_not (_∈U i)]
    rw [sum_boole,Nat.cast_id,heq,card_compl,Fintype.card_fin]
    omega
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    (sum_le_sum (s:=univ) (fun i _ => h i))

theorem thin_card (hn : n ≤ k+t+1) (hu : ∀ i, k < (U i).card) :
    (thin U t).card ≤ t := by
  let S := thin U t
  have h (x : Fin n) (hx : x∈S) : t*k+1 ≤ (t+1)*(k-(adjacentTips U x).card) := by
    have ha : (t+1)*(adjacentTips U x).card < k := (mem_filter.mp hx).2
    rw [Nat.mul_sub,add_mul,one_mul];omega
  have hsum := sum_le_sum h
  rw [sum_const,smul_eq_mul,← mul_sum] at hsum
  have hi : (∑ x ∈ S, (k-(adjacentTips U x).card)) ≤ k*t :=
    (sum_le_sum_of_subset (subset_univ _)).trans (total_missed hn hu)
  have hl := hsum.trans (Nat.mul_le_mul_left (t+1) hi)
  by_contra! hbig
  have hm := (Nat.mul_le_mul_right (t*k+1) (show t+1 ≤ S.card from hbig)).trans hl
  nlinarith

lemma common_size (hn : n ≤ k+t+1) (hu : ∀ i, k < (U i).card) (i j : Fin k) :
    k+1 ≤ (U i ∩ U j).card+t := by
  have h1 := hu i
  have h2 := hu j
  have h3 := card_union_add_card_inter (U i) (U j)
  have h4 := card_le_univ (U i ∪ U j)
  rw [Fintype.card_fin] at h4
  omega

def threshold (t : ℕ) := 12*(t+1)*(budget t t+12)

lemma math_bound {h : ℕ} (hh : 8≤h) : 36*h*(h+1) ≤ 2^(2*h) := by
  induction h,hh using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [show 2*(i+1)=2*i+2 by ring,pow_add]
    nlinarith

theorem tail_size (hk : threshold t ≤ k) (hn : n≤k+t+1) :
    ∃ h : ℕ, budget t t < h ∧ 9*h+t ≤ k ∧
      (t+1)*(3*h) ≤ k ∧ k+n ≤ 2^(2*h) := by
  let h := k/(12*(t+1))
  have hx : budget t t+12≤h := by
    rw [show h=k/(12*(t+1)) from rfl,Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact hk
  have hl : t+1≤h := by
    have hh : 2*t+2 ≤ budget t t := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega
  have hp : 12*(t+1)*h≤k := Nat.mul_div_le _ _
  have hb : k<12*(t+1)*(h+1) := by
    have he := Nat.mod_add_div k (12*(t+1))
    have hh := Nat.mod_lt k (by positivity : 0<12*(t+1))
    unfold h
    rw [mul_add,mul_one]
    omega
  have hmul := Nat.mul_le_mul_right h (show 1≤t+1 by omega)
  have hb' : 12*(t+1)*(h+1)≤12*h*(h+1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)
  exact ⟨h,by omega,by nlinarith,by nlinarith,
    (show k+n ≤36*h*(h+1) by nlinarith).trans (math_bound (by omega))⟩

#print axioms total_missed
#print axioms thin_card
#print axioms tail_size
end OMA.S_half_connected_spanning_subgraphs.Reserve
