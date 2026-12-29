import Donors
/-!
A fixed integer surcharge on a middle interval of indices, for c=2s−1.
Liuning Peng with OpenAI Codex, motivated by the price arguments of
@Alex-Bouchet, especially notes 3264765 and 3265117.
-/
namespace Savings.Odd
open Finset
variable {s i : ℕ}

def extra (s i : ℕ) := if s ≤ 3*i ∧ 12*i ≤ 5*s then 8 else 0

def fee (s : ℕ) (u : Bool) (i : ℕ) :=
  if s ≤ i then 6*s-2
  else if i < s/2 then raw i + extra s i
  else if u then min (3*s-1) (6*i-2)
  else if i = s/2 then raw i - 4 else raw i

lemma surcharge (s t : ℕ) (hs : 128 ≤ s) (ht : s/2 ≤ t) :
    s/2+5 ≤ ∑ i ∈ range (t-1), extra s (i+1) := by
  let a := (s+2)/3-1
  let b := (5*s)/12
  have h (i) (hi : i ∈ range (b-a)) : extra s (a+i+1) = 8 := by
    have := mem_range.mp hi
    unfold extra
    dsimp [a,b] at *
    rw [if_pos (by omega)]
  have val : ∑ i ∈ range (b-a), extra s (a+i+1) = (b-a)*8 := by
    rw [sum_congr rfl h];simp
  have le : s/2+5 ≤ (b-a)*8 := by dsimp [a,b];omega
  have bk : b ≤ t-1 := by dsimp [b];omega
  have ab : a ≤ b := by dsimp [a,b];omega
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono bk) (fun _ _ _ => Nat.zero_le _))
  conv_rhs => arg 1; rw [← Nat.add_sub_of_le ab]
  rw [sum_range_add,val];omega

lemma first_prefix (s t : ℕ) (hs : 128 ≤ s) (ts : t < s) :
    2*t*(t+2) ≤ ∑ i ∈ range t, fee s false (i+1) := by
  let r := s/2
  have point (i) (hi : i ∈ range t) :
      raw (i+1) + extra s (i+1) ≤ fee s false (i+1) + if i = r-1 then 4 else 0 := by
    have := mem_range.mp hi
    unfold fee raw extra r
    simp only [Bool.false_eq_true,if_false]
    split_ifs <;> omega
  have h := sum_le_sum point
  simp only [sum_add_distrib,range_raw,sum_ite_eq',mem_range] at h
  split_ifs at h with small
  · have h1 := surcharge s t hs (by dsimp [r] at small;omega)
    have h2 := sum_le_sum_of_subset_of_nonneg (f:=fun i => extra s (i+1))
      (range_mono (show t-1 ≤ t by omega)) (fun _ _ _ => Nat.zero_le _)
    omega
  · omega

lemma second_prefix (s t : ℕ) (hs : 128 ≤ s) (ts : t < s) :
    2*t*(t+2) ≤ ∑ i ∈ range t, fee s true (i+1) := by
  let r := s/2
  have early (j : ℕ) (jr : j < r) :
      (∑ i ∈ range j, fee s true (i+1)) = 2*j*(j+2) + ∑ i ∈ range j, extra s (i+1) := by
    rw [← range_raw,← sum_add_distrib]
    apply sum_congr rfl; intro i hi
    have := mem_range.mp hi
    dsimp [r] at jr
    rw [fee,if_neg (by omega),if_pos (by omega)]
  rcases lt_or_ge t r with lt|ge
  · rw [early t lt];omega
  let z := t-(r-1)
  have er : 1 ≤ r := by dsimp [r];omega
  have eq : t=r-1+z := by unfold z;omega
  have zr : z ≤ s-r := by omega
  have big := surcharge s r hs le_rfl
  have top : z*(3*s-1) ≤ (∑ i ∈ range z, fee s true (r-1+i+1)) + 4 := by
    have point (i) (hi : i ∈ range z) :
        3*s-1 ≤ fee s true (r-1+i+1) + if i=0 then 4 else 0 := by
      have := mem_range.mp hi
      dsimp [r] at *
      rw [fee,if_neg (by omega),if_neg (by omega),if_pos rfl]
      split_ifs <;> omega
    have h := sum_le_sum point
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,sum_ite_eq'] at h
    split_ifs at h <;> omega
  conv_rhs => arg 1; rw [eq]
  rw [sum_range_add,early (r-1) (by omega)]
  have rs : 2*r ≤ s ∧ s ≤ 2*r+1 := by dsimp [r];omega
  have z1 : z ≤ r+1 := by omega
  have e : 2*t*(t+2) = 2*(r-1)*(r-1+2)+z*(4*r+2*z) := by
    nlinarith [show r-1+1=r by omega]
  have part : 4*r+2*z ≤ (3*s-1)+1 := by omega
  have gap := Nat.mul_le_mul_left z part
  rw [Nat.mul_add z (3*s-1) 1,mul_one] at gap
  omega

lemma full_prefix {c : ℕ} (hs : 128 ≤ s) (cs : c+1=2*s)
    (u : Bool) (j : ℕ) (jc : j < c) :
    (∑ i ∈ range j, raw (i+1)) ≤ ∑ i ∈ range j, fee s u (i+1) := by
  rw [range_raw]
  have lower (t) (lt : t < s) : 2*t*(t+2) ≤ ∑ i ∈ range t, fee s u (i+1) := by
    cases u
    · exact first_prefix s t hs lt
    · exact second_prefix s t hs lt
  rcases lt_or_ge j s with h|h
  · exact lower j h
  let t := j-(s-1)
  have jt : j=s-1+t := by dsimp [t];omega
  have tail : (∑ i ∈ range t, fee s u (s-1+i+1)) = t*(2*(c+s)) := by
    calc
      _ = ∑ _i ∈ range t, 2*(c+s) := by
        apply sum_congr rfl;intro i _
        rw [fee,if_pos (by omega)];omega
      _ = _ := by simp
  rw [jt,sum_range_add,tail]
  have lr := lower (s-1) (by omega)
  have e : s-1+1=s := by omega
  have le : s-1+t+1 ≤ c := by omega
  nlinarith [Nat.mul_le_mul_left t le]
end Savings.Odd
