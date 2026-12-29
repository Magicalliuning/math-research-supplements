import Donors

/-!
Two prices with a shared moving cutoff. Liuning Peng with OpenAI Codex.
The two-price argument is inspired by @Alex-Bouchet's notes 3262445
and 3265117 on the Denewade 2.27 board.
-/
namespace Savings.Shift
open Finset
variable {s b i j : ℕ}

def cut (s b : ℕ) := s/2-b
def bump (s b i : ℕ) := if 4*b ≤ i ∧ i+b ≤ cut s b then 2*b else 0
def fee (s b : ℕ) (u : Bool) (i : ℕ) :=
  if s ≤ i then 6*s-2*b
  else if i < cut s b then raw i + if u then 0 else bump s b i
  else if u then min (3*s-b) (6*i-2*b)
  else if i+cut s b < s then 2*s-2*b+1 else raw i

lemma low (hi : i < cut s b) (u : Bool) :
    fee s b u i = raw i + if u then 0 else bump s b i := by
  rw [fee,if_neg (by unfold cut at hi;omega),if_pos hi]

lemma prefix_low (u : Bool) (hj : j < cut s b) :
    2*j*(j+2) ≤ ∑ i ∈ range j, fee s b u (i+1) := by
  rw [← range_raw]
  apply sum_le_sum;intro i hi
  have := mem_range.mp hi
  rw [low (by omega)]
  omega

lemma deposit (pb : 1 ≤ b) (hs : 20*b ≤ s) :
    let a := cut s b - 1
    2*a*(a+2)+(s-2*cut s b)*(2*b+1) ≤ ∑ i ∈ range a, fee s b false (i+1) := by
  intro a
  let r := 4*b-1
  let t := 4*b+1
  have endpt : r+t ≤ a := by unfold r t a cut;omega
  have sum : (∑ i ∈ range a, fee s b false (i+1)) =
      2*a*(a+2)+∑ i ∈ range a, bump s b (i+1) := by
    rw [← range_raw,← sum_add_distrib]
    apply sum_congr rfl;intro i hi
    have := mem_range.mp hi
    exact low (by unfold a at *;omega) false
  have pay : (∑ i ∈ range t, bump s b (r+i+1)) = t*(2*b) := by
    calc
      _ = ∑ _i ∈ range t, 2*b := by
        apply sum_congr rfl;intro i hi
        have := mem_range.mp hi
        rw [bump,if_pos (by unfold t r cut at *;omega)]
      _ = _ := by simp
  rw [sum]
  apply Nat.add_le_add_left
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono endpt) (fun _ _ _ => Nat.zero_le _))
  rw [sum_range_add,pay]
  have sz : s-2*cut s b ≤ 2*b+1 := by unfold cut;omega
  have lim := Nat.mul_le_mul_right (2*b+1) sz
  dsimp [t]
  nlinarith only [lim,Nat.mul_le_mul_left b pb,pb,Nat.zero_le (∑ i ∈ range r, bump s b (i+1))]

lemma mid (pb : 1 ≤ b) (hs : 20*b ≤ s) (hj : cut s b ≤ j) (jr : j < s-cut s b) :
    2*j*(j+2) ≤ ∑ i ∈ range j, fee s b false (i+1) := by
  let a := cut s b-1
  let z := j-a
  have eq : j = a+z := by unfold z a;omega
  have aj : a+1=cut s b := by unfold a cut;omega
  have lim : z ≤ s-2*cut s b := by omega
  have top : (∑ i ∈ range z, fee s b false (a+i+1)) = z*(2*s-2*b+1) := by
    calc
      _ = ∑ _i ∈ range z, (2*s-2*b+1) := by
        apply sum_congr rfl;intro i hi
        have := mem_range.mp hi
        rw [fee,if_neg (by omega),if_neg (by omega),if_neg (by simp),if_pos (by omega)]
      _ = _ := by simp
  have up := Nat.mul_le_mul_left z (show 4*(a+1)+2*z ≤ (2*s-2*b+1)+(2*b+1) by omega)
  have cp := Nat.mul_le_mul_right (2*b+1) lim
  have d := deposit pb hs
  change 2*a*(a+2)+_ ≤ ∑ i ∈ range a, fee s b false (i+1) at d
  rw [eq,sum_range_add,top]
  nlinarith only [up,cp,d]

lemma prefix_one (pb : 1 ≤ b) (hs : 20*b ≤ s) (jr : j < s) :
    2*j*(j+2) ≤ ∑ i ∈ range j, fee s b false (i+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases lo : j+1 < cut s b
    · exact prefix_low _ lo
    by_cases md : j+1 < s-cut s b
    · exact mid pb hs (by omega) md
    rw [sum_range_succ,fee,if_neg (by omega),if_neg lo,if_neg (by simp),if_neg (by omega),raw]
    nlinarith only [ih (by omega)]

lemma clipped (pb : 1 ≤ b) (hs : 20*b ≤ s) (hj : cut s b ≤ j) (jr : j < s) :
    2*j*(j+2) ≤ ∑ i ∈ range j, fee s b true (i+1) := by
  let a := cut s b-1
  let z := j-a
  have eq : j = a+z := by unfold z a;omega
  have aj : a+1=cut s b := by unfold a cut;omega
  have hc : 2*cut s b+2*b ≤ s ∧ s ≤ 2*cut s b+2*b+1 := by unfold cut;omega
  have start := prefix_low (s:=s) (b:=b) (j:=a) true (by omega)
  have point (i) (hi : i ∈ range z) : fee s b true (a+i+1)=min (3*s-b) (6*(a+i+1)-2*b) := by
    have := mem_range.mp hi
    rw [fee,if_neg (by omega),if_neg (by omega),if_pos rfl]
  have add : z*(4*(a+1)+2*z) ≤ ∑ i ∈ range z, fee s b true (a+i+1) := by
    by_cases short : 8*b ≥ z
    · calc
        _ = ∑ _i ∈ range z, (4*(a+1)+2*z) := by simp
        _ ≤ _ := by
          apply sum_le_sum;intro i hi;rw [point i hi]; omega
    let d := s-2*cut s b-b
    have dd : d=b ∨ d=b+1 := by unfold d;omega
    have pr (i) (hi : i ∈ range z) :
        3*s-b ≤ fee s b true (a+i+1) + (if i < b then 6*b else 0) +
          (if i < 2*b then 3*d-2*b else 0) := by
      rw [point i hi]
      unfold d;split_ifs <;> omega
    have h := sum_le_sum pr
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul,← sum_filter,
      ← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
    have sizes (k) : ((range z).filter (· < k)).card ≤ k := by
      have sub : ((range z).filter (· < k)) ⊆ range k := fun _ h => mem_range.mpr (mem_filter.mp h).2
      simpa using card_le_card sub
    have cost := Nat.mul_le_mul_left z (show 4*(a+1)+2*z+d ≤ 3*s-b by unfold d;omega)
    have ds : 3*d-2*b+2*b=3*d := by omega
    have h1 := Nat.mul_le_mul_right (6*b) (sizes b)
    have h2 := Nat.mul_le_mul_right (3*d-2*b) (sizes (2*b))
    have bz := Nat.mul_le_mul_right d (show 8*b ≤ z by omega)
    nlinarith only [cost,h,h1,h2,bz,Nat.mul_le_mul_left b (show b≤d by omega),congrArg (fun v => 2*b*v) ds]
  rw [eq,sum_range_add]
  nlinarith only [start,add]

lemma full {c : ℕ} (pb : 1 ≤ b) (hs : 20*b ≤ s) (cs : c+b=2*s)
    (u : Bool) (j : ℕ) (jc : j < c) :
    (∑ i ∈ range j, raw (i+1)) ≤ ∑ i ∈ range j, fee s b u (i+1) := by
  rw [range_raw]
  have lower (t) (lt : t < s) : 2*t*(t+2) ≤ ∑ i ∈ range t, fee s b u (i+1) := by
    cases u with
    | false => exact prefix_one pb hs lt
    | true =>
      rcases lt_or_ge t (cut s b) with low|high
      · exact prefix_low _ low
      · exact clipped pb hs high lt
  rcases lt_or_ge j s with h|h
  · exact lower j h
  let t := j-(s-1)
  have jt : j=s-1+t := by dsimp [t];omega
  have tail : (∑ i ∈ range t, fee s b u (s-1+i+1)) = t*(2*(c+s)) := by
    calc
      _ = ∑ _i ∈ range t, 2*(c+s) := by
        apply sum_congr rfl; intro i _
        rw [fee,if_pos (by omega)];omega
      _ = _ := by simp
  rw [jt,sum_range_add,tail]
  have lr := lower (s-1) (by omega)
  have e : s-1+1=s := by omega
  have le : s-1+t+1 ≤ c := by omega
  nlinarith [Nat.mul_le_mul_left t le]
end Savings.Shift
