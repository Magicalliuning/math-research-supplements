import OddPrice
/-!
Two prices for c = 2n+b with b positive and s=n+b ≥ 64b.
Liuning Peng with OpenAI Codex, following the proposal of @Alex-Bouchet
in the parent board note 3265117. Here both prices have the same bump.
-/
namespace Savings.Linear
open Finset
variable {s b i : ℕ}

def bonus (s b i : ℕ) := if 3*s ≤ 10*i ∧ 5*i ≤ 2*s then 7*b else 0
def base (s b i : ℕ) := raw i + bonus s b i
def edge (s b i : ℕ) := if s ≤ 2*i+2*b ∧ 2*i < s then 2*b else 0
def costAt (s b : ℕ) (u : Bool) (i : ℕ) :=
  if s ≤ i then 6*s-2*b
  else if u = true ∧ s/2 ≤ i then min (3*s-b) (6*i-2*b)
  else base s b i - edge s b i

lemma bonus_small (s b i) : bonus s b i ≤ 7*b := by unfold bonus;split <;> omega

lemma bonus_zero (h : 10*i < 3*s ∨ 2*s < 5*i) : bonus s b i = 0 := by
  rw [bonus,if_neg (by omega)]

lemma paid {j : ℕ} (pb : 1 ≤ b) (hs : 64*b ≤ s) (hj : s ≤ 2*j+2*b+1) :
    b*(s/2+3*b+4) ≤ ∑ i ∈ range j, bonus s b (i+1) := by
  let u := (3*s+9)/10-1
  let v := (2*s)/5
  have uv : u ≤ v := by dsimp [u,v];omega
  have vj : v ≤ j := by dsimp [v];omega
  have val : ∑ i ∈ range (v-u), bonus s b (u+i+1) = (v-u)*(7*b) := by
    calc
      _ = ∑ _i ∈ range (v-u), 7*b := by
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        unfold bonus
        dsimp [u,v] at *
        rw [if_pos (by omega)]
      _ = _ := by simp
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono vj) (fun _ _ _ => Nat.zero_le _))
  conv_rhs => arg 1; rw [← Nat.add_sub_of_le uv]
  rw [sum_range_add,val]
  have big : s/2+3*b+4 ≤ (v-u)*7 := by dsimp [u,v];omega
  have mul := Nat.mul_le_mul_left b big
  nlinarith only [mul,Nat.zero_le (∑ i ∈ range u, bonus s b (i+1))]

lemma edge_bound (s b j : ℕ) (pb : 1 ≤ b) :
    ∑ i ∈ range j, edge s b (i+1) ≤ 2*b*b := by
  let S := (range j).filter fun i => s ≤ 2*(i+1)+2*b ∧ 2*(i+1) < s
  have bound : S ⊆ Ico ((s+1)/2-b-1) ((s+1)/2-1) := by
    intro i hi
    have := (mem_filter.mp hi).2
    rw [mem_Ico]; omega
  have num : S.card ≤ b := by
    have h := card_le_card bound
    rw [Nat.card_Ico] at h
    omega
  unfold edge
  rw [← sum_filter,sum_const,smul_eq_mul]
  change S.card * (2*b) ≤ _
  nlinarith only [Nat.mul_le_mul_right (2*b) num]

lemma low_charge (pb : 1 ≤ b) (hs : 64*b ≤ s) (u : Bool) (j : ℕ) (jr : j < s)
    (lo : u = false ∨ j < s/2) :
    2*j*(j+2) ≤ ∑ i ∈ range j, costAt s b u (i+1) := by
  have pt (i) (hi : i ∈ range j) :
      raw (i+1) + bonus s b (i+1) ≤ costAt s b u (i+1) + edge s b (i+1) := by
    have := mem_range.mp hi
    have neg : ¬(u = true ∧ s/2 ≤ i+1) := by
      rcases lo with h|h
      · simp [h]
      · omega
    rw [costAt,if_neg (by omega),if_neg neg,base]
    omega
  have h := sum_le_sum pt
  rw [sum_add_distrib,sum_add_distrib,range_raw] at h
  by_cases far : s ≤ 2*j+2*b
  · have pay := paid (j:=j) pb hs (by omega)
    have lim := edge_bound s b j pb
    have el := Nat.mul_le_mul_left b (show 2*b ≤ s/2+3*b+4 by omega)
    rw [show b*(2*b)=2*b*b by ring] at el
    omega
  · have zero : ∑ i ∈ range j, edge s b (i+1) = 0 := by
      apply sum_eq_zero; intro i hi
      have := mem_range.mp hi
      exact if_neg (by omega)
    omega

lemma prefix_two (pb : 1 ≤ b) (hs : 64*b ≤ s) (j : ℕ) (jr : j < s) (rs : s/2 ≤ j) :
    2*j*(j+2) ≤ ∑ i ∈ range j, costAt s b true (i+1) := by
  let r := s/2
  let a := r-1
  have lo : a < s/2 := by dsimp [a,r];omega
  have pay := paid (j:=a) pb hs (by dsimp [a,r];omega)
  have lim := edge_bound s b a pb
  have low : 2*a*(a+2) + b*(s/2+b+4) ≤ ∑ i ∈ range a, costAt s b true (i+1) := by
    have H (i) (hi : i ∈ range a) : raw (i+1) + bonus s b (i+1) ≤
        costAt s b true (i+1) + edge s b (i+1) := by
      have := mem_range.mp hi
      rw [costAt,if_neg (by omega),if_neg (by omega),base]
      omega
    have total := sum_le_sum H
    rw [sum_add_distrib,sum_add_distrib,range_raw] at total
    nlinarith only [pay,lim,total]
  let z := j-a
  have eq : j = a+z := by dsimp [z];omega
  have top : z*(3*s-b) ≤ (∑ i ∈ range z, costAt s b true (a+i+1)) + (b+3)*b := by
    have point (i) (hi : i ∈ range z) :
        3*s-b ≤ costAt s b true (a+i+1) + if i < b then b+3 else 0 := by
      have := mem_range.mp hi
      have e : a+1=s/2 := by dsimp [a,r];omega
      rw [costAt,if_neg (by omega),if_pos ⟨rfl,by omega⟩]
      split_ifs <;> omega
    have h := sum_le_sum point
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul] at h
    have sub : ((range z).filter (· < b)) ⊆ range b := fun _ h => mem_range.mpr (mem_filter.mp h).2
    have sz := card_le_card sub
    rw [card_range] at sz
    nlinarith only [h,Nat.mul_le_mul_right (b+3) sz]
  have e : 2*j*(j+2) = 2*a*(a+2) + z*(4*(a+1)+2*z) := by rw [eq]; ring
  have j1 : a+1=s/2 := by dsimp [a,r];omega
  have gap := Nat.mul_le_mul_left z (show 4*(a+1)+2*z ≤ 3*s by omega)
  have bz := Nat.mul_le_mul_left b (show z ≤ s/2+1 by omega)
  have tt : z*(3*s-b)+z*b = z*(3*s) := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  conv_rhs => arg 1; rw [eq]
  rw [sum_range_add]
  nlinarith only [low,top,e,gap,bz,tt]

lemma full {c : ℕ} (pb : 1 ≤ b) (hs : 64*b ≤ s) (cs : c+b=2*s)
    (u : Bool) (j : ℕ) (jc : j < c) :
    (∑ i ∈ range j, raw (i+1)) ≤ ∑ i ∈ range j, costAt s b u (i+1) := by
  rw [range_raw]
  have lower (t) (lt : t < s) : 2*t*(t+2) ≤ ∑ i ∈ range t, costAt s b u (i+1) := by
    by_cases h : u = false ∨ t < s/2
    · exact low_charge pb hs u t lt h
    have te : u=true := by cases u <;> simp_all
    rw [te]
    exact prefix_two pb hs t lt (by omega)
  rcases lt_or_ge j s with h|h
  · exact lower j h
  let t := j-(s-1)
  have jt : j=s-1+t := by dsimp [t];omega
  have tail : (∑ i ∈ range t, costAt s b u (s-1+i+1)) = t*(2*(c+s)) := by
    calc
      _ = ∑ _i ∈ range t, 2*(c+s) := by
        apply sum_congr rfl; intro i _
        rw [costAt,if_pos (by omega)];omega
      _ = _ := by simp
  rw [jt,sum_range_add,tail]
  have lr := lower (s-1) (by omega)
  have e : s-1+1=s := by omega
  have le : s-1+t+1 ≤ c := by omega
  nlinarith [Nat.mul_le_mul_left t le]
end Savings.Linear
