import Propagation

/-!
# The total price of missing decimal continuations

Liuning Peng (Magicalliuning), with OpenAI Codex.
All sets below refer to the actual greedy sequence, ordered by value.
-/
open OMA.S_oeis_a303462 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

def Complete (x h : ℕ) : Prop := ∀ w < 10^h, values (10^h*x+w)
def incomplete (n h : ℕ) := (dictionary n).filter (fun x => ¬Complete x h)
def roots (n h : ℕ) := (stuckAt n).filter (fun x => Complete x h)

theorem dictionary_pos (n : ℕ) : 0 < (dictionary n).card := by
  apply Finset.card_pos.mpr
  exact ⟨0,level_in_dict n (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by positivity),Or.inl rfl⟩)⟩

/-- Each incomplete root costs at least one distinct candidate in the
finite prefix-by-suffix product. This includes tails beginning with zero. -/
theorem missing_cost (n h : ℕ) :
    (levels (n+h)).card + (incomplete n h).card ≤ 10^h * (dictionary n).card := by
  let full := dictionary n ×ˢ Finset.range (10^h)
  let val (t : ℕ × ℕ) := 10^h*t.1+t.2
  let haveIt := full.filter (fun t => values (val t))
  have seen : levels (n+h) ⊆ haveIt.image val := by
    intro x hx
    obtain ⟨small,occ⟩ := Finset.mem_filter.mp hx
    have bound : x / 10^h < 10^n := by
      rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_add]
      exact Finset.mem_range.mp small
    have vv : val (x/10^h,x%10^h) = x := Nat.div_add_mod x _
    refine Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨?_,by rw [vv];exact occ⟩,vv⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr bound,x,h,occ,rfl⟩,
       Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))⟩
  have gone : incomplete n h ⊆ (full \ haveIt).image Prod.fst := by
    intro x hx
    obtain ⟨inD,bad⟩ := Finset.mem_filter.mp hx
    unfold Complete at bad
    push Not at bad
    obtain ⟨w,small,miss⟩ := bad
    refine Finset.mem_image.mpr ⟨(x,w),Finset.mem_sdiff.mpr ⟨?_,?_⟩,rfl⟩
    · exact Finset.mem_product.mpr ⟨inD,Finset.mem_range.mpr small⟩
    · intro here
      exact miss (Finset.mem_filter.mp here).2
  have a := (Finset.card_le_card seen).trans Finset.card_image_le
  have b := (Finset.card_le_card gone).trans Finset.card_image_le
  have c := Finset.card_sdiff_add_card_eq_card (show haveIt ⊆ full from Finset.filter_subset _ _)
  have eq : full.card = 10^h*(dictionary n).card := by
    unfold full;rw [Finset.card_product,Finset.card_range,mul_comm]
  omega

theorem missing_penalty (n h : ℕ) :
    (dictionary (n+(h+1))).card + 9*(incomplete n h).card ≤
      10^(h+1) * (dictionary n).card := by
  have a := prefix_price (n+h)
  have b := missing_cost n h
  have c := prefix_cap n h
  rw [←Nat.add_assoc,pow_succ',mul_assoc]
  omega

theorem roots_or_loss (n h : ℕ) :
    (stuckAt n).card ≤ (roots n h).card + (incomplete n h).card := by
  have sub : stuckAt n ⊆ roots n h ∪ incomplete n h := by
    intro x hx
    by_cases b : Complete x h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,b⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨level_in_dict _ (Finset.mem_filter.mp hx).1,b⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

/-- A full root supplies a single interval containing all guarded extensions
of length h+1. All of them are genuinely attained and still stuck. -/
theorem full_interval {x n h : ℕ} (hx : x ∈ roots n (h+1))
    (w : ℕ) (lo : 10^h ≤ w) (hi : w < 10^(h+1)) :
    10^(h+1)*x+w ∈ stuckAt (n+(h+1)) := by
  obtain ⟨s,all⟩ := Finset.mem_filter.mp hx
  obtain ⟨x0,bad⟩ := Finset.mem_filter.mp s
  have lt := Finset.mem_range.mp (Finset.mem_filter.mp x0).1
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,all w hi⟩,
    extend_stuck bad lo hi⟩
  have e := Nat.mul_le_mul_left (10^(h+1)) (show x+1 ≤ 10^n from lt)
  rw [Nat.mul_succ] at e
  rw [pow_add 10 n (h+1),mul_comm (10^n)]
  omega

def information (n : ℕ) := (n:ℝ)*Real.log 10 - Real.log (dictionary n).card

theorem info_ge (n : ℕ) : 0 ≤ information n := by
  have up : (dictionary n).card ≤ 10^n := by
    simpa [dictionary] using Finset.card_filter_le (Finset.range (10^n)) PrefixValue
  have p := dictionary_pos n
  have h := Real.log_le_log (by positivity : 0 < ((dictionary n).card:ℝ))
    (by exact_mod_cast up : ((dictionary n).card:ℝ) ≤ 10^n)
  rw [Real.log_pow] at h
  exact sub_nonneg.mpr h

theorem info_le (n : ℕ) : information n ≤ Real.log (300*((2:ℝ)*n+3)^2) := by
  let q := 2*n+3
  have low : 10^(2*q) ≤ 300*q^2*(dictionary (2*q)).card :=
    (size_bound (by unfold q;omega : 2 ≤ q) (show Odd q from ⟨n+1,by unfold q;omega⟩)).trans
      (Nat.mul_le_mul_left _ (Finset.card_le_card (level_in_dict _)))
  have cap := prefix_cap n (2*q-n)
  rw [Nat.add_sub_of_le (by unfold q;omega : n ≤ 2*q)] at cap
  have up : 10^n ≤ 300*q^2*(dictionary n).card := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 10^(2*q-n))
    rw [←pow_add,Nat.sub_add_cancel (by unfold q;omega : n ≤ 2*q)]
    exact low.trans (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ cap)
  have dp := dictionary_pos n
  have p : 0 < ((dictionary n).card:ℝ) := by positivity
  have h := Real.log_le_log (by positivity : (0:ℝ) < 10^n)
    (by exact_mod_cast up : (10:ℝ)^n ≤ 300*(q:ℝ)^2*(dictionary n).card)
  rw [Real.log_mul (by positivity) p.ne',Real.log_pow] at h
  unfold information
  have e : (q:ℝ)=2*n+3 := by unfold q;push_cast;rfl
  rw [←e]
  linarith

theorem info_charge (n h : ℕ) :
    9 * ((incomplete n h).card : ℝ) / (10^(h+1)*(dictionary n).card) ≤
      information (n+(h+1))-information n := by
  let A := ((dictionary n).card:ℝ)
  let D := ((dictionary (n+(h+1))).card:ℝ)
  have pa : 0 < A := by unfold A;exact_mod_cast dictionary_pos n
  have pd : 0 < D := by unfold D;exact_mod_cast dictionary_pos _
  have p : 0 < (10:ℝ)^(h+1)*A := by positivity
  have q : D+9*((incomplete n h).card:ℝ) ≤ 10^(h+1)*A := by
    unfold D A;exact_mod_cast missing_penalty n h
  have bound := Real.log_le_sub_one_of_pos (div_pos pd p)
  rw [Real.log_div pd.ne' p.ne',Real.log_mul (by positivity) pa.ne',Real.log_pow] at bound
  have e : 9*((incomplete n h).card:ℝ)/(10^(h+1)*A) ≤ 1-D/(10^(h+1)*A) := by
    rw [le_sub_iff_add_le,←add_div,div_le_iff₀ p];linarith
  refine e.trans ?_
  unfold information
  rw [Nat.cast_add]
  unfold D A at bound ⊢
  linarith

end
end Suffix303
#print axioms Suffix303.full_interval
#print axioms Suffix303.info_charge

namespace Suffix303
noncomputable section
open scoped Classical

theorem telescope (F : ℕ → ℝ) (N d : ℕ) :
    ∑ n ∈ Finset.range N, (F (n+d)-F n) =
      ∑ j ∈ Finset.range d, (F (N+j)-F j) := by
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  have e := Finset.sum_range_add F N d
  rw [Nat.add_comm N d, Finset.sum_range_add] at e
  simp only [Nat.add_comm d] at e
  linarith

/-- Uniform estimate on all missing suffixes of width h, with no
assumption on the truth or failure of the conjecture. -/
theorem total_incomplete (N h : ℕ) :
    ∑ n ∈ Finset.range N, ((incomplete n h).card:ℝ) / (dictionary n).card ≤
      ((10:ℝ)^(h+1)/9)*((h:ℝ)+1)*Real.log (300*(2*((N:ℝ)+h)+3)^2) := by
  let M := Real.log (300*(2*((N:ℝ)+h)+3)^2)
  have one (i : ℕ) :
      ((incomplete i h).card:ℝ)/(dictionary i).card ≤
        (10^(h+1)/9:ℝ) * (information (i+(h+1))-information i) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (info_charge i h) (by positivity : (0:ℝ) ≤ 10^(h+1)/9))
    have h1 : 0 < ((dictionary i).card:ℝ) := by exact_mod_cast dictionary_pos i
    apply le_of_eq
    field_simp
  have upper (j : ℕ) (hj : j ∈ Finset.range (h+1)) :
      information (N+j)-information j ≤ M := by
    have le : j ≤ h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    refine (sub_le_self _ (info_ge j)).trans ((info_le _).trans ?_)
    apply Real.log_le_log (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by push_cast;gcongr) 2) (by norm_num)
  refine (Finset.sum_le_sum (s:=Finset.range N) (fun i _ => one i)).trans ?_
  rw [←Finset.mul_sum,telescope,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have q := Finset.sum_le_card_nsmul (Finset.range (h+1)) _ M upper
  simpa only [Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,M] using q

/-- Bind every root failure to either a missing continuation, or an
attained number at which one-digit descent works. -/
theorem quiet_or_deficit {k n h : ℕ}
    (small : 4*tolerance k * (roots n h).card ≤ (dictionary n).card) :
    Quiet k n ∨ (dictionary n).card ≤ 2*(incomplete n 0).card ∨
      (dictionary n).card ≤ 4*tolerance k*(incomplete n h).card := by
  by_cases qu : Quiet k n
  · exact Or.inl qu
  right
  have sub : dictionary n ⊆ levels n ∪ incomplete n 0 := by
    intro x hx
    by_cases h : Complete x 0
    · have v : values x := by simpa using h 0 (by simp)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,v⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,h⟩)
  have none := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have f := roots_or_loss n h
  have p := Nat.mul_le_mul_left (4*tolerance k) f
  rw [mul_add, mul_assoc 4,mul_assoc 4,mul_assoc 4] at p
  rw [mul_assoc 4] at small
  unfold Quiet at qu
  rw [mul_assoc 4]
  omega
end
end Suffix303
#print axioms Suffix303.total_incomplete
