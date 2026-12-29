import Average

/-!
# Dilution of missing right truncations
Liuning Peng (Magicalliuning), with OpenAI Codex.
The dictionary keeps every ordinary prefix of an actual term, and zero.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

def PrefixValue (x : ℕ) : Prop :=
  ∃ z d : ℕ, values z ∧ z / 10^d = x

def dictionary (n : ℕ) := (Finset.range (10^n)).filter PrefixValue

theorem level_in_dict (n : ℕ) : levels n ⊆ dictionary n := by
  intro x h
  obtain ⟨e,q⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨e,x,0,q,by simp⟩

theorem parent_prefix {x : ℕ} (h : PrefixValue x) : PrefixValue (x/10) := by
  obtain ⟨z,d,hz,rfl⟩ := h
  exact ⟨z,d+1,hz,by rw [pow_succ,Nat.div_div_eq_div_mul]⟩

/-- The last digit before the suffix is nonzero, so it is itself a guard. -/
theorem parent_value {x : ℕ} (h : PrefixValue x) (nz : x%10 ≠ 0) : values (x/10) := by
  by_cases hx : x/10 = 0
  · exact Or.inl hx
  have xp : 0 < x/10 := by omega
  obtain ⟨z,d,hz,e⟩ := h
  let w := z%10^(d+1)
  have lo : 10^d ≤ w := by
    have h1 := Nat.mod_add_div z (10^d)
    have h2 := Nat.mod_add_div z (10^(d+1))
    rw [pow_succ] at h2
    have eq : z/(10^d*10) = x/10 := by rw [←Nat.div_div_eq_div_mul,e]
    rw [eq] at h2
    rw [e] at h1
    have h3 := Nat.mul_le_mul_left (10^d) (show 1 + 10*(x/10) ≤ x by omega)
    unfold w
    rw [pow_succ]
    rw [mul_add,mul_one,←mul_assoc] at h3
    omega
  have hi : w < 10^(d+1) := Nat.mod_lt _ (by positivity)
  have len : (Nat.digits 10 w).length = d+1 := by
    have u := (Nat.digits_length_le_iff (by decide : 1 < 10) w).mpr hi
    have l : ¬(Nat.digits 10 w).length ≤ d := fun t => lo.not_gt
        ((Nat.digits_length_le_iff (by decide : 1 < 10) w).mp t)
    omega
  have eq : z = appendBlock w (x/10) := by
    have h1 : z/10^(d+1) = x/10 := by rw [pow_succ,←Nat.div_div_eq_div_mul,e]
    unfold appendBlock word
    rw [List.length_reverse,len,←h1,Nat.add_comm]
    exact (Nat.mod_add_div _ _).symm
  have wp : 0 < w := lt_of_lt_of_le (by positivity) lo
  rcases hz with he|⟨i,hi⟩
  · unfold appendBlock at eq;omega
  obtain ⟨j,_,hj⟩ := append_earlier wp xp (hi.trans eq)
  exact Or.inr ⟨j,hj⟩

/-- Every dictionary word offers at most its zero child, with the nine
other children charged only to values that genuinely occur. -/
theorem prefix_price (n : ℕ) :
    (dictionary (n+1)).card ≤ (dictionary n).card + 9 * (levels n).card := by
  let Z := (dictionary n).image (fun x => 10*x)
  let C := ((Finset.range 9) ×ˢ levels n).image (fun z => z.1+1+10*z.2)
  have sub : dictionary (n+1) ⊆ Z ∪ C := by
    intro x hx
    obtain ⟨h,p⟩ := Finset.mem_filter.mp hx
    have b := Finset.mem_range.mp h
    have div : x/10 < 10^n := (Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr (by rwa [←pow_succ])
    by_cases nz : x%10 = 0
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x/10,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr div,parent_prefix p⟩,by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(x%10-1,x/10),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp;omega),
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr div,parent_value p nz⟩⟩,by dsimp;omega⟩)
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  exact Nat.add_le_add Finset.card_image_le
    (Finset.card_image_le.trans (by rw [Finset.card_product,Finset.card_range]))

theorem prefix_cap (n k : ℕ) :
    (dictionary (n+k)).card ≤ 10^k * (dictionary n).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := prefix_price (n+k)
    have sub := Finset.card_le_card (level_in_dict (n+k))
    rw [←Nat.add_assoc,pow_succ',mul_assoc]
    omega

/-- Width of the forbidden prefix m followed by 1. -/
def guardWidth (m : ℕ) := (Nat.digits 10 (1+10*m)).length
def tolerance (k : ℕ) := (2*10^k+1)*(k*10^k)*10
def Quiet (k n : ℕ) : Prop :=
  tolerance k * (stuckAt n).card ≤ (levels n).card

theorem eventual_gap {m : ℕ} (hm : 0 < m)
    (miss : ∀ i, 1 ≤ i → a i ≠ m) (n : ℕ)
    (q : Quiet (guardWidth m) (n+guardWidth m)) :
    2*(levels (n+guardWidth m)).card + (levels n).card ≤
      2*(10^(guardWidth m)*(levels n).card) := by
  let k := guardWidth m
  let D := 10^k
  let t := k*D
  have avoid (x : ℕ) (hx : values x) (eq : x/10^n = 1+10*m) : False := by
    obtain ⟨i,hi,e⟩ := prefix_from_quotient hm hx eq
    exact miss i hi e
  have bound : (levels (n+k)).card ≤ (D-1)*(levels n).card + t*(losses (n+k)).card :=
    BlockTransfer.missing_block values n k (1+10*m) (Nat.lt_base_pow_length_digits (by decide)) avoid
  change 2*(levels (n+k)).card + (levels n).card ≤ 2*(D*(levels n).card)
  have hpos : 0 < D := by unfold D; positivity
  have hmul : (D-1)*(levels n).card + (levels n).card = D*(levels n).card := by
    rw [← Nat.succ_mul, show (D-1).succ=D by omega]
  have final : (2*D+1)*t*(losses (n+k)).card ≤ (levels (n+k)).card := by
    refine (Nat.mul_le_mul_left ((2*D+1)*t) (loss_bound (n+k))).trans ?_
    rw [←mul_assoc]
    exact q
  by_contra! hg
  have small : (levels n).card < 2*(t*(losses (n+k)).card) := by omega
  have larger := Nat.mul_lt_mul_of_pos_left small hpos
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.mul_assoc 2 D,Nat.mul_assoc 2,
    Nat.mul_assoc D] at final
  rw [Nat.mul_left_comm D 2] at larger
  omega

theorem penalty {m : ℕ} (hm : 0 < m) (miss : ∀ i, 1 ≤ i → a i ≠ m)
    (n : ℕ) (q : Quiet (guardWidth m) (n+guardWidth m)) :
    (dictionary (n+guardWidth m+1)).card + (dictionary n).card ≤
      10^(guardWidth m+1) * (dictionary n).card := by
  let k := guardWidth m
  have a := eventual_gap hm miss n q
  have b := prefix_price (n+k)
  have c := prefix_cap n k
  have sub := Finset.card_le_card (level_in_dict n)
  have mono := Nat.mul_le_mul_right (2*10^k-1) sub
  have p : 0 < 10^k := by positivity
  have e (x : ℕ) : x*(2*10^k-1)+x = 2*(10^k*x) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    have le := Nat.mul_le_mul_left x (show 1 ≤ 2*10^k by omega)
    rw [mul_one] at le
    rw [Nat.sub_add_cancel le];ring
  have l := e (levels n).card
  have r := e (dictionary n).card
  change 2*(levels (n+k)).card + (levels n).card ≤ 2*(10^k*(levels n).card) at a
  change (dictionary (n+k+1)).card + (dictionary n).card ≤ 10^(k+1)*(dictionary n).card
  rw [pow_succ',mul_assoc]
  omega
end
end Suffix303
#print axioms Suffix303.prefix_price
#print axioms Suffix303.penalty
