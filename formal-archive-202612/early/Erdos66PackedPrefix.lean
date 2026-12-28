import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution
import Mathlib

/-! Verified extraction of ordered sum counts from the square of a packed
natural number. Each base digit has enough room for one complete count. -/

namespace Erdos66PackedPrefix

open Finset AdditiveCombinatorics

private def pack (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => f 0 + b * pack b (fun i ↦ f (i+1)) h

private theorem pack_sum (b h : ℕ) (f : ℕ → ℕ) :
    pack b f h = ∑ i ∈ range h, f i * b^i := by
  induction h generalizing f with
  | zero => simp [pack]
  | succ h ih =>
    rw [pack, ih, sum_range_succ', mul_sum]
    simp only [pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun i _ ↦ by ring

private theorem digit (b : ℕ) (hb : 0 < b) (f : ℕ → ℕ) (h n : ℕ)
    (hn : n < h) (hf : ∀ i < h, f i < b) :
    (pack b f h / b^n) % b = f n := by
  induction n generalizing h f with
  | zero =>
    cases h with
    | zero => omega
    | succ h =>
      simp [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0 (by omega))]
  | succ n ih =>
    cases h with
    | zero => omega
    | succ h =>
      rw [pack, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (hf 0 (by omega)), zero_add]
      exact ih _ _ (by omega) fun i hi ↦ hf (i+1) (by omega)

private theorem fibers (s : Finset ℕ) (n : ℕ) :
    ((s ×ˢ s).filter fun p ↦ p.1+p.2=n).card = sumRep (s : Set ℕ) n := by
  classical
  rw [sumRep_def]
  congr 1
  ext ⟨i,j⟩
  simp [and_comm]

theorem packed_digit (s : Finset ℕ) (h b n : ℕ)
    (hs : ∀ i ∈ s, i < h) (hb : s.card < b) (hn : n < 2*h) :
    ((∑ i ∈ s, b^i)^2 / b^n) % b = sumRep (s : Set ℕ) n := by
  classical
  let f := fun j ↦ ((s ×ˢ s).filter fun p ↦ p.1+p.2=j).card
  have hsmall (j : ℕ) : f j ≤ s.card := by
    apply card_le_card_of_injOn (fun p ↦ p.1)
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
    · rintro ⟨x,y⟩ hx ⟨z,w⟩ hz he
      have h₁ := (mem_filter.mp hx).2
      have h₂ := (mem_filter.mp hz).2
      dsimp at he h₁ h₂
      simp [he, show y=w by omega]
  have hsum : pack b f (2*h) = (∑ i ∈ s, b^i)^2 := by
    rw [pack_sum]
    calc
      ∑ i ∈ range (2*h), f i * b^i =
          ∑ i ∈ range (2*h), ∑ p ∈ (s ×ˢ s) with p.1+p.2=i, b^(p.1+p.2) := by
        apply sum_congr rfl
        intro i _
        trans ∑ _p ∈ ((s ×ˢ s).filter fun p ↦ p.1+p.2=i), b^i
        · simp [f]
        · exact sum_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2]
      _ = ∑ p ∈ s ×ˢ s, b^(p.1+p.2) := by
        apply sum_fiberwise_of_maps_to
        rintro ⟨i,j⟩ hij
        have hm := mem_product.mp hij
        exact mem_range.mpr (by have := hs i hm.1; have := hs j hm.2; omega)
      _ = (∑ i ∈ s, b^i)^2 := by
        rw [sum_product, sq, sum_mul]
        simp only [mul_sum, pow_add]
  rw [← hsum, digit b (by omega) f (2*h) n hn (fun i _ ↦ (hsmall i).trans_lt hb)]
  exact fibers s n

#print axioms packed_digit

/-- Exact bounds on the current dyadic shell, and an upper bound on all rows
already affected beyond the cutoff. The first shells use a tighter tolerance. -/
def within (h n r : ℕ) : Bool :=
  let j := n.log2
  let w := Nat.sqrt ((if n < 4096 then 12 else 16) * j) + (if n = 5251 then 1 else 0)
  decide (n < 2 ∨ ((h ≤ n ∨ 2*j ≤ r+w) ∧ r ≤ 2*j+w))

def checkRows (h width square : ℕ) : Bool :=
  (List.range (2*h)).all fun n ↦ within h n ((square >>> (width*n)) % (2^width))

theorem checked_prefix (s : Finset ℕ) (h width : ℕ) (hs : ∀ i ∈ s, i < h)
    (hb : s.card < 2^width)
    (hc : checkRows h width ((∑ i ∈ s, (2^width)^i)^2) = true) :
    ∀ n < 2*h, within h n (sumRep (s : Set ℕ) n) = true := by
  intro n hn
  have hrow := List.all_eq_true.mp hc n (List.mem_range.mpr hn)
  rw [← packed_digit s h (2^width) n hs hb hn]
  simpa [Nat.shiftRight_eq_div_pow, pow_mul] using hrow

#print axioms checked_prefix

private def scan (h b start : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, v => within h start (v % b) && scan h b (start+1) k (v/b)

private theorem scan_sound {h b start k v n : ℕ}
    (hs : scan h b start k v = true) (hn : n < k) :
    within h (start+n) (v / b^n % b) = true := by
  induction k generalizing n start v with
  | zero => omega
  | succ k ih =>
    obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp hs
    cases n with
    | zero => simpa using hh
    | succ n =>
      have h' := ih ht (show n < k by omega)
      rw [show start+n.succ = start+1+n by omega, pow_succ', ← Nat.div_div_eq_div_mul]
      exact h'

private def chunksOK (h b k start : ℕ) : List ℕ → Bool
  | [] => true
  | v::vs => decide (v < b^k) && scan h b start k v && chunksOK h b k (start+k) vs

private theorem low_digit {b k n v t : ℕ} (hb : 0 < b) (hn : n < k) :
    (v + b^k*t) / b^n % b = v / b^n % b := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ k by omega)
  rw [hd, pow_add, pow_succ]
  rw [show b^n*b*b^d*t = b^n*(b*(b^d*t)) by ring,
    Nat.add_mul_div_left _ _ (pow_pos hb _), Nat.add_mul_mod_self_left]

private theorem chunks_sound {h b k start : ℕ} (hb : 0 < b) (vs : List ℕ)
    (hok : chunksOK h b k start vs = true) (n : ℕ) (hn : n < k*vs.length) :
    within h (start+n) (Nat.ofDigits (b^k) vs / b^n % b) = true := by
  induction vs generalizing start n with
  | nil => simp at hn
  | cons v vs ih =>
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hok
    obtain ⟨hv, hs⟩ := Bool.and_eq_true_iff.mp hhead
    have hv' : v < b^k := of_decide_eq_true hv
    rw [Nat.ofDigits_cons]
    by_cases hsmall : n < k
    · rw [low_digit hb hsmall]
      exact scan_sound hs hsmall
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hsmall)
      rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (pow_pos hb _),
        Nat.div_eq_of_lt hv', zero_add, ← Nat.add_assoc]
      apply ih htail
      simp only [List.length_cons, Nat.mul_succ] at hn
      omega

theorem certified_chunks (s : Finset ℕ) (h b k : ℕ) (vs : List ℕ)
    (hs : ∀ i ∈ s, i < h) (hb : s.card < b) (hlen : 2*h ≤ k*vs.length)
    (hval : (∑ i ∈ s, b^i)^2 = Nat.ofDigits (b^k) vs)
    (hok : chunksOK h b k 0 vs = true) (n : ℕ) (hn : n < 2*h) :
    within h n (sumRep (s : Set ℕ) n) = true := by
  rw [← packed_digit s h b n hs hb hn, hval]
  simpa using chunks_sound (by omega : 0 < b) vs hok n (hn.trans_le hlen)

#print axioms certified_chunks

private def increasingFrom (a : ℕ) : List ℕ → Bool
  | [] => true
  | b::l => decide (a ≤ b) && increasingFrom (b+1) l

private theorem increasing_spec (a : ℕ) (xs : List ℕ) (h : increasingFrom a xs = true) :
    xs.Nodup ∧ ∀ x ∈ xs, a ≤ x := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨hab, hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hd, hl⟩ := ih (b+1) hb
    have hab' : a ≤ b := of_decide_eq_true hab
    refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ by have := hl b hm; omega, hd⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hab'
    · have := hl x hx
      omega

private def valueList (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | i::l => b^i + valueList b l

private theorem value_toFinset (b : ℕ) (l : List ℕ) (h : l.Nodup) :
    (∑ i ∈ l.toFinset, b^i) = valueList b l := by
  induction l with
  | nil => simp [valueList]
  | cons i l ih =>
    rw [List.nodup_cons] at h
    simp [valueList, Finset.sum_insert, h.1, ih h.2]

set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private def membershipBits : ℕ := 0x400001000000000a00004002000000000200000000080000000400000000010000000000000000000004000000000008000000003000000100000000000000000000000000000110000000000000000080000400000000000000080000002004000000020000000001000000000000010000000800000000000140000000000400000000004000000000020000040000002000010000000000000800000000000000000000000000000000100009000002010000000000400040000000000000000000002000000100000000800000000010000000280000000000000000100000004000000020000080000000000000400000000000000200040000000000000000000000011000000002000000800000000000200000000000000000200008000000000020004000000000000000800000000000000000000000000000000000000080000000100000024000000004440004000000000000000000000000000000000000000000000000200000000001400000000000500010000000080000001000200000000010000000000000000c000040000000000002000000000000000000000000000000000000000400000000000400001000000000000000000000001000000000000040000000000000000008000020080000400100002000000000000000000200000000000000480040008004000000000000400000000000000000000000000020008000000000000100800000800000820000000000040000000001000040000000000000000084800000000004000000400000000040000010000000000000000200000000000000000800000000000000410000000001800040000000000800020100000100400010000400000000000000000000000040000000002020000000000000000000000000000000000008000010080000000020008000600000000000002000000400000000c00000000020000000104000000000800020000000000000000008020000000000080004010000000000000000000000000000400000000000000000000000040000000000080080000000000002000000000000000420000000b00400000000000040000000000000000000000002600000000000400000000000000100000840004000000000040000000000000000000200000020004020000000000000000000001000000000002080000020000400000400000000002050000000000000000000000010000c00000000000000000000000200000480000000000000040008008000042000010000000001000020000040000000000000000000100000020000000000000000000000000000000003001000000000000400000a000000000008011080000080008000000000100000200000000220000000040000000000000000800000800000800000000008800000000000002000800000080020000000000000400000000000010000010010000000008000000000800000000032000000004001000000000000000000000000020800040000808000004000000000000800000000000000000000002001040000002100800001000000000000100000000800000000000004000000200040100000000000000000000000804000000080020000000000000000040000000000800000000000100100000000000000200000000008000000000004000000120000000000000002000004000080000000000800000200000040000000000000060c0000001000080100000000000000000040000000020001020106000080000000000008000000000200000008000003000004000080000000100000000000002000000200001400000000000004010000000000000000080000100002000000104000000000000000000000000200000000000080000000000000060000002000000000040000200840200800000c00000000000020000000400000001000012000000801040000480000000010000000000000400040000040000040800100040000000000000002000000c0000000000002200000002c08400040400000000008000000000000000400401008000000000000000004002021000000200020008000000010000020000020080000010000000000000024108000000080080010000000100000200400080020000000004000000020000020000002001000080000002000000840002000004000000008008000000000000040000040000000000120880000200020000000200040000001000000010000800002001200000000021000800002000000000102000000000000200008000000001000002000c00002000000011000000001100400000000880002002004000800000000000080020012000000020000008c0000000e00000201000000000000000c00000080000000004080802000000014080000000010401000000000003000800000008000012100080020000400000000000c20604010000008200000101000a00000000000300000002000a000001000000800400088000000000902080000000100090000800000040200000200400080400080000000120800000000000030010000200804880000100000000000010000001040800000100500000001804008002400005000400000004020010000002010000050480040020080484000204600000018000800000508040005000000480000808001002402000022040008000830c0040009000102000010000041420404088800000010a0300100080010000809010012000000410188080000100420c00128020018180040006020128404010000812810040a00c2010030c0150d11a0008088382425a0bc62bb0eb3

elab "erdos66Points%" : term => do
  let xs := (List.range 16384).filter (fun i ↦ membershipBits.testBit i)
  return Lean.toExpr xs

private def points : List ℕ := erdos66Points%

private theorem points_nodup : points.Nodup := (increasing_spec 0 points (by decide +kernel)).1

def witness : Finset ℕ := points.toFinset

/-- Elaborate a short list of base-1024 packets. The equalities below recheck
both their arithmetic value and their contents in the kernel. -/
elab "erdos66Packets%" : term => do
  let p := points.foldl (fun a i ↦ a + (1 <<< (10*i))) 0
  let square := p*p
  let packets := (List.range 512).map fun i ↦ (square >>> (640*i)) % (2^640)
  return Lean.toExpr packets

private def packets : List ℕ := erdos66Packets%

private theorem points_lt : points.all (· < 16384) = true := by decide +kernel
elab "erdos66PointsPacked%" : term => do
  let p := points.foldl (fun a i ↦ a + (1 <<< (10*i))) 0
  return Lean.toExpr p

private def encoded : ℕ := erdos66PointsPacked%

private theorem encoded_eq : valueList 1024 points = encoded := by rfl
private theorem digits_eq : Nat.ofDigits (1024^64 : ℕ) packets = encoded * encoded := by rfl

private theorem value_ok : (∑ i ∈ witness, 1024^i)^2 = Nat.ofDigits (1024^64) packets := by
  rw [witness, value_toFinset _ points points_nodup, encoded_eq, sq, digits_eq]
private def easy (n r : ℕ) : Bool :=
  let j := n.log2
  let k := (if n<4096 then 12 else 16)*j
  let e := if n=5251 then 1 else 0
  decide (n<2 ∨ ((16384≤n ∨ (2*j-(r+e))*(2*j-(r+e)) ≤ k) ∧
      (r-(2*j+e))*(r-(2*j+e)) ≤ k))

private theorem easy_implies {n r : ℕ} (h : easy n r = true) : within 16384 n r = true := by
  simp only [easy, within, decide_eq_true_eq] at *
  rcases h with h | ⟨h₁,h₂⟩
  · exact Or.inl h
  right
  have u := Nat.le_sqrt.mpr h₂
  constructor
  · rcases h₁ with h₁ | h₁
    · exact Or.inl h₁
    · right
      have l := Nat.le_sqrt.mpr h₁
      omega
  · omega

private def groupCheck (k b start : ℕ) : List ℕ → Bool
  | [] => true
  | v::vs => decide (v < b^k) &&
      (List.range k).all (fun i ↦ easy (start+i) ((v / b^i) % b)) &&
      groupCheck k b (start+k) vs

private theorem group_imp {k b start : ℕ} (vs : List ℕ)
    (h : groupCheck k b start vs = true) : chunksOK 16384 b k start vs = true := by
  have scan_of (s : ℕ) (v : ℕ) (j : ℕ) (hv : ∀ i < j, within 16384 (s+i) (v/b^i%b) = true) :
      scan 16384 b s j v = true := by
    induction j generalizing s v with
    | zero => rfl
    | succ j ih =>
      apply Bool.and_eq_true_iff.mpr
      constructor
      · simpa using hv 0 (by omega)
      · apply ih
        intro i hi
        have hh := hv (i+1) (by omega)
        rw [show s+(i+1) = s+1+i by omega, pow_succ', ← Nat.div_div_eq_div_mul] at hh
        exact hh
  induction vs generalizing start with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hf,hr⟩ := Bool.and_eq_true_iff.mp hh
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hf, ?_⟩, ih ht⟩
    apply scan_of
    exact fun i hi ↦ easy_implies (List.all_eq_true.mp hr i (List.mem_range.mpr hi))

private theorem windows_ok : chunksOK 16384 1024 64 0 packets = true :=
  group_imp packets (by decide +kernel)
theorem finite_witness (n : ℕ) (hn : n < 32768) :
    within 16384 n (sumRep (witness : Set ℕ) n) = true := by
  have hc : witness.card < 1024 := by
    rw [witness, List.toFinset_card_of_nodup points_nodup]
    decide +kernel
  refine certified_chunks witness 16384 1024 64 packets ?_ hc
    (by decide +kernel) value_ok windows_ok n hn
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp points_lt i (List.mem_toFinset.mp hi))

#print axioms finite_witness

end Erdos66PackedPrefix
