import WindowHelper

/-!
# A single vanishing proportion criterion for A303462

Liuning Peng (Magicalliuning), with OpenAI Codex.
Uses the general leading-block theorem from A301743 on the actual value set
of A303462, with the required growth hypothesis supplied by High.lean.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

def Lost (x : ℕ) := ∃ d : ℕ, x < 10^(d+1) ∧ ¬values (x % 10^d)

/-- No less expensive representative retaining the lower d digits.
This excludes powers of ten and any other case with zero remainder. -/
def Stuck (x : ℕ) :=
  ∃ d : ℕ, 10^d ≤ x ∧ x < 10^(d+1) ∧ 0 < x%10^d ∧
    ∀ y < x, y%10^d = x%10^d → ¬ values y

def losses (n : ℕ) := (levels n).filter Lost
def stuckAt (n : ℕ) := (levels n).filter Stuck

/-- A failed deletion maps to a failed descent. Remembering the deleted
digit recovers the source, with no record of the scale needed. -/
theorem loss_bound (n : ℕ) : (losses n).card ≤ 10 * (stuckAt n).card := by
  let restore (c : ℕ × ℕ) :=
    let d := Nat.log 10 c.2
    c.2%10^d + 10^d*c.1
  let keys := Finset.range 10 ×ˢ stuckAt n
  have sub : losses n ⊆ keys.image restore := by
    intro x hx
    obtain ⟨hx,d,upper,miss⟩ := Finset.mem_filter.mp hx
    obtain ⟨xs,hx⟩ := Finset.mem_filter.mp hx
    have small := Finset.mem_range.mp xs
    have nz : 0 < x%10^d := Nat.pos_of_ne_zero fun h => miss (Or.inl h)
    let P := fun y : ℕ => values y ∧ y%10^d = x%10^d
    have ex : ∃ y, P y := ⟨x,hx,rfl⟩
    let y := Nat.find ex
    have h : P y := Nat.find_spec ex
    have le : y ≤ x := Nat.find_min' ex (m:=x) ⟨hx,rfl⟩
    have hi : y < 10^(d+1) := le.trans_lt upper
    have lo : 10^d ≤ y := by
      by_contra! t
      have e : y = x%10^d := (Nat.mod_eq_of_lt t).symm.trans h.2
      exact miss (e ▸ h.1)
    have pow : 0 < 10^d := by positivity
    have log : Nat.log 10 y = d := (Nat.log_eq_iff (.inr ⟨by decide,by omega⟩)).mpr ⟨lo,hi⟩
    have sy : y ∈ stuckAt n := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (le.trans_lt small),h.1⟩,d,lo,hi,h.2.symm ▸ nz,?_⟩
      intro z zlt ez vz
      exact zlt.not_ge (Nat.find_min' ex (m:=z) ⟨vz,ez.trans h.2⟩)
    have digit : x / 10^d < 10 :=
      (Nat.div_lt_iff_lt_mul pow).mpr (by rwa [←pow_succ'])
    refine Finset.mem_image.mpr ⟨(x/10^d,y),Finset.mem_product.mpr ⟨Finset.mem_range.mpr digit,sy⟩,?_⟩
    change y%10^(Nat.log 10 y)+10^(Nat.log 10 y)*(x/10^d)=x
    rw [log,h.2,Nat.mod_add_div]
  exact (Finset.card_le_card sub).trans
    (Finset.card_image_le.trans (by rw [Finset.card_product,Finset.card_range]))

theorem prefix_from_quotient {m x n : ℕ} (hm : 0 < m) (hx : values x)
    (q : x / 10^n = 1 + 10*m) : ∃ i, 1 ≤ i ∧ a i = m := by
  let z := x%10^n + 10^n
  have h := Nat.mod_lt x (show 0 < 10^n by positivity)
  have lo : 10^n ≤ z := by unfold z;omega
  have hi : z < 10^(n+1) := by unfold z;rw [pow_succ];omega
  have dl : (Nat.digits 10 z).length = n+1 := by
    have u := (Nat.digits_length_le_iff (by decide : 1 < 10) z).mpr hi
    have l : ¬(Nat.digits 10 z).length ≤ n := fun t => lo.not_gt ((Nat.digits_length_le_iff (by decide : 1 < 10) z).mp t)
    omega
  have eq : x = appendBlock z m := by
    have e := Nat.mod_add_div x (10^n)
    rw [q] at e
    unfold appendBlock word
    rw [List.length_reverse,dl,pow_succ]
    unfold z
    linarith
  have zp : 0 < z := lt_of_lt_of_le (by positivity) lo
  rcases hx with he|⟨i,e⟩
  · unfold appendBlock at eq;omega
  obtain ⟨j,_,hj⟩ := append_earlier zp hm (e.trans eq)
  exact ⟨j+1,by omega,hj⟩

theorem sparse_shift (sparse : ∀ L : ℕ, ∃ N, ∀ n ≥ N,
    L * (losses n).card ≤ (levels n).card) : OMA.R_oeis_a303462_R1.H2 := by
  intro m hm
  let p := 1+10*m
  let k := (Nat.digits 10 p).length
  have kp : 0 < k := List.length_pos_iff.mpr
    (Nat.digits_ne_nil_iff_ne_zero.mpr (by unfold p;omega))
  have bp : p < 10^k := Nat.lt_base_pow_length_digits (by decide)
  obtain ⟨n,_,x,hx,eq⟩ := BlockTransfer.leading_block values growth sparse k p kp bp 0
  exact prefix_from_quotient hm hx eq

/-- Counting by value below powers of ten, it suffices for descent to
hold outside a vanishing fraction of the attained set. -/
theorem average_iff : OMA.R_oeis_a303462_R1.H2 ↔
    ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (stuckAt n).card ≤ (levels n).card := by
  constructor
  · intro full L
    refine ⟨0,fun n _ => ?_⟩
    have empty : stuckAt n = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨_,d,lo,_,nz,miss⟩ := Finset.mem_filter.mp hx
      have r := Nat.mod_lt x (show 0 < 10^d by positivity)
      obtain ⟨_|i,hi,e⟩ := full _ nz
      · omega
      exact miss _ (r.trans_le lo) (Nat.mod_eq_of_lt r) (.inr ⟨i,e⟩)
    simp [empty]
  · intro h
    apply sparse_shift
    intro L
    obtain ⟨N,e⟩ := h (L*10)
    refine ⟨N,fun n hn => ?_⟩
    exact (Nat.mul_le_mul_left L (loss_bound n)).trans (by rw [←mul_assoc];exact e n hn)
end
end Suffix303
#print axioms Suffix303.loss_bound
#print axioms Suffix303.average_iff
