import Wide

/-!
# Recoverable compression of shifted tests into one prescribed residue
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
The side data have size bounded in terms of the odd modulus and
the normalized product bound, independently of the shift.
-/

namespace Odd266.Reflect
open OMA.S_oeis_a266191
open Classical

def mult (r : ℕ) := 2^(r+1)
def size (u r k : ℕ) := radius u ((r+1)+(k+3))
def cap (u : ℕ) := 4 * stride u

lemma full_size (u r k : ℕ) : 2 * size u r k = cap u * (mult r * 2^(k+3)) := by
  unfold size radius cap mult
  rw [pow_add 2 (r+1) (k+3)]
  ring

lemma special_width (u r k : ℕ) :
    2 * size u r k = 2^(width u + ((r+1)+(k+3)) + 2 + 1) := by
  unfold size
  rw [radius_pow, ← pow_succ']

noncomputable def wideSet (u r k : ℕ) :=
  let B := 2 * size u r k
  (Finset.range (mult r * B^2 + 1)).filter (fun z => IsFibbinary ((B+1)*z))

def readWord (D H t w : ℕ) :=
  undo t ((encode D w).1/H) ((encode D w).2/H)

def key (B J L z : ℕ) := ((high B z / J) % L, ((z%B) / J) % L)

/-- A passing representative with the prescribed residue, from which
the two middle pieces can be recovered with one of four tags. -/
lemma compress {u r k z : ℕ} (hu : Odd u) (d : ℕ) (hz : z ∈ wideSet u r k) :
    let D := size u r k
    ∃ w ∈ residuePass D u d, ∃ t < 4,
      readWord D (stride u) t w = key (2*D) (mult r) (2^(k+3)) z := by
  let D := size u r k
  let B := 2*D
  let J := mult r
  let L := 2^(k+3)
  have eB := special_width u r k
  have hp : 0 < B := by unfold B D; rw [eB];positivity
  have hdiv : J*L ∣ B := by
    unfold B D
    rw [full_size]
    exact dvd_mul_left _ _
  obtain ⟨hl,hf⟩ := Finset.mem_filter.mp hz
  have hsize : z ≤ J * B^2 := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  have hc := (high_bounds hp hsize).2.1
  obtain ⟨fb,fr,fa⟩ := certified eB hf
  have hfq := window_three (r := r) (k := k) (z := z) hdiv fr
  let c := (z%B+z/B)/B
  let s := z/B
  let b := z%B
  have fsc : IsFibbinary (s+c) := fa
  obtain ⟨ha,hb,he⟩ := one_error (r := r) hc fsc fb
  have fx := ((split_at (s+c) r).mp fsc).2.1
  have fy := ((split_at b r).mp fb).2.1
  obtain ⟨x,y,t,hx,hy,hs,hsz,ht,hrec⟩ :=
    repair (k := k) (L := L) rfl fx fy hfq ha hb he
  have hJ : 2 ≤ J := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)
  have hlt : y+x < 2 * 2^((r+1)+(k+3)) := by
    rw [pow_add 2 (r+1) (k+3)]
    have hu' := Nat.mul_le_mul_right L hJ
    change y+x < 2*(J*L)
    omega
  obtain ⟨p,⟨hp',hf'⟩,hr,h1,h2⟩ := insert hu _ d hx hy hs hlt
  refine ⟨decode D p,Finset.mem_filter.mpr ⟨sample_output hp',hf',hr⟩,t,ht,?_⟩
  change readWord D (stride u) t (decode D p) = _
  unfold readWord
  rw [encode_decode (D := D) hp'.2.1,h1,h2]
  exact hrec

def extras (B J L z : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((high B z % J, z%B%J), ((high B z / J) / L, (z%B/J) / L))

def tags (u r : ℕ) :=
  (Finset.range (mult r) ×ˢ Finset.range (mult r)) ×ˢ
    (Finset.range (2 * mult r * cap u + 1) ×ˢ Finset.range (cap u))

lemma extra_mem {u r k z : ℕ} (hz : z ∈ wideSet u r k) :
    extras (2 * size u r k) (mult r) (2^(k+3)) z ∈ tags u r := by
  let B := 2 * size u r k
  let J := mult r
  let L := 2^(k+3)
  have eB : B = cap u * (J*L) := full_size u r k
  have hp : 0 < B := by unfold B;rw [special_width];positivity
  have hj : 0 < J := by unfold J mult; positivity
  have hl : 0 < L := by unfold L; positivity
  have hsize : z ≤ J * B^2 := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hz).1)
  have hb : high B z ≤ 2*J*B := (high_bounds hp hsize).2.2
  have h₁ : high B z / J / L < 2 * J * cap u + 1 := by
    rw [Nat.div_div_eq_div_mul,Nat.div_lt_iff_lt_mul (Nat.mul_pos hj hl)]
    have e : (2*J*cap u+1)*(J*L) = 2*J*B+J*L := by rw [eB];ring
    rw [e]
    exact hb.trans_lt (Nat.lt_add_of_pos_right (Nat.mul_pos hj hl))
  have h₂ : z%B/J/L < cap u := by
    rw [Nat.div_div_eq_div_mul,Nat.div_lt_iff_lt_mul (Nat.mul_pos hj hl),← eB]
    exact Nat.mod_lt _ hp
  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt _ hj),Finset.mem_range.mpr (Nat.mod_lt _ hj)⟩,
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr h₁,Finset.mem_range.mpr h₂⟩⟩

lemma recover_all {B J L x y : ℕ} (hk : key B J L x = key B J L y)
    (he : extras B J L x = extras B J L y) : x = y := by
  have hx : high B x = high B y :=
    assemble (L := J) (congrArg (fun p => p.1.1) he)
      (assemble (L := L) (congrArg Prod.fst hk) (congrArg (fun p => p.2.1) he))
  have hy : x%B=y%B :=
    assemble (L := J) (congrArg (fun p => p.1.2) he)
      (assemble (L := L) (congrArg Prod.snd hk) (congrArg (fun p => p.2.2) he))
  exact high_recovers hx hy

/-- Every odd modulus receives a uniform fraction, on every sufficiently
large scale, for the whole size range used in A266191 R3. -/
theorem wide_count {u : ℕ} (hu : Odd u) (r k d : ℕ) :
    (wideSet u r k).card ≤
      (4 * (tags u r).card) * (residuePass (size u r k) u d).card := by
  let D := size u r k
  let E := extras (2*D) (mult r) (2^(k+3))
  let G := residuePass D u d
  have h (z : ℕ) (hz : z ∈ wideSet u r k) : ∃ w t : ℕ, w ∈ G ∧ t < 4 ∧
      readWord D (stride u) t w = key (2*D) (mult r) (2^(k+3)) z := by
    obtain ⟨w,hw,t,ht,he⟩ := compress hu d hz
    exact ⟨w,t,hw,ht,he⟩
  choose! w t hw ht he using h
  let T := (Finset.range 4 ×ˢ tags u r) ×ˢ G
  have hle : (wideSet u r k).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun z => ((t z,E z),w z))
    · intro z hz
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (ht z hz),extra_mem hz⟩,hw z hz⟩
    · intro x hx y hy hxy
      have ew : w x = w y := congrArg Prod.snd hxy
      have et : t x = t y := congrArg (fun p => p.1.1) hxy
      have ee : E x = E y := congrArg (fun p => p.1.2) hxy
      apply recover_all _ ee
      rw [← he x hx,← he y hy,ew,et]
  simpa only [T,Finset.card_product,Finset.card_range] using hle

end Odd266.Reflect
