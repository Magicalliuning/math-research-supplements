import PackedProduct
import PackedEdges

/-!
One exact natural multiplication checks every rooted recurrence.
The certificate source is arbitrary. The optional routine guess
uses rank truncation, and its correctness is not assumed anywhere.
-/

open Finset SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.RootDP.Words
open Masks

variable {n : ℕ} {w : Fin n → ℕ} {l : List (Fin n)} {r : Fin n} {b d : ℕ}
variable {L : List (Fin n × Fin n)}

def validate (d b : ℕ) (u : List ℕ) (pairs : List (ℕ × ℕ)) (cert : ℕ) : Bool :=
  let units := support d u 0 0
  let a := cert &&& ((base b - 1)*units)
  let p := bulk d u false pairs
  let q := bulk d u true pairs
  (((a*p) &&& ((base d - 1)*units)) == q) && (2*lane d a u.sum == lane d q u.sum)

private def climb (d k mask p q : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 =>
    let a := climb d k mask p q i
    let next := q - (((p-1)*a) &&& mask)
    next &&& (pos d ((i+2)*2^k) - 1)

def guess (d : ℕ) (u : List ℕ) (pairs : List (ℕ × ℕ)) : ℕ :=
  climb d u.length ((base d - 1)*support d u 0 0)
    (bulk d u false pairs) (bulk d u true pairs) u.length

private lemma capped (hw : Function.Injective w) (hn : l.Nodup)
    (hl : l.toFinset = univ.erase r) (hz : w r = 0)
    (hr : rankTest w (2^l.length) 1 l = true) (hbd : b ≤ d) (hd : 0 < d)
    (cert : ℕ) :
    cert &&& ((base b - 1)*support d (l.map w) 0 0) =
      pack d l.toFinset.powerset (code w)
        (fun S => lane d cert (code w S) &&& (base b - 1)) := by
  have hfit : ∀ _S ∈ l.toFinset.powerset, (base b - 1)*1 < base d := by
    intro _ _
    have hle : base b ≤ base d := Nat.pow_le_pow_right (by decide : 0 < 2) hbd
    have := base_pos b
    omega
  rw [units hw hn hl hz, pack_scale, select hd (keys_injective hn hr) hfit]
  simp only [mul_one]

private lemma read_cap (hw : Function.Injective w) (hn : l.Nodup)
    (hl : l.toFinset = univ.erase r) (hz : w r = 0)
    (hr : rankTest w (2^l.length) 1 l = true) {S : Finset (Fin n)}
    (hs : S ∈ l.toFinset.powerset) (d : ℕ) :
    lane d ((base d - 1)*support d (l.map w) 0 0) (code w S) = base d - 1 := by
  have hfit : ∀ _S ∈ l.toFinset.powerset, (base d - 1)*1 < base d := by
    intro _ _
    have := base_pos d
    omega
  rw [units hw hn hl hz, pack_scale, read (keys_injective hn hr) hfit hs, mul_one]

theorem sound (hlst : L.Nodup) (ho : ∀ p ∈ L, p.1 < p.2)
    (hw : Function.Injective w) (hn : l.Nodup) (hl : l.toFinset = univ.erase r)
    (hz : w r = 0) (hr : rankTest w (2^l.length) 1 l = true)
    (hb : L.length < b) (hd : l.length+l.length+(b+b) < d) (cert : ℕ)
    (hc : validate d b (l.map w) (pairsOf w L) cert = true) :
    IsHalfConnected (listed L.toFinset) := by
  let G := listed L.toFinset
  let v := fun S => lane d cert (code w S) &&& (base b - 1)
  let t := fun S => value w L S
  let u := fun S => value w L (insert r S)
  let I := l.toFinset.powerset
  have hbd : b ≤ d := by omega
  have hd0 : 0 < d := by omega
  have hld : L.length < d := by omega
  have hv : ∀ S ∈ I, v S < 2^b := by
    intro S _
    have hi : v S ≤ base b - 1 := Nat.and_le_right
    have hp := base_pos b
    change v S < base b
    omega
  have hvd : ∀ S ∈ I, v S < base d := fun S hs =>
    lt_of_lt_of_le (hv S hs) (Nat.pow_le_pow_right (by decide : 0 < 2) hbd)
  have ht : ∀ S ∈ I, t S < 2^b := fun S _ => value_lt _ S hb
  have hu : ∀ S ∈ I, u S < base d := fun S _ => value_lt _ _ hld
  have hi := keys_injective hn hr
  have hp : bulk d (l.map w) false (pairsOf w L) = pack d I (code w) t :=
    bulk_spec hw hn hl hz hr hld false
  have hq : bulk d (l.map w) true (pairsOf w L) = pack d I (code w) u :=
    bulk_spec hw hn hl hz hr hld true
  unfold validate at hc
  dsimp only at hc
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, capped hw hn hl hz hr hbd hd0,
    hp, hq] at hc
  obtain ⟨hall, hfull⟩ := hc
  have conv : ∀ S ⊆ univ.erase r,
      (∑ X ∈ S.powerset, v X * 2 ^ (inside G (S \ X)).edgeSet.ncard) =
        2 ^ (inside G (insert r S)).edgeSet.ncard := by
    intro S hs
    rw [← hl] at hs
    have hm := mem_powerset.mpr hs
    have ha := congrArg (fun a => lane d a (code w S)) hall
    rw [lane_and, read_cap hw hn hl hz hr hm, read hi hu hm] at ha
    have hmask (z : ℕ) : lane d z (code w S) &&& (base d - 1) = lane d z (code w S) :=
      Nat.and_two_pow_sub_one_of_lt_two_pow (Nat.mod_lt _ (base_pos d))
    rw [hmask, product_lane hn hr hd hv ht hs] at ha
    simpa only [u, t, value_exact hlst ho hw, G] using ha
  have hc := count_from_convolution G r v conv
  have idx : (l.map w).sum = code w l.toFinset := (List.sum_toFinset w hn).symm
  have hm : l.toFinset ∈ I := mem_powerset.mpr (Subset.refl _)
  rw [idx, read hi hvd hm, read hi hu hm] at hfull
  change 2 * v l.toFinset = value w L (insert r l.toFinset) at hfull
  rw [hl, hc, insert_erase (mem_univ r), value_exact hlst ho hw, inside_full] at hfull
  exact hfull

def auto (l : List (Fin n)) (w : Fin n → ℕ) (L : List (Fin n × Fin n)) : Bool :=
  let b := L.length + 1
  let d := width l.length b
  let u := l.map w
  let pairs := pairsOf w L
  validate d b u pairs (guess d u pairs)

theorem auto_sound (hlst : L.Nodup) (ho : ∀ p ∈ L, p.1 < p.2)
    (hw : Function.Injective w) (hn : l.Nodup) (hl : l.toFinset = univ.erase r)
    (hz : w r = 0) (hr : rankTest w (2^l.length) 1 l = true)
    (hc : auto l w L = true) : IsHalfConnected (listed L.toFinset) := by
  let b := L.length + 1
  let d := width l.length b
  exact sound (d := d) (b := b) hlst ho hw hn hl hz hr (Nat.lt_succ_self _)
    (Nat.lt_succ_self _) (guess d (l.map w) (pairsOf w L)) hc

#print axioms sound
#print axioms auto_sound

end OMA.S_half_connected_spanning_subgraphs.RootDP.Words
