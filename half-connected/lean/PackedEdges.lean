import WordPacking
import RankedKeys

/-!
Produce all 2^e(S) in one word. Start with one in each legal lane,
and double every lane containing both endpoints of the next edge.
The mask of an edge is a product of independent two-term factors.
-/
open Finset SimpleGraph

namespace OMA.S_half_connected_spanning_subgraphs.RootDP.Words
open Masks

variable {n : ℕ} {w : Fin n → ℕ} {l : List (Fin n)} {r : Fin n} {d : ℕ}
variable {L : List (Fin n × Fin n)}

def support (d : ℕ) (u : List ℕ) (x y : ℕ) : ℕ :=
  (u.map fun i => pos d i + if i = x ∨ i = y then 0 else 1).prod

def edgeMask (d : ℕ) (u : List ℕ) (rooted : Bool) (x y : ℕ) : ℕ :=
  if rooted = true ∨ (x ≠ 0 ∧ y ≠ 0) then (base d - 1) * support d u x y else 0

def bulk (d : ℕ) (u : List ℕ) (rooted : Bool) : List (ℕ × ℕ) → ℕ
  | [] => support d u 0 0
  | (x,y) :: tail =>
    let z := bulk d u rooted tail
    z + (z &&& edgeMask d u rooted x y)

def chosen (rooted : Bool) (r : Fin n) (S : Finset (Fin n)) :=
  if rooted then insert r S else S

noncomputable def value (w : Fin n → ℕ) (L : List (Fin n × Fin n))
    (S : Finset (Fin n)) : ℕ :=
  2 ^ raw (pairsOf w L) (S.toList.map w)

theorem value_exact (hn : L.Nodup) (ho : ∀ p ∈ L, p.1 < p.2)
    (hw : Function.Injective w) (S : Finset (Fin n)) :
    value w L S = 2 ^ (inside (listed L.toFinset) S).edgeSet.ncard := by
  unfold value
  rw [raw_spec hn ho hw, Finset.toList_toFinset, edgeList_correct]

theorem value_lt (w : Fin n → ℕ) (S : Finset (Fin n)) (hd : L.length < d) :
    value w L S < base d := by
  unfold value base
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  refine lt_of_le_of_lt ?_ hd
  unfold raw
  exact le_trans (List.length_filter_le _ _) (by simp [pairsOf])

private lemma factor (hw : Function.Injective w) (hl : l.toFinset = univ.erase r)
    (x y : Fin n) (S : Finset (Fin n)) :
    (∏ i ∈ l.toFinset \ S, if w i = w x ∨ w i = w y then (0:ℕ) else 1) =
    if x ∈ insert r S ∧ y ∈ insert r S then 1 else 0 := by
  have hxy (i : Fin n) : i ∈ l.toFinset \ S ↔ i ∉ insert r S := by
    rw [hl]
    simp [mem_sdiff, not_or]
  by_cases h : x ∈ insert r S ∧ y ∈ insert r S
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro i hi
    apply if_neg
    rintro (he | he)
    · exact (hxy i).mp hi ((hw he).symm ▸ h.1)
    · exact (hxy i).mp hi ((hw he).symm ▸ h.2)
  · rw [if_neg h]
    by_cases hx : x ∈ insert r S
    · have hy : y ∉ insert r S := fun hy => h ⟨hx,hy⟩
      exact Finset.prod_eq_zero ((hxy y).mpr hy) (if_pos (Or.inr rfl))
    · exact Finset.prod_eq_zero ((hxy x).mpr hx) (if_pos (Or.inl rfl))

lemma support_spec (hw : Function.Injective w) (hn : l.Nodup)
    (hl : l.toFinset = univ.erase r) (x y : Fin n) (d : ℕ) :
    support d (l.map w) (w x) (w y) =
    pack d l.toFinset.powerset (code w)
      (fun S => if x ∈ insert r S ∧ y ∈ insert r S then 1 else 0) := by
  let g := fun i : Fin n => if w i = w x ∨ w i = w y then (0:ℕ) else 1
  have he : support d (l.map w) (w x) (w y) =
      ∏ i ∈ l.toFinset, (pos d (w i) + g i) := by
    rw [List.prod_toFinset _ hn, support, List.map_map]
    rfl
  rw [he, Finset.prod_add, pack]
  refine Finset.sum_congr rfl ?_
  intro S _
  have hf : (∏ i ∈ l.toFinset \ S, g i) =
      if x ∈ insert r S ∧ y ∈ insert r S then 1 else 0 :=
    factor hw hl x y S
  rw [hf, mul_comm]
  simp only [pos_eq, code, Finset.prod_pow_eq_pow_sum]

theorem units (hw : Function.Injective w) (hn : l.Nodup)
    (hl : l.toFinset = univ.erase r) (hz : w r = 0) (d : ℕ) :
    support d (l.map w) 0 0 =
      pack d l.toFinset.powerset (code w) (fun _ => 1) := by
  simpa only [hz, mem_insert_self, and_self, if_true] using support_spec hw hn hl r r d

private lemma mask_spec (hw : Function.Injective w) (hn : l.Nodup)
    (hl : l.toFinset = univ.erase r) (hz : w r = 0)
    (x y : Fin n) (d : ℕ) (p : Bool) :
    edgeMask d (l.map w) p (w x) (w y) =
    pack d l.toFinset.powerset (code w) (fun S =>
      if x ∈ chosen p r S ∧ y ∈ chosen p r S then base d - 1 else 0) := by
  have hx : w x = 0 ↔ x = r := by rw [← hz]; exact hw.eq_iff
  have hy : w y = 0 ↔ y = r := by rw [← hz]; exact hw.eq_iff
  unfold edgeMask
  by_cases h : p = true ∨ w x ≠ 0 ∧ w y ≠ 0
  · rw [if_pos h, support_spec hw hn hl, pack_scale, pack, pack]
    refine Finset.sum_congr rfl ?_
    intro S _
    rcases h with hp | ⟨x0,y0⟩
    · simp [chosen, hp]
    · have xr : x ≠ r := mt hx.mpr x0
      have yr : y ≠ r := mt hy.mpr y0
      cases p <;> simp [chosen, xr, yr]
  · rw [if_neg h, pack]
    symm
    apply Finset.sum_eq_zero
    intro S hs
    have hnr : r ∉ S := by
      intro hm
      have hh := mem_powerset.mp hs hm
      rw [hl] at hh
      exact notMem_erase _ _ hh
    have hp : p = false := by
      cases p
      · rfl
      · exact (h (Or.inl rfl)).elim
    have hb : ¬(x ∈ chosen p r S ∧ y ∈ chosen p r S) := by
      simp only [chosen, hp, Bool.false_eq_true, if_false]
      intro hmem
      apply h
      exact Or.inr ⟨fun he => hnr ((hx.mp he) ▸ hmem.1),
        fun he => hnr ((hy.mp he) ▸ hmem.2)⟩
    rw [if_neg hb, zero_mul]

private lemma value_cons (hw : Function.Injective w) (x y : Fin n)
    (L : List (Fin n × Fin n)) (S : Finset (Fin n)) :
    value w ((x,y)::L) S =
    if x ∈ S ∧ y ∈ S then value w L S + value w L S else value w L S := by
  unfold value raw pairsOf
  simp only [List.map_cons, List.filter_cons, Bool.and_eq_true, List.contains_iff_mem,
    List.mem_map_of_injective hw, Finset.mem_toList]
  split
  · rw [List.length_cons, pow_succ, mul_two]
  · rfl

theorem bulk_spec (hw : Function.Injective w) (hn : l.Nodup)
    (hl : l.toFinset = univ.erase r) (hz : w r = 0)
    (hr : rankTest w (2^l.length) 1 l = true)
    (hd : L.length < d) (p : Bool) :
    bulk d (l.map w) p (pairsOf w L) =
      pack d l.toFinset.powerset (code w) (fun S => value w L (chosen p r S)) := by
  induction L with
  | nil =>
    simp [pairsOf, bulk, units hw hn hl hz, value, raw]
  | cons a L ih =>
    obtain ⟨x,y⟩ := a
    have hld : L.length < d := Nat.lt_trans (Nat.lt_succ_self _) hd
    have hd0 : 0 < d := Nat.zero_lt_of_lt hld
    let v := fun S => value w L (chosen p r S)
    let m := fun S => if x ∈ chosen p r S ∧ y ∈ chosen p r S then base d - 1 else 0
    have hv : ∀ S ∈ l.toFinset.powerset, v S < base d :=
      fun _ _ => value_lt _ _ hld
    have hm : ∀ S ∈ l.toFinset.powerset, m S < base d := by
      intro S _
      have := base_pos d
      unfold m
      split <;> omega
    have hi := keys_injective hn hr
    change bulk d (l.map w) p ((w x, w y)::pairsOf w L) = _
    rw [bulk, ih hld, mask_spec hw hn hl hz, select hd0 hi hm, pack_add, pack, pack]
    refine Finset.sum_congr rfl ?_
    intro S hs
    change (v S + (lane d (pack d l.toFinset.powerset (code w) v) (code w S) &&& m S)) *
      base d ^ code w S = value w ((x,y) :: L) (chosen p r S) * base d ^ code w S
    rw [read hi hv hs, value_cons hw]
    have he : v S &&& (base d - 1) = v S :=
      Nat.and_two_pow_sub_one_of_lt_two_pow (hv S hs)
    by_cases h : x ∈ chosen p r S ∧ y ∈ chosen p r S
    · rw [if_pos h]
      unfold m
      rw [if_pos h, he]
    · rw [if_neg h]
      unfold m
      rw [if_neg h, Nat.and_zero, add_zero]

#print axioms value_exact
#print axioms bulk_spec

end OMA.S_half_connected_spanning_subgraphs.RootDP.Words
