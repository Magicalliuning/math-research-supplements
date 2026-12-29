import ZeroGaps
import SparseCost

/-!
# Local exclusions for isolated decimal orders
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/

namespace Sum301.Packing
open OMA.S_oeis_a301743 Crossings ZeroOrder

/-- Generalized local version of the cut obstruction in ZeroGaps. -/
structure Laws (a v : ℕ → ℕ) (r N : ℕ) : Prop where
  valid : Valid a
  guard : Guarded a r
  ord : ∀ i, Exact (a i) (v i)
  late : r ≤ N
  lead : ∀ n ≥ N, (digitStr a (n+1)).length < (digitStr (sums a) n).length

variable {a v : ℕ → ℕ} {r N M : ℕ}

theorem sort_pair {i : ℕ} (bound : i+1 < M) (solo : Single v M i) :
    ∃ l h, Pair i l h ∧ v l < v h := by
  rcases lt_trichotomy (v i) (v (i+1)) with h|h|h
  · exact ⟨i,i+1,Or.inl ⟨rfl,rfl⟩,h⟩
  · have := solo _ bound h;omega
  · exact ⟨i+1,i,Or.inr ⟨rfl,rfl⟩,h⟩

/-- The entire summand with fewer trailing zeroes has to be the prefix
at the cut. Thus the other summand is divisible by its decimal width. -/
theorem split_pair (H : Laws a v r N) {i l h : ℕ} (hi : N ≤ i)
    (p : Pair i l h) (lt : v l < v h) (solo : Single v M l)
    (limit : (digitStr (sums a) (i+1)).length < (digitStr a M).length) :
    10^(D (a l)).length ∣ a h ∧ ∃ j, i+1 < j ∧
      digitStr (sums a) (i+1) = digitStr a j ++ D (a l) ∧
      Inventory.Proper (a l) (a j) := by
  have low := low_sum (H.ord l) (H.ord h) lt
  have ml : i ≤ l ∧ l ≤ i+1 := by unfold Pair at p;omega
  have high := H.lead (i+1) (by omega)
  have long := (length_mono a (show r ≤ i+2 from H.late.trans (by omega))).trans_lt high
  obtain ⟨d,w,e,hd⟩ := starts (show 0 < sums a (i+1) from
    add_pos (H.valid.1 _) (H.valid.1 _))
  have cut : digitStr (sums a) (i+2) = digitStr (sums a) (i+1) ++ d::w := by
    rw [step (sums a) (i+1),e]
  obtain ⟨j,_,z,hz,hs,hp⟩ := read_cut H.guard H.valid long hd cut
  have lead : i+1 < j := by
    by_contra! small
    have le := length_mono a (show j+1 ≤ i+2 by omega)
    rw [step a j,List.length_append] at le
    have less : (D (a z)).length ≤ (D (a j)).length := by
      rcases hz.eq_or_lt with eq|lt
      · rw [eq]
      · exact (Inventory.proper_short (hp lt)).le
    change (digitStr a (i+2)).length < (digitStr (sums a) (i+1)).length at high
    rw [hs,List.length_append] at high
    omega
  have eq := hs
  rw [step (sums a) i,pair_sum p] at eq
  have o := preserved low (add_pos (H.valid.1 _) (H.valid.1 _)) (digitStr (sums a) i)
  rw [eq] at o
  have smallz : z < M := by
    by_contra! e
    have low' := length_mono a (e.trans hz)
    rw [hs,List.length_append] at limit
    omega
  have ez := solo z smallz (unique o (preserved (H.ord _) (H.valid.1 _) _))
  subst z
  exact ⟨separate _ _ eq,j,lead,hs,hp (by omega)⟩

theorem cannot_align (H : Laws a v r N) {i : ℕ} (hi : N < i) (before : Single v M (i-1)) (here : Single v M i)
    (limit : (digitStr (sums a) i).length < (digitStr a M).length) (k : ℕ) :
    digitStr (sums a) i ≠ digitStr a k := by
  cases i with
  | zero => omega
  | succ i =>
    have prev : Single v M i := before
    obtain ⟨l,h,p,lt⟩ := Sum301.Packing.sort_pair (by
      by_contra! bad
      have le := length_mono a bad
      have h := H.lead (i+1) hi.le
      have g := length_mono a (Nat.le_succ (i+1))
      exact (lt_of_lt_of_le limit (le.trans g)).not_ge h.le) prev
    have sl : Single v M l := by
      rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact prev
      · exact here
    obtain ⟨_,j,_,hs,pr⟩ := Sum301.Packing.split_pair H (by omega) p lt sl limit
    intro eq
    rw [hs] at eq
    have len := congrArg List.length eq
    rw [List.length_append] at len
    have short := Inventory.proper_short pr
    obtain ⟨d,w,he,_⟩ := starts (H.valid.1 l)
    have long : 0 < (D (a l)).length := by rw [he,List.length_cons];omega
    rcases le_or_gt k j with hk|hk
    · have := length_mono a hk;omega
    · have q := length_mono a (show j+1 ≤ k from hk)
      rw [step a j,List.length_append] at q;omega

/-- A late term with a late ancestor cannot be the more zero-divisible
summand. Otherwise the copied ancestor would align an entire sum boundary. -/
theorem high_forbidden (H : Laws a v r N) {i l h t : ℕ}
    (hi : N < i) (p : Pair i l h) (lt : v l < v h)
    (before : Single v M (i-1)) (here : Single v M i) (lower : Single v M l)
    (old : Single v M t) (anc : Inventory.Proper (a t) (a h))
    (limit : (digitStr (sums a) (i+1)).length < (digitStr a M).length) : False := by
  obtain ⟨d,w,hd,he⟩ := anc
  have div := (Sum301.Packing.split_pair H hi.le p lt lower limit).1
  obtain ⟨u,hu⟩ := keep (H.valid.1 h) he hd div
  have e : digitStr (sums a) (i+1) = (digitStr (sums a) i ++ D (a t)) ++ d::u := by
    rw [step (sums a) i,pair_sum p,hu,List.append_assoc]
  have len := (length_mono a (show r ≤ i+1 from H.late.trans (by omega))).trans_lt (H.lead i hi.le)
  obtain ⟨j,_,z,hz,eq,_⟩ := read_cut H.guard H.valid
    (show (digitStr a r).length < (digitStr (sums a) i ++ D (a t)).length by
      rw [List.length_append];omega) hd e
  have ltj : j < M := by
    by_contra! large
    have h := length_mono a large
    rw [e,eq,List.length_append,List.length_append] at limit
    omega
  have ht := preserved (H.ord t) (H.valid.1 t) (digitStr (sums a) i)
  rw [eq] at ht
  have ez := old z (hz.trans_lt ltj) (unique ht (preserved (H.ord _) (H.valid.1 _) _))
  subst z
  have small := (length_mono (sums a) (Nat.le_succ i)).trans_lt limit
  exact Sum301.Packing.cannot_align H hi before here small j (List.append_cancel_right eq)

end Sum301.Packing
