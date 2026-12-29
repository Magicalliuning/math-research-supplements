import CutSync

/-!
# Eventual uniqueness of zero counts would skip at least every other boundary
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/

namespace Sum301.ZeroOrder
open OMA.S_oeis_a301743 Crossings

structure Regime (a v : ℕ → ℕ) (r N : ℕ) : Prop where
  valid : Valid a
  guard : Guarded a r
  ord : ∀ i, Exact (a i) (v i)
  unique : ∀ i ≥ N, ∀ j, v i = v j → i = j
  late : r ≤ N
  lead : ∀ n ≥ N, (digitStr a (n+1)).length < (digitStr (sums a) n).length

variable {a v : ℕ → ℕ} {r N : ℕ}

def Pair (i l h : ℕ) := (l=i ∧ h=i+1) ∨ (l=i+1 ∧ h=i)

theorem sort_pair (H : Regime a v r N) {i : ℕ} (hi : N ≤ i) :
    ∃ l h, Pair i l h ∧ v l < v h := by
  rcases lt_trichotomy (v i) (v (i+1)) with h|h|h
  · exact ⟨i,i+1,Or.inl ⟨rfl,rfl⟩,h⟩
  · have := H.unique i hi _ h;omega
  · exact ⟨i+1,i,Or.inr ⟨rfl,rfl⟩,h⟩

theorem pair_sum {i l h : ℕ} (p : Pair i l h) : sums a i = a l + a h := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact Nat.add_comm _ _

/-- The entire summand with fewer trailing zeroes has to be the prefix
at the cut. Thus the other summand is divisible by its decimal width. -/
theorem split_pair (H : Regime a v r N) {i l h : ℕ} (hi : N ≤ i)
    (p : Pair i l h) (lt : v l < v h) :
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
    have hw := len_mono (show a z ≤ a z from le_rfl)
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
  have ez := H.unique l (hi.trans ml.1) z (unique o (preserved (H.ord _) (H.valid.1 _) _))
  subst z
  exact ⟨separate _ _ eq,j,lead,hs,hp (by omega)⟩

theorem cannot_align (H : Regime a v r N) {i : ℕ} (hi : N < i) (k : ℕ) :
    digitStr (sums a) i ≠ digitStr a k := by
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨l,h,p,lt⟩ := sort_pair H (show N ≤ i by omega)
    obtain ⟨_,j,_,hs,pr⟩ := split_pair H (by omega) p lt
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
theorem high_forbidden (H : Regime a v r N) {i l h t : ℕ}
    (hi : N < i) (p : Pair i l h) (lt : v l < v h)
    (late : N ≤ t) (anc : Inventory.Proper (a t) (a h)) : False := by
  obtain ⟨d,w,hd,he⟩ := anc
  have div := (split_pair H hi.le p lt).1
  obtain ⟨u,hu⟩ := keep (H.valid.1 h) he hd div
  have e : digitStr (sums a) (i+1) = (digitStr (sums a) i ++ D (a t)) ++ d::u := by
    rw [step (sums a) i,pair_sum p,hu,List.append_assoc]
  have len := (length_mono a (show r ≤ i+1 from H.late.trans (by omega))).trans_lt (H.lead i hi.le)
  obtain ⟨j,hj⟩ := pin H.guard H.valid v H.ord (H.unique t late) len hd e
  exact cannot_align H hi j hj

end Sum301.ZeroOrder
