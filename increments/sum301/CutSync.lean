import ZeroOrder
import Opportunities

/-!
# Synchronization at a terminal zero count used only once
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace Sum301.ZeroOrder
open Crossings OMA.S_oeis_a301743

theorem length_mono (a : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) :
    (digitStr a m).length ≤ (digitStr a n).length :=
  (Inventory.tape_order a h).length_le

theorem normal {x : ℕ} (hp : 0<x) {u v : List ℕ} (hu : u≠[])
    (e : D x = u++v) : D (V u) = u := by
  have hd : ∀ t ∈ u.reverse, t < 10 := by
    intro t ht
    have hm : t ∈ D x := by rw [e];exact List.mem_append_left _ (List.mem_reverse.mp ht)
    exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hm)
  have good : ∀ t, u ≠ 0::t := by
    intro t eq
    obtain ⟨d,r,hr,h⟩ := starts hp
    rw [e,eq] at hr
    exact h (List.cons.inj hr).1.symm
  unfold D V
  rw [Nat.digits_ofDigits 10 (by decide) _ hd ?_,List.reverse_reverse]
  intro hn
  cases u with
  | nil => contradiction
  | cons d s =>
    rw [List.getLast_eq_head_reverse hn]
    have he : d ≠ 0 := fun h => good s (by rw [h])
    simpa using he

/-- At an arbitrary sum-stream position before a nonzero digit,
the part since the preceding term boundary is an actual word.
The preceding boundary is strict, even when U ends on a boundary. -/
theorem read_cut {a : ℕ → ℕ} {r : ℕ} (guard : Guarded a r)
    (ha : Valid a) {U : List ℕ} (long : (digitStr a r).length < U.length)
    {m d : ℕ} {v : List ℕ} (hd : d≠0)
    (future : digitStr (sums a) m = U ++ d::v) :
    ∃ j ≥ r, ∃ l ≤ j, U = digitStr a j ++ D (a l) ∧
      (l < j → Inventory.Proper (a l) (a j)) := by
  have ex : ∃ n, U.length ≤ (digitStr a n).length :=
    ⟨_,total_length ha.1 _⟩
  have least := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero =>
    rw [he] at least
    have h := length_mono a (Nat.zero_le r)
    omega
  | succ j =>
    rw [he] at least
    have before := lt_of_not_ge (Nat.find_min ex (show j < Nat.find ex by omega))
    have jr : r ≤ j := by
      by_contra! h
      have := length_mono a (show j+1 ≤ r from h)
      omega
    have comp : digitStr a (j+1) <+: U ++ d::v ∨ U ++ d::v <+: digitStr a (j+1) := by
      rw [←future]; exact ha.2.2 _ _
    have uPre : U <+: digitStr a (j+1) := by
      rcases comp with h|h
      · rcases List.prefix_or_prefix_of_prefix (List.prefix_append U (d::v)) h with hh|hh
        · exact hh
        · rw [hh.eq_of_length (le_antisymm hh.length_le least)]
      · exact (List.prefix_append _ _).trans h
    rcases least.eq_or_lt with e|strict
    · exact ⟨j,jr,j,le_rfl,(uPre.eq_of_length e).trans (step a j),fun h => (lt_irrefl _ h).elim⟩
    have up : U ++ [d] <+: digitStr a (j+1) := by
      rcases comp with h|h
      · have hs : U++[d] <+: U++d::v := ⟨v,by simp⟩
        rcases List.prefix_or_prefix_of_prefix hs h with hh|hh
        · exact hh
        · have h' := hh.length_le
          rw [hh.eq_of_length (le_antisymm h' (by simp;omega))]
      · exact List.IsPrefix.trans ⟨v,by simp⟩ h
    have old : digitStr a j <+: U := by
      rcases List.prefix_or_prefix_of_prefix (Inventory.tape_order a (Nat.le_succ j)) uPre with h|h
      · exact h
      · exact (before.not_ge h.length_le).elim
    obtain ⟨w,hw⟩ := old
    obtain ⟨y,hy⟩ := up
    have hwne : w ≠ [] := by
      intro h;rw [h,List.append_nil] at hw
      exact before.ne (congrArg List.length hw)
    rw [←hw,step a j] at hy
    simp only [List.append_assoc,List.singleton_append] at hy
    have word : D (a j) = w ++ d::y := (List.append_cancel_left hy).symm
    have eq := normal (ha.1 j) hwne word
    have pos := (prefix_value (ha.1 j) hwne word).1
    have ev : D (a j) = D (V w) ++ d::y := by rw [eq,word]
    obtain ⟨l,hl,he⟩ := guard j jr _ _ _ pos hd ev
    exact ⟨j,jr,l,hl.le,by rw [he,eq,hw],fun _ => ⟨d,y,hd,by rw [he,ev]⟩⟩

/-- A once-only terminal zero count pins the starting boundary
of every copy of its whole word before a nonzero digit. -/
theorem pin {a : ℕ → ℕ} {r : ℕ} (guard : Guarded a r) (ha : Valid a)
    (v : ℕ → ℕ) (ord : ∀ i, Exact (a i) (v i))
    {i : ℕ} (un : ∀ l, v i = v l → i=l)
    {U : List ℕ} (long : (digitStr a r).length < U.length)
    {m d : ℕ} {w : List ℕ} (hd : d≠0)
    (future : digitStr (sums a) m = (U ++ D (a i)) ++ d::w) :
    ∃ j, U = digitStr a j := by
  obtain ⟨j,_,l,_,eq,_⟩ := read_cut guard ha
    (show (digitStr a r).length < (U ++ D (a i)).length by rw [List.length_append];omega) hd future
  have hi := preserved (ord i) (ha.1 i) U
  rw [eq] at hi
  have he := un l (unique hi (preserved (ord l) (ha.1 l) _))
  subst l
  exact ⟨j,List.append_cancel_right eq⟩

end Sum301.ZeroOrder
