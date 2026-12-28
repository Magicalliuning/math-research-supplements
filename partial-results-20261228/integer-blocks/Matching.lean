import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Integer multisets for the path construction.
Displacements and the paired extension follow the formulation of @lania980
in the public note on equal sums and adjacent part sizes.
Written with OpenAI Codex.
-/
open Finset
namespace DenewadePair

abbrev Bag := Multiset ℕ

def seq (f : ℕ → ℕ) (q : ℕ) : Bag := ∑ i ∈ range q, ({f i} : Bag)

def stretch (a n : ℕ) : Bag := seq (fun i => a+i) n

def alt (a n : ℕ) : Bag := seq (fun i => a+2*i) n

def pad (n : ℕ) : Bag := seq (fun _ => 0) n

def Both (A B C : Bag) : Prop :=
  ∃ s : Multiset (ℕ × ℕ), s.map Prod.fst = A ∧ s.map Prod.snd = B ∧
    s.map (fun p => p.1+p.2) = C

def Path (M R : ℕ) (W : Bag) : Prop :=
  ∃ z, Both (stretch 0 M) (W + pad z) (stretch R M)

theorem seq_eq {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    seq f n = seq g n :=
  sum_congr rfl (fun i hi => by rw [h i (mem_range.mp hi)])

theorem seq_flip {n : ℕ} {f : ℕ → ℕ} :
    seq (fun i => f (n-1-i)) n = seq f n :=
  sum_range_reflect (fun i => ({f i} : Bag)) n

theorem seq_bij {n : ℕ} {g : ℕ → ℕ}
    (hb : ∀ i < n, g i < n)
    (hi : ∀ i < n, ∀ j < n, g i = g j → i = j) (f : ℕ → ℕ) :
    seq (fun i => f (g i)) n = seq f n := by
  have hij : Set.InjOn g (range n : Finset ℕ) := fun i hi' j hj =>
    hi _ (mem_range.mp hi') _ (mem_range.mp hj)
  have hs : (range n).image g ⊆ range n := by
    intro i h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (hb j (mem_range.mp hj))
  have he := eq_of_subset_of_card_le hs (card_image_of_injOn hij).ge
  unfold seq
  conv_rhs => rw [← he,sum_image hij]

theorem seq_cat (f : ℕ → ℕ) (a b : ℕ) :
    seq f (a+b) = seq f a + seq (fun i => f (a+i)) b :=
  sum_range_add (fun i => ({f i} : Bag)) a b

theorem cat (a b c : ℕ) :
    stretch a b + stretch (a+b) c = stretch a (b+c) := by
  simp only [stretch,seq_cat,add_assoc]

theorem single (a : ℕ) : stretch a 1 = ({a} : Bag) := by simp [stretch,seq]

theorem nil (a : ℕ) : stretch a 0 = 0 := by simp [stretch,seq]

theorem pad_add (a b : ℕ) : pad a + pad b = pad (a+b) := by rw [pad,pad,pad,seq_cat]

theorem pad_zero : pad 0 = 0 := by simp [pad,seq]

theorem alt_cat (a b c : ℕ) : alt a b + alt (a+2*b) c = alt a (b+c) := by
  simp only [alt,seq_cat,Nat.left_distrib,add_assoc]

theorem interleave (a n : ℕ) :
    alt a n + alt (a+1) n = stretch a (2*n) := by
  induction n with
  | zero => simp [alt,stretch,seq]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega,← cat,← ih]
    have ha (b : ℕ) : alt b (n+1) = alt b n + {b+2*n} := by
      simp only [alt,seq,sum_range_succ]
    rw [ha,ha,show stretch (a+2*n) 2 = ({a+2*n} : Bag) + {a+2*n+1} by
      rw [show (2:ℕ)=1+1 from rfl,← cat,single,single],show a+1+2*n=a+2*n+1 by omega]
    ac_rfl

theorem Both.add {A B C A' B' C' : Bag} (h : Both A B C) (h' : Both A' B' C') :
    Both (A+A') (B+B') (C+C') := by
  obtain ⟨s,rfl,rfl,rfl⟩ := h
  obtain ⟨t,rfl,rfl,rfl⟩ := h'
  exact ⟨s+t,by simp,by simp,by simp⟩

theorem Both.card {A B C : Bag} (h : Both A B C) : A.card = B.card := by
  obtain ⟨s,rfl,rfl,rfl⟩ := h
  simp

theorem Both.of_seq (n : ℕ) (f g h : ℕ → ℕ) (he : ∀ i < n, f i+g i=h i) :
    Both (seq f n) (seq g n) (seq h n) := by
  induction n with
  | zero => exact ⟨0,by simp [seq],by simp [seq],by simp [seq]⟩
  | succ n ih =>
    have hl := ih fun i hi => he i (by omega)
    have hs : Both ({f n} : Bag) {g n} {h n} :=
      ⟨{(f n,g n)},by simp,by simp,by simp [he n (by omega)]⟩
    simp only [seq,sum_range_succ]
    exact hl.add hs

theorem Both.shift {A B C : Bag} (h : Both A B C) (z : ℕ) :
    Both (A.map (z+·)) B (C.map (z+·)) := by
  obtain ⟨s,rfl,rfl,rfl⟩ := h
  refine ⟨s.map (fun p => (z+p.1,p.2)),?_,?_,?_⟩
  · simp
  · simp
  · simp [add_assoc]

theorem shift_stretch (a b n : ℕ) :
    (stretch a n).map (b+·) = stretch (b+a) n := by
  induction n with
  | zero => simp [nil]
  | succ n ih =>
    rw [← cat,← cat (b+a),single,single,Multiset.map_add,ih]
    simp [add_assoc]

theorem shift_run {A : Bag} {a b n : ℕ} (h : Both (stretch a n) A (stretch b n)) (z : ℕ) :
    Both (stretch (z+a) n) A (stretch (z+b) n) := by
  have he := h.shift z
  rwa [shift_stretch,shift_stretch] at he

theorem fill (a n : ℕ) : Both (stretch a n) (pad n) (stretch a n) :=
  Both.of_seq n (fun i => a+i) (fun _ => 0) (fun i => a+i) (fun _ _ => by omega)

theorem seq_size (f : ℕ → ℕ) (n : ℕ) : (seq f n).card = n := by
  simp [seq,Multiset.card_sum]

theorem Path.bound {M R H : ℕ} (h : Path M R (stretch 1 H)) : H ≤ M := by
  obtain ⟨z,h⟩ := h
  have he := h.card
  simp only [stretch,pad,seq_size,Multiset.card_add] at he
  omega

theorem Path.chain {M R N : ℕ} {U V : Bag} (h : Path M R U) (h' : Path N R V) :
    Path (M+N) R (U+V) := by
  obtain ⟨z,h⟩ := h
  obtain ⟨w,h'⟩ := h'
  have hh := h.add (shift_run h' M)
  have h0 : stretch 0 M + stretch (M+0) N = stretch 0 (M+N) := by
    simpa using cat 0 M N
  rw [h0,add_comm M R,cat R M N] at hh
  refine ⟨z+w,?_⟩
  rw [← pad_add,add_add_add_comm]
  exact hh

end DenewadePair
