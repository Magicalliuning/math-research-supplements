import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Equal sums before fixing cardinalities. Liuning Peng, with OpenAI Codex.
Pairing high values with their complements follows the discussion by
@Alex-Bouchet on the Left to Solve parent board, note 3261366.
Even targets admit a further descent by folding the half-sum packets.
-/
open Finset
namespace PositiveBlocks
abbrev Bag := Multiset ℕ

inductive Pack (c : ℕ) : Bag → Prop
  | empty : Pack c 0
  | cons {B R : Bag} : B.sum = c → Pack c R → Pack c (B+R)

variable {c m n K : ℕ} {X Y : Bag}

theorem Pack.single (h : X.sum = c) : Pack c X := by
  simpa using (Pack.cons h Pack.empty)

theorem Pack.add (x : Pack c X) (y : Pack c Y) : Pack c (X+Y) := by
  induction x with
  | empty => simpa using y
  | cons h _ ih => rw [add_assoc]; exact .cons h ih

theorem Pack.copies (x : Pack c X) (r : ℕ) : Pack c (r • X) := by
  induction r with
  | zero => simpa using (Pack.empty (c:=c))
  | succ r ih => rw [succ_nsmul]; exact ih.add x

theorem Pack.batch {α : Type} (s : Finset α) (f : α → Bag) (h : ∀ i ∈ s, Pack c (f i)) :
    Pack c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact .empty
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Pack.divides (x : Pack c X) : c ∣ X.sum := by
  induction x with
  | empty => simp
  | cons h _ ih => rw [Multiset.sum_add,h]; exact dvd_add (dvd_refl _) ih

theorem Pack.index (x : Pack c X) (pos : 0 < c) (tot : X.sum = c*m) :
    ∃ B : Fin m → Bag, (∀ i, (B i).sum = c) ∧ ∑ i, B i = X := by
  induction x generalizing m with
  | empty =>
    have me : m = 0 := by simp [pos.ne'] at tot; exact tot
    subst m
    exact ⟨fun _ => 0,fun i => Fin.elim0 i,by simp⟩
  | @cons B R h _ ih =>
    rw [Multiset.sum_add,h] at tot
    cases m with
    | zero => simp at tot; omega
    | succ m =>
      rw [Nat.mul_succ] at tot
      obtain ⟨f,hf,e⟩ := ih (m:=m) (by omega)
      refine ⟨Fin.cons B f,?_,?_⟩
      · intro i
        exact Fin.cases (by simpa using h) (fun j => by simpa using hf j) i
      · rw [Fin.sum_univ_succ]; simp [e]

theorem Pack.fold (pos : 0 < c) (x : Pack c X) (h : c+c ∣ X.sum) : Pack (c+c) X := by
  obtain ⟨r,hr⟩ := h
  induction r generalizing X with
  | zero =>
    cases x with
    | empty => exact .empty
    | cons hx _ => rw [Multiset.sum_add,hx,mul_zero] at hr; omega
  | succ r ih =>
    rw [Nat.mul_succ] at hr
    cases x with
    | empty => simp at hr; omega
    | @cons B R hb rest =>
      rw [Multiset.sum_add,hb] at hr
      cases rest with
      | empty => simp at hr; omega
      | @cons D T hd rem =>
        rw [Multiset.sum_add,hd] at hr
        rw [← add_assoc]
        exact .cons (by rw [Multiset.sum_add,hb,hd]) (ih rem (by omega))

def band (k : ℕ) (y : ℕ → ℕ) : Bag :=
  ∑ i ∈ range k, Multiset.replicate (y (i+1)) (i+1)

def Down (k : ℕ) (y : ℕ → ℕ) : Prop :=
  ∀ i j, 1 ≤ i → i ≤ j → j ≤ k → y j ≤ y i

def Core (c : ℕ) : Prop :=
  ∀ k : ℕ, 2*k < c → ∀ y : ℕ → ℕ, Down k y → c ∣ (band k y).sum → Pack c (band k y)

def All (c : ℕ) : Prop :=
  ∀ y : ℕ → ℕ, Down c y → c ∣ (band c y).sum → Pack c (band c y)

lemma truncate {k l : ℕ} (y : ℕ → ℕ) (kl : k ≤ l) :
    ∃ z, (Down k y → Down l z) ∧ band l z = band k y := by
  let z := fun i => if i ≤ k then y i else 0
  refine ⟨z,?_,?_⟩
  · intro hy i j hi ij _
    dsimp [z]
    split_ifs <;> first | omega | exact hy i j hi ij (by omega)
  · unfold band
    rw [← sum_subset (range_mono kl) (f := fun i => Multiset.replicate (z (i+1)) (i+1)) (by
      intro i _ ni
      simp only [mem_range] at ni
      simp [z,show ¬ i+1 ≤ k by omega])]
    exact sum_congr rfl fun i hi => by simp [z,show i+1 ≤ k from mem_range.mp hi]

lemma All.small (h : All c) (hk : K ≤ c) (y : ℕ → ℕ) (hy : Down K y)
    (dv : c ∣ (band K y).sum) : Pack c (band K y) := by
  obtain ⟨z,d,e⟩ := truncate y hk
  rw [← e] at dv ⊢
  exact h z (d hy) dv

lemma paired {k : ℕ} (y : ℕ → ℕ) (hy : Down c y) (hc : 2*k < c) :
    ∃ (z : ℕ → ℕ) (B : Bag), Down k z ∧ Pack c B ∧
      band c y = band k z + (∑ i ∈ range (c-1-k-k),
        Multiset.replicate (y (k+i+1)) (k+i+1)) + B := by
  let z := fun i => y i - y (c-i)
  let f := fun i => Multiset.replicate (y (c-(i+1))) (i+1) +
    Multiset.replicate (y (c-(i+1))) (c-(i+1))
  let R := Multiset.replicate (y c) c
  refine ⟨z,(∑ i ∈ range k, f i) + R,?_,?_,?_⟩
  · intro i j hi ij jk
    have a := hy i j hi ij (by omega)
    have b := hy (c-j) (c-i) (by omega) (by omega) (by omega)
    unfold z; omega
  · apply Pack.add
    · apply Pack.batch
      intro i hi
      have := mem_range.mp hi
      have e : Pack c (({i+1} : Bag) + {c-(i+1)}) :=
        .single (by rw [Multiset.sum_add,Multiset.sum_singleton,Multiset.sum_singleton]; omega)
      simpa only [nsmul_add,Multiset.nsmul_singleton] using e.copies (y (c-(i+1)))
    · simpa only [Multiset.nsmul_singleton] using
        (Pack.single (X:=({c} : Bag)) (c:=c) (by simp)).copies (y c)
  · let g := fun i => Multiset.replicate (y (i+1)) (i+1)
    have eq : band c y = (∑ i ∈ range k, g i) +
        (∑ i ∈ range (c-1-k-k), g (k+i)) +
        (∑ i ∈ range k, g (c-1-k+i)) + R := by
      have ac : c = ((k+(c-1-k-k))+k)+1 := by omega
      change ∑ i ∈ range c, g i = _
      conv_lhs => rw [ac, sum_range_succ, sum_range_add, sum_range_add]
      rw [show k+(c-1-k-k) = c-1-k by omega,show c-1-k+k = c-1 by omega]
      simp only [g,show c-1+1 = c by omega,R]
    have both : (∑ i ∈ range k, g i) + (∑ i ∈ range k, g (c-1-k+i)) =
        band k z + (∑ i ∈ range k, f i) := by
      rw [← sum_range_reflect (fun i => g (c-1-k+i)) k]
      unfold band
      rw [← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      have le := hy (i+1) (c-(i+1)) (by omega) (by omega) (by omega)
      unfold f g z
      rw [show c-1-k+(k-1-i)+1 = c-(i+1) by omega,← add_assoc,
        ← Multiset.replicate_add,Nat.sub_add_cancel le]
    rw [eq]
    change _ = band k z + (∑ i ∈ range (c-1-k-k), g (k+i)) + _
    conv_lhs => rw [add_right_comm (∑ i ∈ range k, g i),both]
    ac_rfl

theorem odd_target {d : ℕ} (h : Core (2*d+1)) : All (2*d+1) := by
  intro y hy dv
  obtain ⟨z,B,hz,hB,e⟩ := paired (k:=d) y hy (by omega)
  rw [show 2*d+1-1-d-d = 0 by omega,range_zero,sum_empty,add_zero] at e
  rw [e] at dv ⊢
  rw [Multiset.sum_add] at dv
  exact (h d (by omega) z hz ((Nat.dvd_add_iff_left hB.divides).mpr dv)).add hB

theorem even_target {d : ℕ} (hd : 0 < d) (h : All d) : All (d+d) := by
  intro y hy dv
  obtain ⟨z,B,hz,hB,e⟩ := paired (k:=d-1) y hy (by omega)
  rw [show d+d-1-(d-1)-(d-1) = 1 by omega,sum_range_one,Nat.add_zero,
    Nat.sub_add_cancel hd] at e
  rw [e] at dv ⊢
  rw [Multiset.sum_add] at dv
  have all := (Nat.dvd_add_iff_left hB.divides).mpr dv
  have mid : Pack d (Multiset.replicate (y d) d) := by
    simpa only [Multiset.nsmul_singleton] using
      (Pack.single (X:=({d} : Bag)) (c:=d) (by simp)).copies (y d)
  have half := dvd_trans (dvd_add (dvd_refl d) (dvd_refl d)) all
  rw [Multiset.sum_add] at half
  have fine := h.small (Nat.sub_le d 1) z hz ((Nat.dvd_add_iff_left mid.divides).mpr half)
  exact ((fine.add mid).fold hd all).add hB

theorem powers (c : ℕ) (pos : 0 < c) (h : All c) (j : ℕ) :
    All (2^j*c) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have hp : 0 < 2^j*c := Nat.mul_pos (pow_pos (by omega) j) pos
    rw [pow_succ',mul_assoc,two_mul]
    exact even_target hp ih

theorem core_equiv : (∀ d : ℕ, Core (2*d+1)) ↔ (∀ c : ℕ, 0 < c → All c) := by
  constructor
  · intro odd c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro pos
      rcases show c = c/2+c/2 ∨ c = 2*(c/2)+1 by omega with e|e
      · exact e.symm ▸ even_target (d:=c/2) (by omega) (ih _ (by omega) (by omega))
      · exact e.symm ▸ odd_target (odd (c/2))
  · intro h d k hk y hy dv
    exact (h (2*d+1) (by omega)).small (by omega) y hy dv

theorem unit : All 1 := by
  apply odd_target (d:=0)
  intro k hk y _ _
  have : k = 0 := by omega
  subst k
  simp [band]
  exact .empty

theorem dyadic (j : ℕ) : All (2^j) := by simpa using powers 1 (by omega) unit j

end PositiveBlocks
