import Anchors
import Mathlib.NumberTheory.Bertrand

noncomputable section
namespace Paired
variable {N : ℕ}
def num (i : Fin N) := i.val + 1
def gcdL (i j : Fin N) := Nat.gcd (num i) (num j)

theorem num_pos (i : Fin N) : 0 < num i := Nat.succ_pos _
theorem num_le (i : Fin N) : num i ≤ N := i.isLt
theorem num_inj : Function.Injective (num (N := N)) := by
  intro i j h; exact Fin.ext (Nat.succ.inj h)
theorem exists_num {k : ℕ} (hk : 0 < k) (h : k ≤ N) : ∃ i : Fin N, num i = k :=
  ⟨⟨k-1,by omega⟩,Nat.sub_add_cancel hk⟩
theorem gcdL_pos (i j : Fin N) : 0 < gcdL i j :=
  Nat.gcd_pos_of_pos_left _ (num_pos i)
theorem gcdL_sym (i j : Fin N) : gcdL i j = gcdL j i := Nat.gcd_comm _ _
theorem gcdL_left (i j : Fin N) : gcdL i j ∣ num i := Nat.gcd_dvd_left _ _
theorem gcdL_right (i j : Fin N) : gcdL i j ∣ num j := Nat.gcd_dvd_right _ _

theorem gcdL_le {i j : Fin N} (ij : i ≠ j) : gcdL i j ≤ N / 2 := by
  by_contra z
  have e : num i = gcdL i j :=
    Nat.eq_of_dvd_of_lt_two_mul (num_pos i).ne' (gcdL_left i j) (by have := num_le i; omega)
  have f : num j = gcdL i j :=
    Nat.eq_of_dvd_of_lt_two_mul (num_pos j).ne' (gcdL_right i j) (by have := num_le j; omega)
  exact ij (num_inj (e.trans f.symm))

def SameGcd (i j : Fin N) := ∀ k, i ≠ k → j ≠ k → gcdL i k = gcdL j k

theorem SameGcd.symm {i j : Fin N} (s : SameGcd i j) : SameGcd j i :=
  fun k a b => (s k b a).symm

/-- All nontrivial divisors of the larger twin are multiples of its
quotient by the common gcd. No prime power classification is needed. -/
theorem common_factor {i j : Fin N} (s : SameGcd i j) (lt : num i < num j) :
    ∃ m : ℕ, 2 ≤ m ∧ num j = gcdL i j * m ∧
      ∀ q : ℕ, 1 < q → q ∣ num j → m ∣ q := by
  obtain ⟨m,hm⟩ := gcdL_right i j
  have h : gcdL i j ≤ num i := Nat.le_of_dvd (num_pos _) (gcdL_left i j)
  have h2 : 2 ≤ m := by
    by_contra w
    interval_cases m <;> simp at hm <;> omega
  refine ⟨m,h2,hm,?_⟩
  intro q q1 qj
  obtain ⟨r,hr⟩ := qj
  have rp : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ num_pos j : 0 < q*r)
  have rj : r < num j := by
    rw [hr]
    simpa using Nat.mul_lt_mul_of_pos_right q1 rp
  obtain ⟨k,hk⟩ := exists_num rp (rj.le.trans (num_le j))
  have ri : r ∣ num i := by
    by_cases ik : i = k
    · rw [ik,hk]
    have jk : j ≠ k := by intro e; rw [e,hk] at rj; omega
    have rjk : gcdL j k = r := by
      rw [gcdL,hk,Nat.gcd_eq_right (show r ∣ num j from ⟨q,hr.trans (mul_comm _ _)⟩)]
    rw [← rjk, ← s k ik jk]
    exact gcdL_left _ _
  have rd : r ∣ gcdL i j := Nat.dvd_gcd ri ⟨q,hr.trans (mul_comm _ _)⟩
  obtain ⟨t,rt⟩ := rd
  refine ⟨t, Nat.eq_of_mul_eq_mul_right rp ?_⟩
  rw [← hr, hm, rt]
  ring

theorem support {i j : Fin N} (ij : i ≠ j) (s : SameGcd i j) (d : 1 < gcdL i j) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ k, 1 < gcdL i k → m ∣ num k := by
  have q : ∃ m : ℕ, 2 ≤ m ∧ m ∣ gcdL i j ∧
      (∀ k, i ≠ k → j ≠ k → 1 < gcdL i k → m ∣ num k) := by
    rcases lt_or_gt_of_ne (num_inj.ne ij) with lt|gt
    · obtain ⟨m,b,_,w⟩ := common_factor s lt
      refine ⟨m,b,w _ d (gcdL_right _ _),?_⟩
      intro k ik jk u
      rw [s k ik jk] at u
      exact dvd_trans (w _ u (gcdL_left j k)) (gcdL_right _ _)
    · obtain ⟨m,b,_,w⟩ := common_factor s.symm gt
      exact ⟨m,b,w _ d (gcdL_left _ _),fun k _ _ u =>
        dvd_trans (w _ u (gcdL_left i k)) (gcdL_right _ _)⟩
  obtain ⟨m,b,md,r⟩ := q
  refine ⟨m,b,fun k hk => ?_⟩
  by_cases ik : i = k
  · subst k; exact dvd_trans md (gcdL_left _ _)
  by_cases jk : j = k
  · subst k; exact dvd_trans md (gcdL_right _ _)
  exact r k ik jk hk

theorem no_two_ordered (n : 8 ≤ N) {i j : Fin N} (s : SameGcd i j) (lt : num i < num j)
    (d : gcdL i j = 2) : False := by
  obtain ⟨m,b,h,w⟩ := common_factor s lt
  have p := gcdL_right i j
  have q := gcdL_left i j
  rw [d] at p q h
  have u := Nat.le_of_dvd (by decide : 0 < 2) (w 2 (by decide) p)
  have y : num j = 4 := by omega
  have x : num i = 2 := by have := num_pos i; omega
  obtain ⟨k,hk⟩ := exists_num (by decide : 0 < 8) n
  have c := s k (by intro e; rw [e,hk] at x; omega) (by intro e; rw [e,hk] at y; omega)
  unfold gcdL at c
  rw [x,y,hk] at c
  exact (by decide : Nat.gcd 2 8 ≠ Nat.gcd 4 8) c

def slot (m : ℕ) (hm : 0 < m) (i : Fin N) (h : m ∣ num i) : Fin (N / m) :=
  ⟨num i / m - 1,by
    have u : num i / m ≤ N / m := Nat.div_le_div_right (num_le i)
    have v := Nat.le_div_iff_mul_le hm |>.mpr (show 1*m ≤ num i by
      rw [one_mul]; exact Nat.le_of_dvd (num_pos i) h)
    omega⟩

theorem slot_inj {m : ℕ} {hm : 0 < m} {i j : Fin N} {hi : m ∣ num i} {hj : m ∣ num j}
    (e : slot m hm i hi = slot m hm j hj) : i = j := by
  have v := congrArg Fin.val e
  simp only [slot] at v
  have hi' : 1 ≤ num i / m := (Nat.le_div_iff_mul_le hm).mpr (by
    rw [one_mul]; exact Nat.le_of_dvd (num_pos i) hi)
  have hj' : 1 ≤ num j / m := (Nat.le_div_iff_mul_le hm).mpr (by
    rw [one_mul]; exact Nat.le_of_dvd (num_pos j) hj)
  have eq : num i / m = num j / m := by omega
  apply num_inj
  exact (Nat.div_mul_cancel hi).symm.trans ((congrArg (· * m) eq).trans (Nat.div_mul_cancel hj))

theorem cover {m d : ℕ} (n : N = 5 ∨ 7 ≤ N) (g : Equiv.Perm (Fin N)) (b : 2 ≤ m)
    (c : 2 ≤ d) (f : ∀ k, m ∣ num k ∨ d ∣ num (g k)) : 8 ≤ N ∧ d = 2 := by
  let F : Fin N → Fin (N/m) ⊕ Fin (N/d) := fun i =>
    if z : m ∣ num i then Sum.inl (slot m (by omega) i z) else
      Sum.inr (slot d (by omega) (g i) ((f i).resolve_left z))
  have inj : Function.Injective F := by
    intro i j e
    unfold F at e
    split at e <;> split at e
    · exact slot_inj (Sum.inl.inj e)
    · contradiction
    · contradiction
    · exact g.injective (slot_inj (Sum.inr.inj e))
  have a := Fintype.card_le_of_injective F inj
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at a
  have u : N/m ≤ N/2 := Nat.div_le_div_left b (by decide)
  have v : N/d ≤ N/2 := Nat.div_le_div_left c (by decide)
  refine ⟨by omega,?_⟩
  by_contra ne
  have w : N/d ≤ N/3 := Nat.div_le_div_left (by omega) (by decide)
  omega
end Paired
