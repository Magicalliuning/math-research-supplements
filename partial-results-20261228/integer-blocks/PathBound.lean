import TaggedBounds
/-!
A criterion using only the top m entries of the given input.
The active-set argument and its sources are in TaggedBounds.
Author's formal development with OpenAI Codex.
-/
open Finset
namespace OMA.S_finance_monotone_count_vector_blocks.Tagged

def pathCap (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => f 0
  | s+2 => max (pathCap f (s+1)) (pathCap f s + f (s+1))

theorem pathCap_bound (f : ℕ → ℕ) (s : ℕ) (S : Finset ℕ)
    (cut : ∀ p ∈ S, p < s)
    (apart : ∀ p ∈ S, p+1 ∉ S) : ∑ p ∈ S, f p ≤ pathCap f s := by
  induction s using Nat.strong_induction_on generalizing S with
  | h s ih =>
    match s with
    | 0 =>
      have : S = ∅ := eq_empty_of_forall_notMem (fun p hp => by have := cut p hp; omega)
      simp [this,pathCap]
    | 1 =>
      have hs : S ⊆ {0} := fun p hp => mem_singleton.mpr (by have := cut p hp; omega)
      have h : (∑ p ∈ S, f p) ≤ ∑ p ∈ ({0} : Finset ℕ), f p :=
        sum_le_sum_of_subset hs
      simpa [pathCap] using h
    | s+2 =>
      rw [pathCap]
      by_cases hs : s+1 ∈ S
      · have he : s ∉ S := fun h => apart s h hs
        rw [← sum_erase_add _ _ hs]
        apply le_max_of_le_right
        apply Nat.add_le_add_right
        apply ih s (by omega) (S.erase (s+1))
        · intro p hp
          obtain ⟨h1,h2⟩ := mem_erase.mp hp
          have h3 := cut p h2
          have h4 : p ≠ s := by intro h; subst p; contradiction
          omega
        · intro p hp hq
          exact apart p (mem_erase.mp hp).2 (mem_erase.mp hq).2
      · apply le_max_of_le_left
        apply ih (s+1) (by omega) S _ apart
        intro p hp
        have h := cut p hp
        have h' : p ≠ s+1 := fun eq => hs (eq ▸ hp)
        omega

def capValue (n K m c J v : ℕ) (y : ℕ → ℕ) : ℕ :=
  pathCap (fun p => if J ≤ p ∧ c ≤ p + v + (n-2)*J then upperPart K m J y p else 0)
    (K+1)

def passes (n K m c : ℕ) (y : ℕ → ℕ) : Prop :=
  ∀ J, EdgeIndex K m y J → 1 < J → capValue n K m c J (J-1) y ≤ y (J-1)

private theorem tail_le {K : ℕ} {y : ℕ → ℕ} (hy : ∀ v, v < K → y (v+1) ≤ y v)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ K) : y b ≤ y a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (hy b (by omega)).trans (ih (by omega))

theorem cap_required {k m K c : ℕ} {y : ℕ → ℕ}
    (hK : K ≤ c) (hy : ∀ v, v < K → y (v+1) ≤ y v)
    (hmass : ∑ v ∈ range (K+1), y v = (k+1)*m)
    (hs : ∑ v ∈ range (K+1), v * y v = c*m)
    (bad : ¬ ∃ bs : Fin m → Multiset ℕ, (∀ i, IsBlock (k+1) K c (bs i)) ∧
      ∑ i, bs i = countMultiset K y) :
    ∃ J, EdgeIndex K m y J ∧ 1 < J ∧ y (J-1) < capValue (k+1) K m c J (J-1) y := by
  obtain ⟨J,v,P,hJ,h0,hv,hr,ha,hw,_⟩ := sharp_obstruction hK hy hmass hs bad
  refine ⟨J,hJ,by omega,?_⟩
  have hj := hJ.1
  have h := tail_le hy (a := v) (b := J-1) (by omega) (by omega)
  refine lt_of_le_of_lt h (lt_of_lt_of_le hw ?_)
  let f := fun p => if J ≤ p ∧ c ≤ p + (J-1) + (k+1-2)*J
    then upperPart K m J y p else 0
  have he : ∑ p ∈ P, upperPart K m J y p = ∑ p ∈ P, f p := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨hp1,_,hp3⟩ := hr p hp
    have heq : k+1-2 = k-1 := by omega
    dsimp only [f]
    rw [heq, if_pos ⟨hp1,by omega⟩]
  rw [he]
  exact pathCap_bound f (K+1) P (fun p hp => Nat.lt_succ_of_le (hr p hp).2.1) ha

theorem exact_of_passes {n K m c : ℕ} (hn : 2 ≤ n)
    (hK : K ≤ c) (y : ℕ → ℕ)
    (hy : ∀ v, v < K → y (v+1) ≤ y v)
    (hmass : ∑ v ∈ range (K+1), y v = n*m)
    (hs : ∑ v ∈ range (K+1), v * y v = c*m)
    (hc : passes n K m c y) :
    ∃ bs : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (bs i)) ∧
      ∑ i, bs i = countMultiset K y := by
  cases n with
  | zero => omega
  | succ k =>
    by_contra bad
    obtain ⟨J,hJ,hgt,h⟩ := cap_required hK hy hmass hs bad
    exact (not_le.mpr h) (hc J hJ hgt)

end OMA.S_finance_monotone_count_vector_blocks.Tagged
