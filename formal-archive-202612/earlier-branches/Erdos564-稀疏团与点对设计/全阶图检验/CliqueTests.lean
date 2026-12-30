import Mathlib.Tactic

/- Local implications for clique tests. The probabilistic and asymptotic
   assertions in the accompanying note are written arguments. -/
namespace CliqueTests
open Finset

section Link
variable {V : Type*} [DecidableEq V]

def mono (H : Finset V → Bool) (c : Bool) (S : Finset V) : Prop :=
  ∀ t : Finset V, t ⊆ S → t.card = 3 → H t = c

def linked (H : Finset V → Bool) (c : Bool) (x : V) (S : Finset V) : Prop :=
  ∀ e : Finset V, e ⊆ S → e.card = 2 → H (insert x e) = c

theorem insert_test (H : Finset V → Bool) (c : Bool) (x : V)
    (S : Finset V) (hx : x ∉ S) :
    mono H c (insert x S) ↔ mono H c S ∧ linked H c x S := by
  constructor
  · intro h
    refine ⟨fun t ht h3 => h t (ht.trans (subset_insert _ _)) h3, ?_⟩
    intro e he h2
    have he' : x ∉ e := fun hu => hx (he hu)
    exact h _ (insert_subset_insert x he) (by rw [card_insert_of_notMem he', h2])
  · rintro ⟨m,l⟩ t ht h3
    by_cases h : x ∈ t
    · have hs : t.erase x ⊆ S := by
        intro y hy
        obtain ⟨hne,hy'⟩ := mem_erase.mp hy
        exact (mem_insert.mp (ht hy')).resolve_left hne
      have h2 : (t.erase x).card = 2 := by rw [card_erase_of_mem h, h3]
      simpa only [insert_erase h] using l _ hs h2
    · refine m t ?_ h3
      intro y hy
      exact (mem_insert.mp (ht hy)).resolve_left (by rintro rfl; exact h hy)

theorem cannot_keep (H : Finset V → Bool) (c : Bool) (x : V)
    (S B : Finset V) (hx : x ∉ B) (hs : S ⊆ B) (hs3 : 3 ≤ S.card)
    (hc : B.card = S.card + 1) (mb : mono H c B)
    (pack : ∀ D : Finset V, D.card = B.card → mono H c D →
      D ≠ B → (D ∩ B).card ≤ 2) : ¬ linked H c x S := by
  intro l
  have hn : x ∉ S := fun u => hx (hs u)
  have m : mono H c (insert x S) :=
    (insert_test H c x S hn).mpr ⟨fun t h h3 => mb _ (h.trans hs) h3,l⟩
  have ne : insert x S ≠ B := by
    intro h
    exact hx (h ▸ mem_insert_self x S)
  have hi := pack _ (by rw [card_insert_of_notMem hn, hc]) m ne
  have hh := card_le_card (subset_inter (subset_insert x S) hs)
  omega
end Link

theorem link_sum (u v a b x y m z w : ℝ) (hz : 0 < z) (hw : 0 < w)
    (hx : z*x - z*u ≤ a) (hy : w*y - w*v ≤ b) (hm : m ≤ x+y) :
    m ≤ u + v + a/z + b/w := by
  have a1 : x-u ≤ a/z := (le_div_iff₀ hz).2 (by nlinarith)
  have b1 : y-v ≤ b/w := (le_div_iff₀ hw).2 (by nlinarith)
  linarith

/-- Mass on the good part of a weighted distribution, before averaging. -/
theorem biased_mass {I : Type*} (U : Finset I) (T Y K : I → ℝ)
    (a b : ℝ) (hb : 0 < b)
    (ht : ∀ i ∈ U, b*(T i - K i) ≤ Y i)
    (loss : ∑ i ∈ U, Y i ≤ a * ∑ i ∈ U, T i) :
    (1-a/b)*(∑ i ∈ U, T i) ≤ ∑ i ∈ U, K i := by
  have h := (sum_le_sum ht).trans loss
  rw [← mul_sum, sum_sub_distrib] at h
  rw [sub_mul, one_mul, div_mul_eq_mul_div]
  apply sub_le_comm.mp
  rw [le_div_iff₀ hb]
  nlinarith

theorem majority (T Y p e : ℝ) (ht : 0 ≤ T) (hp : 1/2 ≤ p)
    (he : e ≤ 1) (hy : Y ≤ (1/2-e/2)*T) :
    e*T ≤ T-Y/p := by
  have hp' : 0 < p := by linarith
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr he) ht) (sub_nonneg.mpr hp)
  rw [le_sub_comm, div_le_iff₀ hp']
  nlinarith

theorem last_overlap (q r : ℚ) (hq : q ≠ 0) :
    -(q-1)+(q-r)*(q-r+1)/q = -2*r+2+r*(r-1)/q := by
  field_simp
  ring

theorem endpoint_gap (r : ℕ) (hr : 3 ≤ r) : r+1 ≤ 2*r-2 := by omega

theorem two_tails (z : ℝ) : max (z-1) 0 = z-1+max (1-z) 0 := by
  rcases le_total z 1 with h|h
  · rw [max_eq_right (by linarith : z-1 ≤ 0), max_eq_left (by linarith : 0 ≤ 1-z)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ z-1), max_eq_right (by linarith : 1-z ≤ 0)]
    ring

theorem complement (x z p a : ℝ) (ht : z ≤ 1+a)
    (h : p-6*a ≤ x) (hc : 1-p-6*a ≤ z-x) :
    |x-p| ≤ 7*a := by
  rw [abs_le]
  constructor <;> linarith

theorem normalized (x z p a : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 ≤ a) (hz : 1/2 ≤ z) (hl : 1-6*a ≤ z) (hu : z ≤ 1+a)
    (h : |x-p| ≤ 7*a) :
    |x/z-p| ≤ 26*a := by
  have hz' : 0 < z := by linarith
  obtain ⟨h1,h2⟩ := abs_le.mp h
  have h3 := mul_le_mul_of_nonneg_right hl hp
  have h4 := mul_le_mul_of_nonneg_right hu hp
  have h5 := mul_le_mul_of_nonneg_left hp' ha
  have h6 := mul_le_mul_of_nonneg_left hz ha
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add,
    le_div_iff₀ hz', div_le_iff₀ hz']
  constructor <;> nlinarith

#print axioms insert_test
#print axioms cannot_keep
#print axioms link_sum
#print axioms biased_mass
#print axioms majority
#print axioms last_overlap
#print axioms endpoint_gap
#print axioms two_tails
#print axioms complement
#print axioms normalized
end CliqueTests
