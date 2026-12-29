import MultiMoment

open Set MeasureTheory
noncomputable section
namespace V13.Partition

structure Charge (ι : Type) where
  tetra : Finset ι
  mark : ι
  z : E
  c : ℝ
  d : ℝ

variable {ι I A : Type} [Fintype ι] [Fintype I] [Fintype A] [DecidableEq ι] {v : ι → E}

namespace Charge
variable {k : Charge ι}

def good (X : ι → E) (k : Charge ι) :=
  k.tetra.Nonempty ∧ ∀ i ∈ k.tetra, k.d ≤ 2 * inner ℝ k.z (X i) ∧
    2 * inner ℝ k.z (X i) ≤ -k.c

def bonus (X : ι → E) (k : Charge ι) (s : Finset ι) :=
  if s = k.tetra then 2*inner ℝ k.z (X k.mark) - k.d else 0

omit [Fintype ι] [DecidableEq ι] in
theorem nonpos {X : ι → E} (g : good X k) : k.c+k.d ≤ 0 := by
  obtain ⟨i,hi⟩ := g.1
  linarith only [(g.2 _ hi).1,(g.2 _ hi).2]

theorem mean (h : Body (hull v)) (r : ι) (g : good (centerLabel v) k) :
    (∑' s : Cells v r, fraction v s.val * bonus (centerLabel v) k s.val) ≤ -(k.c+k.d) := by
  classical
  let : Fintype (Cells v r) := Fintype.ofFinite _
  rw [tsum_fintype]
  by_cases used : ∃ s : Cells v r, s.val = k.tetra
  · obtain ⟨s,e⟩ := used
    rw [Finset.sum_eq_single s]
    · have lo (i) (hi : i ∈ s.val) := (g.2 i (e ▸ hi)).1
      have up (i) (hi : i ∈ s.val) := (g.2 i (e ▸ hi)).2
      unfold bonus;rw [if_pos e]
      linarith only [adjustment h s k.mark k.z k.c k.d lo up]
    · intro y _ ne
      have diff : y.val ≠ k.tetra := fun w => ne (Subtype.ext (w.trans e.symm))
      simp [bonus,diff]
    · simp
  · push Not at used
    have aux (s : Cells v r) : bonus (centerLabel v) k s.val = 0 := if_neg (used s)
    simp only [aux,mul_zero,Finset.sum_const_zero]
    exact neg_nonneg.mpr (nonpos g)

end Charge

theorem allCharges (h : Body (hull v)) (r : ι) (k : I → Charge ι)
    (g : ∀ i, Charge.good (centerLabel v) (k i)) :
    (∑' s : Cells v r, fraction v s.val * ∑ i, Charge.bonus (centerLabel v) (k i) s.val) ≤
      -∑ i, ((k i).c + (k i).d) := by
  classical
  let : Fintype (Cells v r) := Fintype.ofFinite _
  rw [tsum_fintype]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  simpa only [tsum_fintype] using Charge.mean h r (g i)

theorem chargeBound (h : Body (hull v)) (r : ι) (k : I → Charge ι)
    (g : ∀ i, Charge.good (centerLabel v) (k i))
    (d : E) (t A : ℝ)
    (test : ∀ s : Finset ι, s.card = 4 → r ∈ s →
      A ≤ expr (centerLabel v) d t s + ∑ i, Charge.bonus (centerLabel v) (k i) s) :
    A + ∑ i, ((k i).c + (k i).d) ≤ 2*t*energy v := by
  classical
  let : Fintype (Cells v r) := Fintype.ofFinite _
  have total := fractionSum h r
  have avg := exprMean h r d t
  have bonus := allCharges h r k g
  rw [tsum_fintype] at total avg bonus
  have both : A ≤ 2*t*energy v + -∑ i, ((k i).c+(k i).d) := by
    rw [← avg]
    apply le_trans _ (add_le_add (le_refl _) bonus)
    rw [← Finset.sum_add_distrib]
    calc
      A = ∑ s : Cells v r, fraction v s.val * A := by rw [← Finset.sum_mul,total,one_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (test s.val s.property.2.2 s.property.1)
          (div_nonneg (cellBody s).pos.le h.pos.le)
  linarith only [both]

/-- Common radial moment dual, with any number of comparisons on the
distinguished fan. Each comparison can use its own tetrahedron. -/
theorem chargedFans (h : Body (hull v)) (base : ι) (r : A → ι) (k : I → Charge ι)
    (d₀ : E) (t₀ c₀ : ℝ) (d : A → E) (t c : A → ℝ)
    (sum : t₀ + ∑ a, t a = 0) (g : ∀ i, Charge.good (centerLabel v) (k i))
    (root : ∀ s : Finset ι, s.card = 4 → base ∈ s →
      c₀ ≤ expr (centerLabel v) d₀ t₀ s + ∑ i, Charge.bonus (centerLabel v) (k i) s)
    (others : ∀ a, ∀ s : Finset ι, s.card = 4 → r a ∈ s →
      c a ≤ expr (centerLabel v) (d a) (t a) s) :
    c₀ + (∑ a, c a) + ∑ i, ((k i).c+(k i).d) ≤ 0 := by
  have R := chargeBound h base k g d₀ t₀ c₀ root
  have T := Finset.sum_le_sum (s:=Finset.univ) fun a _ =>
    fanBound h (r a) (d a) (t a) (c a) (others a)
  rw [← Finset.sum_mul,← Finset.mul_sum] at T
  linarith only [R,T,congrArg (fun z => z*energy v) sum]

end V13.Partition
