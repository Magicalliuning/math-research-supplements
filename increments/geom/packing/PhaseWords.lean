import ShiftDigits

/-!
# A lattice word of exactly constant sum

Translate every continuous row by the same small vector so that its
total is integral. Then telescope differences of floors. The same
uniform phase is used in all rows and all the row capacities hold
under the one product measure.
-/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open scoped ENNReal
namespace Wang.Grid

variable {d n : ℕ} {A : Finset (Site d)}

def adjustment (n : ℕ) (s : Vec d) :=
  (n:ℝ)⁻¹ • (cast (index s) - s)

lemma adjustment_small (hn : 2 ≤ n) (s : Vec d) (j : Fin d) :
    adjustment n s j ∈ Icc (-(1/2:ℝ)) 0 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  change -(1/2:ℝ) ≤ (n:ℝ)⁻¹ * ((⌊s j⌋:ℝ) - s j) ∧
    (n:ℝ)⁻¹ * ((⌊s j⌋:ℝ) - s j) ≤ 0
  rw [le_inv_mul_iff₀ hp,inv_mul_le_iff₀ hp]
  constructor <;> linarith [Int.floor_le (s j),Int.lt_floor_add_one (s j)]

def seqRow (x : Fin n → Vec d) (i : ℕ) : Vec d := if h : i < n then x ⟨i,h⟩ else 0

def partialSum (x : Fin n → Vec d) (k : ℕ) := ∑ i ∈ Finset.range k, seqRow x i

lemma partial_meas {Ω : Type} [MeasurableSpace Ω] {x : Ω → Fin n → Vec d}
    (hx : ∀ i, Measurable (fun w => x w i)) (k : ℕ) :
    Measurable (fun w => partialSum (x w) k) := by
  apply Finset.measurable_fun_sum
  intro i _
  by_cases hi : i < n
  · simpa only [seqRow,dif_pos hi] using hx ⟨i,hi⟩
  simp only [seqRow,dif_neg hi]
  exact measurable_const

def word (x : Fin n → Vec d) (u : Vec d) (i : Fin n) :=
  digit (u + partialSum x i.val) (x i)

theorem word_sum (x : Fin n → Vec d) (u : Vec d) (s : Site d)
    (hx : ∑ i, x i = cast s) : ∑ i, word x u i = s := by
  let q (i : ℕ) := index (u + partialSum x i)
  have he : (∑ i, word x u i) = ∑ i : Fin n, (q (i.val + 1) - q i.val) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [word,digit,q,partialSum,Finset.sum_range_succ,seqRow,dif_pos i.isLt,add_assoc]
  have hb : partialSum x n = cast s := by
    rw [partialSum,← Fin.sum_univ_eq_sum_range,← hx]
    exact Finset.sum_congr rfl fun i _ => by simp [seqRow]
  rw [he,Fin.sum_univ_eq_sum_range (fun i => q (i+1) - q i),
    Finset.sum_range_sub q]
  unfold q
  rw [hb,show partialSum x 0 = 0 by simp [partialSum],add_zero]
  ext j
  simp [index,cast,Int.floor_add_intCast]

def shifted (x : Fin n → Vec d) (s : Vec d) (i : Fin n) := x i + adjustment n s

lemma shifted_sum (hn : 2 ≤ n) (x : Fin n → Vec d) (s : Vec d) (hx : ∑ i, x i = s) :
    ∑ i, shifted x s i = cast (index s) := by
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold shifted
  rw [Finset.sum_add_distrib,hx,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ,adjustment,smul_inv_smul₀ hp]
  abel

def Allocation (B : Finset (Site d)) (n : ℕ) (v : ℝ) :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : Ω → Fin n → Site d)
    (s : Site d), IsProbabilityMeasure P ∧
    (∀ w i, Y w i ∈ B) ∧ (∀ w, ∑ i, Y w i = s) ∧
    (∀ i, Measurable (fun w => Y w i)) ∧
    ∀ i a, P.real {w | Y w i = a} ≤ v⁻¹

theorem allocate_pad (law : Pointwise.Realizes n (pad A)) (hn : 2 ≤ n)
    (ha : A.Nonempty) (h : Rounded A) :
    Allocation (nearLog A) n (volume.real (pad A)) := by
  have hk := pad_body ha
  obtain ⟨Ω,m,P,X,hP,hx,hs⟩ := law
  have := phase_prob d
  let s := (n:ℝ) • Pointwise.centroid (pad A)
  let x (w : Ω) := shifted (fun i => X i w) s
  let Y (w : Ω × Vec d) := word (x w.1) w.2
  have hm (i : Fin n) : Measurable (fun w => x w i) := (hx i).1.add_const (adjustment n s)
  have hp (i : ℕ) : Measurable (fun w => partialSum (x w) i) := partial_meas hm i
  refine ⟨Ω × Vec d,inferInstance,P.prod (phase d),Y,index s,inferInstance,?_,?_,?_,?_⟩
  · intro w i
    exact digit_log ha h ((hx i).2.1 w.1) (adjustment_small hn s) _
  · intro w
    exact word_sum _ _ _ (shifted_sum hn _ _ (hs w.1))
  · intro i
    have hv : Measurable (fun w : Ω × Vec d => w.2 + partialSum (x w.1) i.val) :=
      measurable_snd.add ((hp _).comp measurable_fst)
    exact (index_meas.comp (hv.add ((hm i).comp measurable_fst))).sub (index_meas.comp hv)
  intro i a
  have hl := digit_capacity (P := P) (hx i).1 (hp i.val) (hx i).2.2 (adjustment n s) a
  rw [measureReal_def,measureReal_def,← ENNReal.toReal_inv]
  exact ENNReal.toReal_mono
    (ENNReal.inv_ne_top.mpr (Pointwise.body_positive hk).ne') hl

theorem allocate (hall : Pointwise.AllPointwise d n) (hn : 2 ≤ n)
    (ha : A.Nonempty) (h : Rounded A) :
    Allocation (nearLog A) n (volume.real (pad A)) :=
  allocate_pad (hall _ (pad_body ha).1 (pad_body ha).2.1 (Pointwise.body_positive (pad_body ha)))
    hn ha h

end Wang.Grid
