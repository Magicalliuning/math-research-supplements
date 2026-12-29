import Hubs
import Balance

/-! A simultaneous system of 25 matrix equations and a quadratic objective. -/
noncomputable section
namespace Clone2
open Matrix
open scoped ComplexOrder MatrixOrder
variable {H : Type} [Fintype H] [DecidableEq H]

structure Equations (R : Cell → Op H) (Z : Hubs H) : Prop where
  single : ∀ x, balanced (Z.single x) (fun _ : Unit => R x)
  whole : balanced Z.sums.whole R
  row : ∀ i, balanced (Z.sums.row i) (fun j => R (i,j))
  col : ∀ j, balanced (Z.sums.col j) (fun i => R (i,j))

def quadratic (Z : Hubs H) : ℝ :=
  (∑ x, mass (Z.single x)) + mass Z.sums.whole / 16 +
  (∑ i, mass (Z.sums.row i)) / 4 + (∑ j, mass (Z.sums.col j)) / 4

theorem payoff_eq {R : Cell → Op H} {Z : Hubs H} (e : Equations R Z) :
    payoff R Z = quadratic Z := by
  simp only [payoff, solo, quadratic, fun x => balanced_value _ _ (e.single x),
    balanced_value _ _ e.whole, fun i => balanced_value _ _ (e.row i),
    fun j => balanced_value _ _ (e.col j)]

structure Fits (T : Tests H) (Z : Hubs H) : Prop where
  single : ∀ x, T.joint x * Z.single x = Z.single x
  row : ∀ i, T.row i * Z.sums.row i = Z.sums.row i
  col : ∀ j, T.col j * Z.sums.col j = Z.sums.col j

theorem critical_supported (T : Tests H) (ht : T.valid)
    (X : Cell → Op H) (U : Rotations H) :
    ∃ Z : Hubs H, Z.valid ∧ Fits T Z ∧ Equations (marg X) Z ∧ score T X U ≤ quadratic Z := by
  obtain ⟨hj, hr, hc⟩ := ht
  choose a ha fa ea ma using fun x => projected_equilibrium (T.joint x)
    (hj.herm x) (hj.idem x) (fun _ : Unit => X x)
  obtain ⟨b, hb, eb, mb, _⟩ := equilibrium (fun x => X x * U.globalU x)
  choose c hcp fc ec mc using fun i => projected_equilibrium (T.row i)
    (hr.herm i) (hr.idem i) (fun j => X (i,j) * U.rowU (i,j))
  choose d hdp fd ed md using fun j => projected_equilibrium (T.col j)
    (hc.herm j) (hc.idem j) (fun i => X (i,j) * U.colU (i,j))
  refine ⟨⟨a, ⟨b,c,d⟩⟩, ⟨ha, ⟨hb,hcp,hdp⟩, supported_sep hj fa,
    supported_sep hr fc, supported_sep hc fd⟩, ⟨fa,fc,fd⟩, ⟨ea, ?_, ?_, ?_⟩, ?_⟩
  · simp only [fun x => marg_right (X x) (U.globalU x) (U.gUnit x)] at eb
    exact eb
  · intro i
    simpa only [marg, fun x => marg_right (X x) (U.rowU x) (U.rUnit x)] using ec i
  · intro j
    simpa only [marg, fun x => marg_right (X x) (U.colU x) (U.cUnit x)] using ed j
  · simp only [score, quadratic]
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
    · exact Finset.sum_le_sum fun x _ => by simpa only [Fintype.sum_unique] using ma x
    · exact div_le_div_of_nonneg_right mb (by norm_num)
    · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => mc i) (by norm_num)
    · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => md j) (by norm_num)

theorem critical_witness (T : Tests H) (ht : T.valid)
    (X : Cell → Op H) (U : Rotations H) :
    ∃ Z : Hubs H, Z.valid ∧ Equations (marg X) Z ∧ score T X U ≤ quadratic Z := by
  obtain ⟨Z,hz,_,he,hu⟩ := critical_supported T ht X U
  exact ⟨Z,hz,he,hu⟩

def criticalTest (H : Type) [Fintype H] [DecidableEq H] (t : ℝ) : Prop :=
  ∀ (R : Cell → Op H) (Z : Hubs H), (∀ x, (R x).PosSemidef) → weight R = 1 →
    Z.valid → Equations R Z → quadratic Z ≤ t

theorem critical_criterion (t : ℝ) :
    (∀ T : Tests H, T.valid → unrestricted T t) ↔ criticalTest H t := by
  constructor
  · intro h R Z hr hw hz e
    rw [← payoff_eq e]
    exact (hub_criterion t).mp h R Z hr hw hz
  · intro h T ht
    apply (square_criterion T t).mpr
    intro R U hr hw
    obtain ⟨Z,hz,e,he⟩ := critical_witness T ht (fun x => root (R x)) U
    have hm : marg (fun x => root (R x)) = R := funext fun x => root_gram (hr x)
    rw [hm] at e
    exact he.trans (h R Z hr hw hz e)

end Clone2
