import RationalTests
import RationalCross

/-! An exact finite checker for the existence of a failure.
The data and the mesh scale are unbounded across certificates. -/
namespace Qutrit.Exact

def scalarTests (s x w : QSpec) : Prop :=
  (∀ i, 0 < s i) ∧ StrictQ (x*s) ∧ priceQ (x*s) (w*s) < 0

instance (s x w : QSpec) : Decidable (scalarTests s x w) := by
  unfold scalarTests StrictQ passQ minorsQ
  infer_instance

def inspectTable (v : Table) (x w : QSpec) (n : ℕ) : Bool :=
  let f := readTable v
  if scalarTests (sizeQ f) x w then decide (MeshQ f w n) else false

def check (q : Data) (n : ℕ) : Bool :=
  if 2 ≤ n then inspectTable (chainTable q.1 9) q.2.1 q.2.2 n else false

theorem check_form (q : Data) (n : ℕ) : check q n =
    (if 2 ≤ n then
      if BaseQ q then decide (MeshQ (projectQ q.1) q.2.2 n) else false
     else false) := by rfl

theorem check_iff (q : Data) (n : ℕ) :
    check q n = true ↔ PassAt (lift q) n := by
  have hm : MeshQ (projectQ q.1) q.2.2 n ↔ MeshPass (test (lift q)) n := by
    rw [mesh_cast,embed_project]
    rfl
  simp only [check_form,PassAt,← base_cast,← hm]
  split_ifs <;> simp_all

theorem counterexample {q : Data} {n : ℕ} (h : check q n = true) :
    let t := lift q
    let U := normalize (project t.1)
    let A := orbit U ((total (values t))⁻¹ • values t)
    Density A ∧ AbsolutePPT A ∧ ¬ Mixture A :=
  ((check_iff q n).mp h).density

theorem failure_iff :
    (¬ DensityQuestion) ↔ ∃ q : Data, ∃ n : ℕ, check q n = true := by
  simp only [check_iff,rational_iff]

theorem universal_iff :
    DensityQuestion ↔ ∀ q : Data, ∀ n : ℕ, check q n = false := by
  rw [← not_iff_not,failure_iff]
  simp

#check counterexample
#check universal_iff
#print axioms check
#print axioms check_iff
#print axioms counterexample
#print axioms failure_iff
#print axioms universal_iff
end Qutrit.Exact
