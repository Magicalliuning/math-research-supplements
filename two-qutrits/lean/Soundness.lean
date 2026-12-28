import Reduce45
import FinishCap
import MeshProof
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section


/-- Purely computational conditions. All lists, integer multipliers and
    subdivision hints are arbitrary. Only the displayed Bool results matter. -/
def Checked (k : ℕ) (B : Band) (D : List CapRow) (m : Hints) :=
   fastConfirm k B D m = true ∧ D.all (checkRow k B) = true
def Complete (k : ℕ) (bands : List Band) :=
   (∀ B ∈ bands, ∃ D m, Checked k B D m) ∧
     ∃ (V : Array Site) (M : Guide), coverInner k V M = true
theorem from_checks {k : ℕ} {t : ℝ} {bands : List Band} (hc : Complete k bands)
    (hl : ∀ B ∈ bands, 0 ≤ B.lo) (ht : PureUpper k t) : ∀ B ∈ bands, Gate k t B := by
  intro B h
  obtain ⟨D,m,h1,h2⟩ := hc.1 B h
  obtain ⟨V,M,h3⟩ := hc.2
  exact gate ht (hl B h) (fast_ok h1) (all_rows h2) (inner_excludes h3)

theorem sound4 (h : Complete 5 sectors4) : AllSep 4 t4 :=
   reduce4 (from_checks h (by decide +kernel) upper4)
theorem sound5 (h : Complete 4 sectors5) : AllSep 5 t5 :=
   reduce5 (from_checks h (by decide +kernel) upper5)

end
end Wave.SOS

#print Wave.SOS.Complete
#print axioms Wave.SOS.sound4
#print axioms Wave.SOS.sound5
