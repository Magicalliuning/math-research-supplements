import HenselBandCollapse
import SparseCheck

namespace ParityEnvelope

theorem bound {n v x y e : ℕ} (he : e≤1) (hn : 10≤n)
    (hx : 3^v∣x) (ht : 3^(2*n+e-1)≤x^2) (hy : y^2<3^(2*n+e))
    (hw : 2*y^2+1=2*x^2+3^(2*n+e)) (hd : ∀ i : ℕ, x^2/3^i%3≤1) :
    (n≤2*v → 5001≤n-v ∧ 29*v≤225*(n-v)+995) ∧
    (2*v<n → 15≤v → v≤5000 → 2*v+3≤n) ∧
    (2*v<n → 15≤v → v≤2000 → 2*v+4≤n) := by
  constructor
  · intro hh
    have h := TailWindow.canonical hn (by omega : 2*n+e=2*n ∨ 2*n+e=2*n+1) hh ht hy hw hx hd
    have hb := h.bounds
    have hh' : OddPacking.Window n e v x y := ⟨by omega,he,hw,ht,hy,h.divides⟩
    exact ⟨Checkpoint.large hh' hb.1,hb.2.2.2.2.1⟩
  rw [sq x,sq y,←mul_assoc,←mul_assoc] at hw
  rw [sq y] at hy
  simp only [sq] at hd
  constructor
  · intro hl hv hu
    by_contra! h
    exact A402459.HenselBandCollapse.no_band_d2_le_5000 hv hu (by omega) (by omega) hl
      (by omega) hw hx hy hd
  · intro hl hv hu
    by_contra! h
    exact A402459.HenselBandCollapse.no_band_d3_le_2000 hv hu (by omega) (by omega) hl
      (by omega) hw hx hy hd

end ParityEnvelope

#print axioms A402459.HenselBandCollapse.no_band_d2_le_5000
#print axioms A402459.HenselBandCollapse.no_band_d3_le_2000
#print axioms ParityEnvelope.bound
