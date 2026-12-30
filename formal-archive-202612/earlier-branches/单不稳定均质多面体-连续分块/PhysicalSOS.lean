import Turn
import NoLoss
namespace Block
open Shadow Chord Ambient Border MeasureTheory
noncomputable section

variable {ι κ : Type} [Fintype κ] [Nonempty κ] {v : ι → Shadow.V}
  {r : Rim v κ} {o : κ} {f : Fan} {w : ℕ → P} {m k : ℕ}

/-- Exterior projection, using the actual volume result and no division by a rear area. -/
theorem physicalOut [Fintype ι] (books : Books) (T : E ≃ᵃⁱ[ℝ] E)
    (s : Exterior r o f w m k) (inj : Function.Injective (pt r))
    (l : enumerates v w (m+k) f.tip)
    (one : mono (T '' pyramid w (m+k) f.tip)) :
    15 ≤ Fintype.card κ ∧ 15 ≤ Fintype.card ι := by
  have h := allTests l (monoTests T s.base s.polygon one)
  rw [centreMeasured _ _ _ f.high,s.raw.base.measured s.raw.geometry.polygon] at h
  suffices a : 15 ≤ Fintype.card κ from
    ⟨a,a.trans (Fintype.card_le_of_injective _ r.different)⟩
  by_contra! lt
  obtain ⟨j,_,e⟩ := spatialRoot r f (adj:=pairs v) (fun _ _ u => u) (twoLevels l) h
  have d := s.raw.picture.labels.sides inj
  exact planar books ((d.lap j).root e) (s.raw.picture.planar d j) (by omega)

/-- Closed base, including a projection on any side or vertex. -/
theorem physicalIn [Fintype ι] (books : Books) (T : E ≃ᵃⁱ[ℝ] E)
    (star : Star r f o) (inj : Function.Injective (pt r))
    (base : ∀ j, (v (r.i j)).z=0)
    (l : enumerates v (pointAt r o) (Fintype.card κ) f.tip)
    (one : mono (T '' pyramid (pointAt r o) (Fintype.card κ) f.tip)) :
    16 ≤ Fintype.card ι := by
  obtain ⟨b,p⟩ := rimPolygon star inj
  have h := allTests l (monoTests T b p one)
  rw [centreFan b p,recoverV] at h
  have c : 15 ≤ Fintype.card κ := by
    by_contra! lt
    obtain ⟨j,_,e⟩ := spatialRoot r f (adj:=pairs v) (fun _ _ u => u) (twoLevels l) h
    let d := star.labels.sides inj
    have a : Cuts f d := Transfer.cuts star.labels d (.inside (star.same d))
    exact planar books ((d.lap j).root e) ((d.lap j).support d a) (by omega)
  have fwd := Fintype.card_le_of_injective _ r.different
  by_contra! lt
  have bij := (Fintype.bijective_iff_injective_and_card r.i).mpr ⟨r.different,by omega⟩
  obtain ⟨i,tip⟩ := star.labels.tip
  obtain ⟨j,hj⟩ := bij.2 i
  have z := base j
  rw [hj,tip] at z
  exact f.high.ne' z

end
end Block
