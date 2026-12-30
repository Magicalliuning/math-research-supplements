import Frame9
import Frame9_8_63
import Frame9_8_71
import Frame9_8_73
import Frame9_8_79
import Frame9_80_1
import Frame9_80_7
import Frame9_80_17
import Frame9_80_71

namespace DelacorteRadialBound.Nine
open Finset
def shortNear : Finset (Cell 9) := {(0,1),(0,7),(1,0),(1,8),(8,0),(8,8)}
def survivor (q : Layout) : Prop := q 59 = (0,0) ∧
  ((q 71 = (0,8) ∧ q 79 ∈ shortNear) ∨ (q 71 = (8,8) ∧ q 79 = (0,8)))

theorem filter_frame (q : Layout) (normalForm : normal q) (h : 298864 ≤ siteScore q) :
    survivor q := by
  obtain ⟨ha,(⟨hb,hc⟩|⟨hb,hc⟩)⟩ := normalForm
  · have cover : ∀ c, c ∈ near → c ∈ shortNear ∨ c = (7,0) ∨ c = (7,8) ∨ c = (8,1) ∨ c = (8,7) := by decide +kernel
    rcases cover _ hc with v|v|v|v|v
    · exact ⟨ha,.inl ⟨hb,v⟩⟩
    · have := Dual.Frame9_8_63.cap q ha hb v; omega
    · have := Dual.Frame9_8_71.cap q ha hb v; omega
    · have := Dual.Frame9_8_73.cap q ha hb v; omega
    · have := Dual.Frame9_8_79.cap q ha hb v; omega
  · have cover : ∀ c, c ∈ far → c = (0,8) ∨ c = (0,1) ∨ c = (0,7) ∨ c = (1,8) ∨ c = (7,8) := by decide +kernel
    rcases cover _ hc with v|v|v|v|v
    · exact ⟨ha,.inr ⟨hb,v⟩⟩
    · have := Dual.Frame9_80_1.cap q ha hb v; omega
    · have := Dual.Frame9_80_7.cap q ha hb v; omega
    · have := Dual.Frame9_80_17.cap q ha hb v; omega
    · have := Dual.Frame9_80_71.cap q ha hb v; omega

theorem seven :
    OMA.S_oeis_a261177.a 9 ≤ 298864 ↔
    ∀ q : Layout, survivor q → siteScore q ≤ 298864 := by
  rw [exact_reduction]
  constructor
  · intro bound q h
    obtain ⟨a,(⟨b,c⟩|⟨b,c⟩)⟩ := h
    · have sub : shortNear ⊆ near := by decide +kernel
      exact bound q ⟨a,.inl ⟨b,sub c⟩⟩
    · exact bound q ⟨a,.inr ⟨b,by rw [c];decide +kernel⟩⟩
  · intro bound q nf
    by_contra! big
    exact big.not_ge (bound q (filter_frame q nf big.le))

theorem six_and_one : shortNear.card + 1 = 7 := by decide +kernel
end DelacorteRadialBound.Nine
#check DelacorteRadialBound.Nine.seven
#print axioms DelacorteRadialBound.Nine.seven
#print axioms DelacorteRadialBound.Nine.filter_frame
