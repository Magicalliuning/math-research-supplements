import WordArithmetic
import FoldedRelations
import BlockCarry
import CoupledBlocks
import OMAReductions.R_oeis_a402459_R2

namespace HalfRuns
namespace Words

/-- The exclusions below are consequences of the digit test. They are
listed explicitly so that the remaining statement has numerical inputs. -/
structure Screens (L x y : ℕ) : Prop where
  orbit : OrbitSafe L (x^2)
  plus : ∀ n D E u : ℕ, 1 ≤ n → 3^n=2*D*E+1 → 4 ≤ D → 4*D<E → E ≤ 6*D →
    E=D+2*u → 3*n ≤ L →
    ¬ ((y:ℤ)+x)^2 ≡ (E:ℤ)^2*(1-3^n)^2 [ZMOD 3^(3*n)]
  minus : ∀ n D E u : ℕ, 1 ≤ n → 3^n=2*D*E+1 → 4 ≤ D → 4*D<E → E ≤ 6*D →
    E=D+2*u → 3 ∣ u → 2*n+1 ≤ L →
    ¬ (y:ℤ)-x ≡ (D:ℤ)*(1-3^n) [ZMOD 3^(2*n)]
  folded : ∀ h D E w j c r s a b : ℕ, L=2*h → Pair h (x^2) D E w j →
    w ∣ 3^h+1 → 5 ≤ w → 0<c → j ∣ c*D → s+a+b+r ≤ h →
    8*c*(j^2+2*w^2) ≤ 3^r → StepOK h a → StepOK h b →
    ¬ Rectangle (Krow h (x^2) r) s a b
  local3 : ∀ n v u s t r d : ℕ, 1 ≤ v → 5 ≤ n → 2*v+2 ≤ n → ¬ 3 ∣ u →
    s+n ≤ L → t+n ≤ L → r+n ≤ L → d ≤ 12 → block (x^2) s n = (3^v)^2*u →
    ¬ Coupled.Three (3^n) (block (x^2) s n) (block (x^2) t n) (block (x^2) r n+d)

theorem screens_iff {L x y : ℕ} (hw : SFAWindow L x y) :
    Screens L x y ↔ MirrorDigits L (x^2) := by
  refine ⟨fun h => (orbit_safe hw).mp h.orbit,?_⟩
  intro hm
  have hno := (first_iff_not_mirror hw).mp
  refine ⟨(orbit_safe hw).mpr hm,?_,?_,?_,?_⟩
  · intro n D E u hn ht hd he hf hu hl hv
    exact hno (window_embedded hn ht hd he hf ⟨u,hu⟩ hl hw hv).1 hm
  · intro n D E u hn ht hd he hf hu h3 hl hv
    exact hno (window_swap hn ht hd he hf hu h3 hl hw hv).1 hm
  · intro h D E w j c r s a b hl hp hv hw5 hc hd hs hr ha hb
    rw [hl] at hm
    exact k_forbidden hp hv hw5 hc hd hm hs hr ha hb
  · intro n v u s t r d hv hn hvn hu hs ht hr hd ha he
    have hm1 := Coupled.mirror_block hm hs
    rw [ha] at hm1 he
    exact Coupled.shifted hv hn hvn hu hd hm1 (Coupled.mirror_block hm ht)
      (Coupled.mirror_block hm hr) he

def Residual : Prop :=
  ∀ L x y : ℕ, SFAWindow L x y → PrimitiveCode L (x^2) → ¬ Screens L x y

/-- The official H1 statement is used as a definition only. -/
theorem reduction : OMA.R_oeis_a402459_R2.H1 ↔ Residual := by
  constructor
  · intro h L x y hw hp hs
    have hm := (screens_iff hw).mp hs
    obtain ⟨w,hl,hb,hh,he⟩ := canonical_word ⟨hw.2.1,hm⟩ hw.2.2
    have hp' : Primitive w := by
      have hpos : 0 < w.length := by have := window_length hw; omega
      apply (primitive_code hb hpos).mpr
      rwa [hl,he]
    apply h w hh hb hp' ⟨x,by rw [he,pow_two]⟩
    have hj := shifted_word w
    rw [hl,he] at hj
    have hk := hw.1
    exact ⟨y,by rw [← pow_two]; omega⟩
  · intro h w hh hb hp hx hy
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := hy
    rw [← pow_two] at hx hy
    obtain ⟨hw,hm⟩ := window_of_word hb hh hx hy
    have hp' := (primitive_code hb (by have := window_length hw; omega)).mp hp
    rw [hx] at hp'
    exact h w.length x y hw hp' ((screens_iff hw).mpr hm)

end Words
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Words.screens_iff
#print axioms HalfRuns.Words.reduction
