import TernaryWindow
import FoldedOrbit
import FoldedRelations
import BlockCarry
import CoupledBlocks
import WordArithmetic
import WordBridge
import MixedExpansion
import MixedBounds
import MixedSix
import Repunit105
import TowerHead
import TowerSites
import TowerGrowth
import PrefixTree
import SevenTable
import SevenTree
import Normalize
import MixedEight
import FactorPackets
import FactorCore
import FactorRead
import FactorPath
import FactorAP
import FactorBounds
import FactorSpacing
import RatioCarry
import RatioTable
import RatioGeom
import RatioBridge
import FactorCode
import FactorUnique
import TailCarry
import TailReturn
import ThreeStep
import ThreeBlock
import PairReturn
import RootCube
import TuneStep
import TuneDigit
import RatioNear
import RatioDensity
import TuneBoth
import SmoothVal
import SmoothBase
import SmoothWindow
import SmoothOrder
import SmoothSeed
import HighGrid
import LowSquare
import HighBand
import HighTarget
import PacketSign
import SignSplit
import SignOrder
import SignFree
import LiftEnds
import TunedEnds
import FreeDigits
import AtSite
import OffsetLine
import OffsetBlock
import SharpFace
import SharpCarry
import SharpExtract
import SharpCore
import SharpBounds
import SharpLaw
import SharpResult
import SharpWords
import SharpPatterns
import SharpExact
import SharpAttain
import SharpReal
import ShortBranch
import SignSquare
import EvenStep
import JointCarry
import JointExpand
import JointFrame
import JointShape
import JointBound
import JointUpper
import JointOpt
import PrimitiveOrder
import JointReal
import CubeSharp
import CrossCore
import CrossTrit
import CrossLaw
import CrossGap
import CrossMass
import CrossFine
import CrossSlope
import CrossSum
import CrossJump
import CrossOnly
import CrossResult
import RunPattern
import RunShape
import RunBits
import RunLaw
import InverseParam
import InverseBlocks
import InverseValues
import RunGap
import RunStrict
import InverseWord
import InverseZero
import InverseFormula
import InverseCarry
import InverseTest
import InverseExact
import TerminalShape
import TerminalQR
import TerminalThree
import TerminalRule
import RotateSum
import RotateTrit
import RotateEnd
import RotatePrime
import CyclicQR
import ThreeScale
import Border
import BorderGap
import ExtendWord
import TripleAttain
import ReturnLock
import ReturnFirst
import CyclicLift
import PrefixStep
import PrefixFar
import PrefixMass
import PrefixBound
import ForcedK
import ForcedFace
import Lucas
import BackShift
import BackFlat
import BackModel
import BackLock
import BackGap
import TerminalSeventy
import TerminalSplit
import TerminalFactors
import TerminalClasses
import Conjugate
import PhaseTable
import PhaseFilter
import PhaseWord
import PhasePower
import PhaseBound
import TerminalScreen

namespace HalfRuns
namespace Words
open _root_.HalfRuns.Cross _root_.HalfRuns.Sharp

/-- The remaining statement still has to rule out the windows
satisfying these conditions. All conditions are necessary. -/
structure Necessary (L x y : ℕ) : Prop where
  screens : Screens L x y
  bounds : ∀ e t : ℕ, 2≤e → e<t → 3*t+1≤L → 3^e ∣ x^2 → ¬3^(e+1) ∣ x^2 →
    3*(3^t)^2≤2*km t (x^2)+3^e ∧
    9*(3^t)^2+5*3^e*3^t+6*3^e≤6*kp t (x^2)
  gap : ∀ e t u s r : ℕ, 2≤e → e<t → t<u → 3*u+1≤L →
    3^e ∣ x^2 → ¬3^(e+1) ∣ x^2 → Small t (x^2) s → Small u (x^2) r → 3*t<2*u
  exact_pair : ∀ t u s r : ℕ, 3≤t → t<u → u≤2*t → 3*u+1≤L → x^2%27=9 →
    Small t (x^2) s → Small u (x^2) r →
    Inverse.Okay t u ∧ ∃ a q : ℕ, Inverse.Param t u a q ∧
      s=q%2 ∧ r=a%2 ∧ x^2%3^(3*u+1)=Inverse.word u a
  chain : ∀ t u v : ℕ, ∀ ts : List ℕ, x^2%27=9 → 3*v+1≤L → t<u → u<v →
    Hit (x^2) u → Hit (x^2) v → (t::ts).Pairwise (· > ·) →
    (∀ i∈t::ts, Hit (x^2) i) → 2*u+t+ts.sum≤v ∧ lucas (2*(ts.length+3))≤v
  four : ∀ j t u v : ℕ, x^2%27=9 → 3*v+1≤L → j<t → t<u → u<v → Hit (x^2) j →
    Hit (x^2) t → Hit (x^2) u → Hit (x^2) v → 2*u+2*t≤v ∨ 3*u≤v+t
  last : ∀ u s : ℕ, L=3*u+1 → 3≤u → x^2%27=9 → Small u (x^2) s →
    s=0 ∧ Terminal.Possible u
  last_pair : ∀ t u s r : ℕ, L=3*u+1 → 3≤t → t<u → u<2*t → x^2%27=9 →
    Small t (x^2) s → Small u (x^2) r →
    Terminal.Allowed u ∧ 13 ∣ y ∧ 3*t+3≤2*u ∧ s=1 ∧ r=0 ∧ Terminal.Sparse u

theorem necessary_iff {L x y : ℕ} (hw : SFAWindow L x y) :
    Necessary L x y ↔ MirrorDigits L (x^2) := by
  refine ⟨fun h => (screens_iff hw).mp h.screens,?_⟩
  intro hm
  have low {n : ℕ} (hn : n≤L) : MirrorDigits n (x^2) := fun i hi => hm i (le_trans hi hn)
  refine ⟨(screens_iff hw).mpr hm,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e t he ht hl hx hn
    exact ⟨(minimum_minus he ht hx hn (low hl)).1,(minimum_plus he ht hx hn (low hl)).1⟩
  · intro e t u s r he ht hu hl hx hn hs hr
    exact Span.strict he ht hu hx hn (low hl) hs hr
  · intro t u s r ht hu hv hl hx hs hr
    have hh : Inverse.Return t u := ⟨x^2,s,r,hx,low hl,hs,hr⟩
    obtain ⟨h1,h2,h3,h4⟩ := (Inverse.classification ht hu hv).mp hh
    obtain ⟨a,q,f⟩ := Inverse.choose ht h1 h2 h3
    exact ⟨h4,a,q,f,f.unique h3 hx (low hl) hs hr⟩
  · intro t u v ts hx he hu hv hh hi ho hl
    exact ⟨(sum_rule ts hx (low he) hu hv hh hi ho hl).1,
      (heights ts hx (low he) hu hv hh hi ho hl).1⟩
  · intro j t u v hx he hj ht hu ha hb hc hd
    exact Back.fourth hx (low he) hj ht hu ha hb hc hd
  · intro u s he hu hx hs
    subst L
    exact Terminal.screen hw hu hx hm hs
  · intro t u s r he ht hu hv hx hs hr
    subst L
    obtain ⟨h1,h2,h3,h4,h5⟩ := Terminal.six_classes hw ht hu hv hx hm hs hr
    exact ⟨h1,h2,h3,h4,h5,Phase.bound hw ht hu hv hx hm hs hr⟩

def Remaining : Prop :=
  ∀ L x y : ℕ, SFAWindow L x y → PrimitiveCode L (x^2) → ¬ Necessary L x y

/-- Equivalence only. No theorem in this file asserts Remaining. -/
theorem official_iff : OMA.R_oeis_a402459_R2.H1 ↔ Remaining := by
  rw [reduction]
  constructor
  · intro h L x y hw hp hn
    exact h L x y hw hp hn.screens
  · intro h L x y hw hp hs
    exact h L x y hw hp ((necessary_iff hw).mpr ((screens_iff hw).mp hs))

end Words
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Words.necessary_iff
#print axioms HalfRuns.Words.official_iff
