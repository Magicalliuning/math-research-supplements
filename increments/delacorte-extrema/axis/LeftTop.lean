import Frame23LeftTop
import Frame47LeftTop
namespace DelacorteRadialBound.Eight

theorem noEight (q : Layout) (a : q 59=0) (b : q 29=63) (c : q 47=7) (d : q 35=56)
    (e : q 23=57) (f : q 11=23 ∨ q 11=47) (g : q 41=8) : objective q ≤ 550468 := by
  rcases f with t|t
  · exact Frame23LeftTop q t e b d g c a
  · exact Frame47LeftTop q t e b d g c a

end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.noEight
#print axioms DelacorteRadialBound.Eight.noEight
