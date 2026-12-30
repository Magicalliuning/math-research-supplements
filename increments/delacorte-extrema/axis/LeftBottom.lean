import Frame23LeftBottom
import Frame47LeftBottom
namespace DelacorteRadialBound.Eight

theorem noFortyEight (q : Layout) (a : q 59=0) (b : q 29=63) (c : q 47=7) (d : q 35=56)
    (e : q 23=57) (f : q 11=23 ∨ q 11=47) (g : q 41=48) : objective q ≤ 550468 := by
  rcases f with t|t
  · exact Frame23LeftBottom q t e b d g c a
  · exact Frame47LeftBottom q t e b d g c a

end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.noFortyEight
#print axioms DelacorteRadialBound.Eight.noFortyEight
