import LeftTop
import LeftBottom
namespace DelacorteRadialBound.Eight

theorem left (q : Layout) (a : q 59=0) (b : q 29=63) (c : q 47=7) (d : q 35=56)
    (e : q 23=57) (f : q 11=23 ∨ q 11=47) (g : q 41=8 ∨ q 41=48) :
    objective q ≤ 550468 := by
  rcases g with g|g
  · exact noEight q a b c d e f g
  · exact noFortyEight q a b c d e f g
end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.left
#print axioms DelacorteRadialBound.Eight.left
