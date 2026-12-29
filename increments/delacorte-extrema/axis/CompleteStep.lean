import Chains
import Finish61
import Finish58
namespace DelacorteRadialBound.Eight

theorem upper (q : Layout) (a : q 59=0) (b : q 29=63) (c : q 47=7) (d : q 35=56)
    (e : q 23=57) (f : q 11=23 ∨ q 11=47) : objective q ≤ 550468 :=
  both_chains.mpr ⟨finish58,finish61⟩ q ⟨a,b,c,d,e,f⟩

end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.upper
#print axioms DelacorteRadialBound.Eight.upper
