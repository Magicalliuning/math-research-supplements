import Chain58
import Frame58Upper
namespace DelacorteRadialBound.Eight

theorem finish58 (q : Layout) (h : frame58 q) : objective q ≤ 550468 := by
  obtain ⟨h60,h30,h48,h36,h24,h12,h42,h54,h18,h63,h45,h40,h20,h28,h56,h16,h32,h64,h27,h15,h25,h50,h10⟩ := h
  exact Frame58Upper q h10 h12 h15 h16 h18 h20 h24 h25 h27 h28 h30 h32 h36 h40 h42 h45 h48 h50 h54 h56 h60 h63 h64

end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.finish58
#print axioms DelacorteRadialBound.Eight.finish58
