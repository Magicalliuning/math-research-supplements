import Chain61
import Frame61Upper
namespace DelacorteRadialBound.Eight

theorem finish61 (q : Layout) (h : frame61 q) : objective q ≤ 550468 := by
  obtain ⟨h60,h30,h48,h36,h24,h12,h42,h54,h18,h63,h45,h40,h20,h28,h56,h16,h32,h64,h27,h15,h9,h25,h50,h14,h8⟩ := h
  exact Frame61Upper q h8 h9 h12 h14 h15 h16 h18 h20 h24 h25 h27 h28 h30 h32 h36 h40 h42 h45 h48 h50 h54 h56 h60 h63 h64

end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.finish61
#print axioms DelacorteRadialBound.Eight.finish61
