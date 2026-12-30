import TwoPairs
import Root58x27n
import Root58x15n
import Root58x25t46
import Root58x25n
import Root58x50n
import Root58x10n

namespace DelacorteRadialBound.Eight

def frame58 (q : Layout) : Prop :=
    q 59=0 ∧ q 29=63 ∧ q 47=7 ∧ q 35=56 ∧ q 23=57 ∧
    q 11=23 ∧ q 41=62 ∧ q 53=1 ∧ q 17=47 ∧ q 62=6 ∧
    q 44=48 ∧ q 39=15 ∧ q 19=58 ∧ q 27=55 ∧ q 55=8 ∧
    q 15=49 ∧ q 31=2 ∧ q 63=61 ∧ q 26=54 ∧ q 14=14 ∧
    q 24=22 ∧ q 49=40 ∧ q 9=4

theorem chain58 (q : Layout) (p : tight q) (h20 : q 19=58) (h32 : q 31=2) (h64 : q 63=61)
    (ex : 550468 < objective q) : frame58 q := by
  obtain ⟨⟨h60,h30,h48,h36,h24,h42,h12,h54,h18,h63,_⟩,h45,h40,h28,h56,h16⟩ := p
  have ne : ¬ siteScore (physical q) ≤ 137617 := fun t => ex.not_ge (cap q t)
  have h27 : q 26=54 := by
    by_contra hx
    have mask := avoid hx
    rw [← indexed] at mask
    exact ne ((Pack.Root58x27n.cap (physical q)
      (placed h60) (placed h30) (placed h48) (placed h36) (placed h24)
      (placed h12) (placed h42) (placed h54) (placed h18) (placed h63)
      (placed h45) (placed h40) (placed h20) (placed h28) (placed h56)
      (placed h16) (placed h32) (placed h64) mask).trans (by decide))
  have h15 : q 14=14 := by
    by_contra hx
    have mask := avoid hx
    rw [← indexed] at mask
    exact ne ((Pack.Root58x15n.cap (physical q)
      (placed h60) (placed h30) (placed h48) (placed h36) (placed h24)
      (placed h12) (placed h42) (placed h54) (placed h18) (placed h63)
      (placed h45) (placed h40) (placed h20) (placed h28) (placed h56)
      (placed h16) (placed h32) (placed h64) (placed h27) mask).trans (by decide))
  have h25 : q 24=22 := by
    by_contra hx
    by_cases eq46 : q 24=46
    · exact ne ((Pack.Root58x25t46.cap (physical q)
        (placed h60) (placed h30) (placed h48) (placed h36) (placed h24)
        (placed h12) (placed h42) (placed h54) (placed h18) (placed h63)
        (placed h45) (placed h40) (placed h20) (placed h28) (placed h56)
        (placed h16) (placed h32) (placed h64) (placed h27) (placed h15)
        (placed eq46)).trans (by decide))
    have mask := avoidTwo hx eq46
    rw [← indexed] at mask
    exact ne ((Pack.Root58x25n.cap (physical q)
      (placed h60) (placed h30) (placed h48) (placed h36) (placed h24)
      (placed h12) (placed h42) (placed h54) (placed h18) (placed h63)
      (placed h45) (placed h40) (placed h20) (placed h28) (placed h56)
      (placed h16) (placed h32) (placed h64) (placed h27) (placed h15) mask).trans (by decide))
  have h50 : q 49=40 := by
    by_contra hx
    have mask := avoid hx
    rw [← indexed] at mask
    exact ne ((Pack.Root58x50n.cap (physical q)
      (placed h60) (placed h30) (placed h48) (placed h36) (placed h24)
      (placed h12) (placed h42) (placed h54) (placed h18) (placed h63)
      (placed h45) (placed h40) (placed h20) (placed h28) (placed h56)
      (placed h16) (placed h32) (placed h64) (placed h27) (placed h15)
      (placed h25) mask).trans (by decide))
  have h10 : q 9=4 := by
    by_contra hx
    have mask := avoid hx
    rw [← indexed] at mask
    exact ne ((Pack.Root58x10n.cap (physical q)
      (placed h60) (placed h30) (placed h48) (placed h36) (placed h24)
      (placed h12) (placed h42) (placed h54) (placed h18) (placed h63)
      (placed h45) (placed h40) (placed h20) (placed h28) (placed h56)
      (placed h16) (placed h32) (placed h64) (placed h27) (placed h15)
      (placed h25) (placed h50) mask).trans (by decide))
  exact ⟨h60,h30,h48,h36,h24,h12,h42,h54,h18,h63,h45,h40,h20,h28,h56,h16,h32,h64,h27,h15,h25,h50,h10⟩

theorem included58 (q : Layout) (h : frame58 q) : inherited q := by
  obtain ⟨h60,h30,h48,h36,h24,h12,_⟩ := h
  exact ⟨h60,h30,h48,h36,h24,.inl h12⟩
end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.chain58
#print axioms DelacorteRadialBound.Eight.chain58
#print axioms DelacorteRadialBound.Eight.included58
