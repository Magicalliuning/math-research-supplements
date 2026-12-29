import TwoPairs
import Root61x27n
import Root61x15n
import Root61x9n
import Root61x25t46
import Root61x25t39
import Root61x25n
import Root61x50n
import Root61x14n
import Root61x8n

namespace DelacorteRadialBound.Eight

def frame61 (q : Layout) : Prop :=
    q 59=0 ∧ q 29=63 ∧ q 47=7 ∧ q 35=56 ∧ q 23=57 ∧
    q 11=23 ∧ q 41=62 ∧ q 53=1 ∧ q 17=47 ∧ q 62=6 ∧
    q 44=48 ∧ q 39=15 ∧ q 19=61 ∧ q 27=55 ∧ q 55=8 ∧
    q 15=49 ∧ q 31=5 ∧ q 63=58 ∧ q 26=54 ∧ q 14=14 ∧
    q 8=13 ∧ q 24=22 ∧ q 49=40 ∧ q 13=9 ∧ q 7=53

theorem chain61 (q : Layout) (p : tight q) (h20 : q 19=61) (h32 : q 31=5) (h64 : q 63=58)
    (ex : 550468 < objective q) : frame61 q := by
  obtain ⟨⟨h60,h30,h48,h36,h24,h42,h12,h54,h18,h63,_⟩,h45,h40,h28,h56,h16⟩ := p
  have ne : ¬ siteScore (physical q) ≤ 137617 := fun t => ex.not_ge (cap q t)
  have h27 : q 26=54 := by
    by_contra hx
    have mask := avoid hx
    rw [← indexed] at mask
    exact ne ((Pack.Root61x27n.cap (physical q)
      (placed h60) (placed h30) (placed h48) (placed h36) (placed h24)
      (placed h12) (placed h42) (placed h54) (placed h18) (placed h63)
      (placed h45) (placed h40) (placed h20) (placed h28) (placed h56)
      (placed h16) (placed h32) (placed h64) mask).trans (by decide))
  have h15 : q 14=14 := by
    by_contra hx
    have mask := avoid hx
    rw [← indexed] at mask
    exact ne ((Pack.Root61x15n.cap (physical q)
      (placed h60) (placed h30) (placed h48) (placed h36) (placed h24)
      (placed h12) (placed h42) (placed h54) (placed h18) (placed h63)
      (placed h45) (placed h40) (placed h20) (placed h28) (placed h56)
      (placed h16) (placed h32) (placed h64) (placed h27) mask).trans (by decide))
  have h9 : q 8=13 := by
    by_contra hx
    have mask := avoid hx
    rw [← indexed] at mask
    exact ne ((Pack.Root61x9n.cap (physical q)
      (placed h60) (placed h30) (placed h48) (placed h36) (placed h24)
      (placed h12) (placed h42) (placed h54) (placed h18) (placed h63)
      (placed h45) (placed h40) (placed h20) (placed h28) (placed h56)
      (placed h16) (placed h32) (placed h64) (placed h27) (placed h15) mask).trans (by decide))
  have h25 : q 24=22 := by
    by_contra hx
    by_cases eq46 : q 24=46
    · exact ne ((Pack.Root61x25t46.cap (physical q)
        (placed h60) (placed h30) (placed h48) (placed h36) (placed h24)
        (placed h12) (placed h42) (placed h54) (placed h18) (placed h63)
        (placed h45) (placed h40) (placed h20) (placed h28) (placed h56)
        (placed h16) (placed h32) (placed h64) (placed h27) (placed h15)
        (placed h9) (placed eq46)).trans (by decide))
    by_cases eq39 : q 24=39
    · exact ne ((Pack.Root61x25t39.cap (physical q)
        (placed h60) (placed h30) (placed h48) (placed h36) (placed h24)
        (placed h12) (placed h42) (placed h54) (placed h18) (placed h63)
        (placed h45) (placed h40) (placed h20) (placed h28) (placed h56)
        (placed h16) (placed h32) (placed h64) (placed h27) (placed h15)
        (placed h9) (placed eq39)).trans (by decide))
    have mask : ([22, 46, 39] : List ℕ).contains (q 24).val = false :=
      (by decide +kernel : ∀ v : Fin 64, v ≠ 22 → v ≠ 46 → v ≠ 39 →
        ([22, 46, 39] : List ℕ).contains v.val = false) _ hx eq46 eq39
    rw [← indexed] at mask
    exact ne ((Pack.Root61x25n.cap (physical q)
      (placed h60) (placed h30) (placed h48) (placed h36) (placed h24)
      (placed h12) (placed h42) (placed h54) (placed h18) (placed h63)
      (placed h45) (placed h40) (placed h20) (placed h28) (placed h56)
      (placed h16) (placed h32) (placed h64) (placed h27) (placed h15)
      (placed h9) mask).trans (by decide))
  have h50 : q 49=40 := by
    by_contra hx
    have mask := avoid hx
    rw [← indexed] at mask
    exact ne ((Pack.Root61x50n.cap (physical q)
      (placed h60) (placed h30) (placed h48) (placed h36) (placed h24)
      (placed h12) (placed h42) (placed h54) (placed h18) (placed h63)
      (placed h45) (placed h40) (placed h20) (placed h28) (placed h56)
      (placed h16) (placed h32) (placed h64) (placed h27) (placed h15)
      (placed h9) (placed h25) mask).trans (by decide))
  have h14 : q 13=9 := by
    by_contra hx
    have mask := avoid hx
    rw [← indexed] at mask
    exact ne ((Pack.Root61x14n.cap (physical q)
      (placed h60) (placed h30) (placed h48) (placed h36) (placed h24)
      (placed h12) (placed h42) (placed h54) (placed h18) (placed h63)
      (placed h45) (placed h40) (placed h20) (placed h28) (placed h56)
      (placed h16) (placed h32) (placed h64) (placed h27) (placed h15)
      (placed h9) (placed h25) (placed h50) mask).trans (by decide))
  have h8 : q 7=53 := by
    by_contra hx
    have mask := avoid hx
    rw [← indexed] at mask
    exact ne ((Pack.Root61x8n.cap (physical q)
      (placed h60) (placed h30) (placed h48) (placed h36) (placed h24)
      (placed h12) (placed h42) (placed h54) (placed h18) (placed h63)
      (placed h45) (placed h40) (placed h20) (placed h28) (placed h56)
      (placed h16) (placed h32) (placed h64) (placed h27) (placed h15)
      (placed h9) (placed h25) (placed h50) (placed h14) mask).trans (by decide))
  exact ⟨h60,h30,h48,h36,h24,h12,h42,h54,h18,h63,h45,h40,h20,h28,h56,h16,h32,h64,h27,h15,h9,h25,h50,h14,h8⟩

theorem included61 (q : Layout) (h : frame61 q) : inherited q := by
  obtain ⟨h60,h30,h48,h36,h24,h12,_⟩ := h
  exact ⟨h60,h30,h48,h36,h24,.inl h12⟩
end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.chain61
#print axioms DelacorteRadialBound.Eight.chain61
#print axioms DelacorteRadialBound.Eight.included61
