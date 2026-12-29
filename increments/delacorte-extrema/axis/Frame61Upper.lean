import Eight
import Frame61UpperCert0
import Frame61UpperCert1

namespace DelacorteRadialBound.Eight
set_option maxHeartbeats 1600000 in
theorem Frame61Upper (q : Layout) (h8 : q 7=53) (h9 : q 8=13) (h12 : q 11=23) (h14 : q 13=9) (h15 : q 14=14) (h16 : q 15=49) (h18 : q 17=47) (h20 : q 19=61) (h24 : q 23=57) (h25 : q 24=22) (h27 : q 26=54) (h28 : q 27=55) (h30 : q 29=63) (h32 : q 31=5) (h36 : q 35=56) (h40 : q 39=15) (h42 : q 41=62) (h45 : q 44=48) (h48 : q 47=7) (h50 : q 49=40) (h54 : q 53=1) (h56 : q 55=8) (h60 : q 59=0) (h63 : q 62=6) (h64 : q 63=58)  :
    objective q ≤ 550468 := by
  apply cap
  by_cases n35x59 : q 34 = 59
  · have h35 := n35x59
    by_cases n6x17 : q 5 = 17
    · have h6 := n6x17
      exact (Pack.Dd727cfc74701.cap (physical q) (placed h6) (placed h8) (placed h9) (placed h12) (placed h14) (placed h15) (placed h16) (placed h18) (placed h20) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64)).trans (by decide)
    have k6 : ([17] : List ℕ).contains (q 5).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 17 → ([17] : List ℕ).contains i.val = false) _ n6x17
    rw [← indexed] at k6
    exact (Pack.D8d2f70ca9ef3.cap (physical q) (placed h8) (placed h9) (placed h12) (placed h14) (placed h15) (placed h16) (placed h18) (placed h20) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k6).trans (by decide)
  by_cases n6x17 : q 5 = 17
  · have h6 := n6x17
    have k35 : ([59] : List ℕ).contains (q 34).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 59 → ([59] : List ℕ).contains i.val = false) _ n35x59
    rw [← indexed] at k35
    exact (Pack.Dd3cc0d2c5451.cap (physical q) (placed h6) (placed h8) (placed h9) (placed h12) (placed h14) (placed h15) (placed h16) (placed h18) (placed h20) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k35).trans (by decide)
  have k6 : ([17] : List ℕ).contains (q 5).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 17 → ([17] : List ℕ).contains i.val = false) _ n6x17
  rw [← indexed] at k6
  have k35 : ([59] : List ℕ).contains (q 34).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 59 → ([59] : List ℕ).contains i.val = false) _ n35x59
  rw [← indexed] at k35
  exact (Pack.D50a28de9536d.cap (physical q) (placed h8) (placed h9) (placed h12) (placed h14) (placed h15) (placed h16) (placed h18) (placed h20) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k6 k35).trans (by decide)

end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.Frame61Upper
#print axioms DelacorteRadialBound.Eight.Frame61Upper
