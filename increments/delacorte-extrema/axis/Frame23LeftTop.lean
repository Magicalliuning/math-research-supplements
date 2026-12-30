import Eight
import Frame23LeftTopCert0
import Frame23LeftTopCert1
import Frame23LeftTopCert2
import Frame23LeftTopCert3

namespace DelacorteRadialBound.Eight
set_option maxHeartbeats 1600000 in
theorem Frame23LeftTop (q : Layout) (h12 : q 11=23) (h24 : q 23=57) (h30 : q 29=63) (h36 : q 35=56) (h42 : q 41=8) (h48 : q 47=7) (h60 : q 59=0)  :
    objective q ≤ 550468 := by
  apply cap
  by_cases n63x15 : q 62 = 15
  · have h63 := n63x15
    by_cases n54x6 : q 53 = 6
    · have h54 := n54x6
      by_cases n40x55 : q 39 = 55
      · have h40 := n40x55
        exact (Pack.D750b7401fb90.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h60) (placed h63)).trans (by decide)
      have k40 : ([55] : List ℕ).contains (q 39).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 55 → ([55] : List ℕ).contains i.val = false) _ n40x55
      rw [← indexed] at k40
      exact (Pack.D1f4ecd90bd45.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h60) (placed h63) k40).trans (by decide)
    by_cases n54x55 : q 53 = 55
    · have h54 := n54x55
      by_cases n56x1 : q 55 = 1
      · have h56 := n56x1
        exact (Pack.Df4dce386f14b.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) (placed h63)).trans (by decide)
      by_cases n56x62 : q 55 = 62
      · have h56 := n56x62
        exact (Pack.D7bac572acedf.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) (placed h63)).trans (by decide)
      have k56 : ([1, 62] : List ℕ).contains (q 55).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → i ≠ 62 → ([1, 62] : List ℕ).contains i.val = false) _ n56x1 n56x62
      rw [← indexed] at k56
      exact (Pack.Df9f3a94b9cd3.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h60) (placed h63) k56).trans (by decide)
    by_cases n54x62 : q 53 = 62
    · have h54 := n54x62
      exact (Pack.D759feb3194e3.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h60) (placed h63)).trans (by decide)
    have k54 : ([6, 55, 62] : List ℕ).contains (q 53).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 6 → i ≠ 55 → i ≠ 62 → ([6, 55, 62] : List ℕ).contains i.val = false) _ n54x6 n54x55 n54x62
    rw [← indexed] at k54
    exact (Pack.D0bda6082fe54.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h60) (placed h63) k54).trans (by decide)
  by_cases n54x55 : q 53 = 55
  · have h54 := n54x55
    by_cases n56x1 : q 55 = 1
    · have h56 := n56x1
      have k63 : ([15] : List ℕ).contains (q 62).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → ([15] : List ℕ).contains i.val = false) _ n63x15
      rw [← indexed] at k63
      exact (Pack.Dba8c3cf7c2bc.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) k63).trans (by decide)
    have k56 : ([1] : List ℕ).contains (q 55).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → ([1] : List ℕ).contains i.val = false) _ n56x1
    rw [← indexed] at k56
    have k63 : ([15] : List ℕ).contains (q 62).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → ([15] : List ℕ).contains i.val = false) _ n63x15
    rw [← indexed] at k63
    exact (Pack.D42780c9914a2.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h60) k56 k63).trans (by decide)
  have k54 : ([55] : List ℕ).contains (q 53).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 55 → ([55] : List ℕ).contains i.val = false) _ n54x55
  rw [← indexed] at k54
  have k63 : ([15] : List ℕ).contains (q 62).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → ([15] : List ℕ).contains i.val = false) _ n63x15
  rw [← indexed] at k63
  exact (Pack.Ddce0c738a00e.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h60) k54 k63).trans (by decide)

end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.Frame23LeftTop
#print axioms DelacorteRadialBound.Eight.Frame23LeftTop
