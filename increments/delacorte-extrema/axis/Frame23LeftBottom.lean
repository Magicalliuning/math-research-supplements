import Eight
import Frame23LeftBottomCert0
import Frame23LeftBottomCert1
import Frame23LeftBottomCert2
import Frame23LeftBottomCert3
import Frame23LeftBottomCert4
import Frame23LeftBottomCert5

namespace DelacorteRadialBound.Eight
set_option maxHeartbeats 1600000 in
theorem Frame23LeftBottom (q : Layout) (h12 : q 11=23) (h24 : q 23=57) (h30 : q 29=63) (h36 : q 35=56) (h42 : q 41=48) (h48 : q 47=7) (h60 : q 59=0)  :
    objective q ≤ 550468 := by
  apply cap
  by_cases n40x15 : q 39 = 15
  · have h40 := n40x15
    by_cases n54x6 : q 53 = 6
    · have h54 := n54x6
      by_cases n45x8 : q 44 = 8
      · have h45 := n45x8
        by_cases n56x62 : q 55 = 62
        · have h56 := n56x62
          by_cases n18x5 : q 17 = 5
          · have h18 := n18x5
            by_cases n20x58 : q 19 = 58
            · have h20 := n20x58
              exact (Pack.Df9a815f5d58f.cap (physical q) (placed h12) (placed h18) (placed h20) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h54) (placed h56) (placed h60)).trans (by decide)
            have k20 : ([58] : List ℕ).contains (q 19).val = false :=
              (by decide +kernel : ∀ i : Fin 64, i ≠ 58 → ([58] : List ℕ).contains i.val = false) _ n20x58
            rw [← indexed] at k20
            exact (Pack.D37c755b2f196.cap (physical q) (placed h12) (placed h18) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h54) (placed h56) (placed h60) k20).trans (by decide)
          have k18 : ([5] : List ℕ).contains (q 17).val = false :=
            (by decide +kernel : ∀ i : Fin 64, i ≠ 5 → ([5] : List ℕ).contains i.val = false) _ n18x5
          rw [← indexed] at k18
          exact (Pack.D946caabece73.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h54) (placed h56) (placed h60) k18).trans (by decide)
        by_cases n56x1 : q 55 = 1
        · have h56 := n56x1
          by_cases n18x5 : q 17 = 5
          · have h18 := n18x5
            by_cases n20x61 : q 19 = 61
            · have h20 := n20x61
              exact (Pack.D760f487ddc2e.cap (physical q) (placed h12) (placed h18) (placed h20) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h54) (placed h56) (placed h60)).trans (by decide)
            have k20 : ([61] : List ℕ).contains (q 19).val = false :=
              (by decide +kernel : ∀ i : Fin 64, i ≠ 61 → ([61] : List ℕ).contains i.val = false) _ n20x61
            rw [← indexed] at k20
            exact (Pack.De463cca47c6c.cap (physical q) (placed h12) (placed h18) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h54) (placed h56) (placed h60) k20).trans (by decide)
          have k18 : ([5] : List ℕ).contains (q 17).val = false :=
            (by decide +kernel : ∀ i : Fin 64, i ≠ 5 → ([5] : List ℕ).contains i.val = false) _ n18x5
          rw [← indexed] at k18
          exact (Pack.D5d9b9e95d6b9.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h54) (placed h56) (placed h60) k18).trans (by decide)
        have k56 : ([1, 62] : List ℕ).contains (q 55).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → i ≠ 62 → ([1, 62] : List ℕ).contains i.val = false) _ n56x1 n56x62
        rw [← indexed] at k56
        exact (Pack.D915ccc780c1b.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h54) (placed h60) k56).trans (by decide)
      by_cases n45x1 : q 44 = 1
      · have h45 := n45x1
        exact (Pack.D5706a3234a8c.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h54) (placed h60)).trans (by decide)
      have k45 : ([1, 8] : List ℕ).contains (q 44).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → i ≠ 8 → ([1, 8] : List ℕ).contains i.val = false) _ n45x1 n45x8
      rw [← indexed] at k45
      exact (Pack.Dd0fa992d1d74.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h60) k45).trans (by decide)
    by_cases n54x55 : q 53 = 55
    · have h54 := n54x55
      by_cases n45x6 : q 44 = 6
      · have h45 := n45x6
        exact (Pack.D73f6386a34d9.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h54) (placed h60)).trans (by decide)
      by_cases n45x8 : q 44 = 8
      · have h45 := n45x8
        exact (Pack.D6f10a028900b.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h54) (placed h60)).trans (by decide)
      have k45 : ([6, 8] : List ℕ).contains (q 44).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 6 → i ≠ 8 → ([6, 8] : List ℕ).contains i.val = false) _ n45x6 n45x8
      rw [← indexed] at k45
      exact (Pack.D0f2116027e35.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h60) k45).trans (by decide)
    by_cases n54x1 : q 53 = 1
    · have h54 := n54x1
      exact (Pack.D3640b67417ad.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h60)).trans (by decide)
    have k54 : ([1, 6, 55] : List ℕ).contains (q 53).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → i ≠ 6 → i ≠ 55 → ([1, 6, 55] : List ℕ).contains i.val = false) _ n54x1 n54x6 n54x55
    rw [← indexed] at k54
    exact (Pack.D19b70e36708c.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h60) k54).trans (by decide)
  by_cases n40x62 : q 39 = 62
  · have h40 := n40x62
    exact (Pack.D9e9621294fe7.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h60)).trans (by decide)
  by_cases n40x55 : q 39 = 55
  · have h40 := n40x55
    by_cases n54x15 : q 53 = 15
    · have h54 := n54x15
      exact (Pack.D85c4a0b2e0ef.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h60)).trans (by decide)
    have k54 : ([15] : List ℕ).contains (q 53).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → ([15] : List ℕ).contains i.val = false) _ n54x15
    rw [← indexed] at k54
    exact (Pack.D1cb97ea4642e.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h60) k54).trans (by decide)
  have k40 : ([15, 55, 62] : List ℕ).contains (q 39).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → i ≠ 55 → i ≠ 62 → ([15, 55, 62] : List ℕ).contains i.val = false) _ n40x15 n40x55 n40x62
  rw [← indexed] at k40
  exact (Pack.D0bd5d0c7fd28.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h60) k40).trans (by decide)

end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.Frame23LeftBottom
#print axioms DelacorteRadialBound.Eight.Frame23LeftBottom
