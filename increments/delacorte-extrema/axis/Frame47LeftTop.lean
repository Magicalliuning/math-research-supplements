import Eight
import Frame47LeftTopCert0
import Frame47LeftTopCert1
import Frame47LeftTopCert2
import Frame47LeftTopCert3
import Frame47LeftTopCert4

namespace DelacorteRadialBound.Eight
set_option maxHeartbeats 1600000 in
theorem Frame47LeftTop (q : Layout) (h12 : q 11=47) (h24 : q 23=57) (h30 : q 29=63) (h36 : q 35=56) (h42 : q 41=8) (h48 : q 47=7) (h60 : q 59=0)  :
    objective q ≤ 550468 := by
  apply cap
  by_cases n63x15 : q 62 = 15
  · have h63 := n63x15
    by_cases n40x55 : q 39 = 55
    · have h40 := n40x55
      by_cases n54x6 : q 53 = 6
      · have h54 := n54x6
        by_cases n56x1 : q 55 = 1
        · have h56 := n56x1
          by_cases n18x5 : q 17 = 5
          · have h18 := n18x5
            exact (Pack.D54fb05307cc8.cap (physical q) (placed h12) (placed h18) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) (placed h63)).trans (by decide)
          by_cases n18x23 : q 17 = 23
          · have h18 := n18x23
            exact (Pack.Dfe71f0dae012.cap (physical q) (placed h12) (placed h18) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) (placed h63)).trans (by decide)
          have k18 : ([5, 23] : List ℕ).contains (q 17).val = false :=
            (by decide +kernel : ∀ i : Fin 64, i ≠ 5 → i ≠ 23 → ([5, 23] : List ℕ).contains i.val = false) _ n18x5 n18x23
          rw [← indexed] at k18
          exact (Pack.Dc28947a144d1.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) (placed h63) k18).trans (by decide)
        have k56 : ([1] : List ℕ).contains (q 55).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → ([1] : List ℕ).contains i.val = false) _ n56x1
        rw [← indexed] at k56
        exact (Pack.D4895311ac5d8.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h60) (placed h63) k56).trans (by decide)
      by_cases n54x1 : q 53 = 1
      · have h54 := n54x1
        exact (Pack.D6a29c3376af4.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h60) (placed h63)).trans (by decide)
      have k54 : ([1, 6] : List ℕ).contains (q 53).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → i ≠ 6 → ([1, 6] : List ℕ).contains i.val = false) _ n54x1 n54x6
      rw [← indexed] at k54
      exact (Pack.Dc31daabf506e.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h60) (placed h63) k54).trans (by decide)
    by_cases n40x62 : q 39 = 62
    · have h40 := n40x62
      by_cases n56x1 : q 55 = 1
      · have h56 := n56x1
        exact (Pack.D051c42d09cb4.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h56) (placed h60) (placed h63)).trans (by decide)
      have k56 : ([1] : List ℕ).contains (q 55).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → ([1] : List ℕ).contains i.val = false) _ n56x1
      rw [← indexed] at k56
      exact (Pack.Db4059d49ee6f.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h60) (placed h63) k56).trans (by decide)
    by_cases n40x6 : q 39 = 6
    · have h40 := n40x6
      by_cases n54x55 : q 53 = 55
      · have h54 := n54x55
        exact (Pack.D2ea1d90ad23b.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h60) (placed h63)).trans (by decide)
      have k54 : ([55] : List ℕ).contains (q 53).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 55 → ([55] : List ℕ).contains i.val = false) _ n54x55
      rw [← indexed] at k54
      exact (Pack.D4dc88906d0e8.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h60) (placed h63) k54).trans (by decide)
    have k40 : ([6, 55, 62] : List ℕ).contains (q 39).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 6 → i ≠ 55 → i ≠ 62 → ([6, 55, 62] : List ℕ).contains i.val = false) _ n40x6 n40x55 n40x62
    rw [← indexed] at k40
    exact (Pack.Dc4ab9954f02f.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h60) (placed h63) k40).trans (by decide)
  by_cases n40x15 : q 39 = 15
  · have h40 := n40x15
    by_cases n56x62 : q 55 = 62
    · have h56 := n56x62
      have k63 : ([15] : List ℕ).contains (q 62).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → ([15] : List ℕ).contains i.val = false) _ n63x15
      rw [← indexed] at k63
      exact (Pack.D7c9e16bb2031.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h56) (placed h60) k63).trans (by decide)
    have k56 : ([62] : List ℕ).contains (q 55).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 62 → ([62] : List ℕ).contains i.val = false) _ n56x62
    rw [← indexed] at k56
    have k63 : ([15] : List ℕ).contains (q 62).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → ([15] : List ℕ).contains i.val = false) _ n63x15
    rw [← indexed] at k63
    exact (Pack.Daba8f7cafe26.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h60) k56 k63).trans (by decide)
  by_cases n40x55 : q 39 = 55
  · have h40 := n40x55
    have k63 : ([15] : List ℕ).contains (q 62).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → ([15] : List ℕ).contains i.val = false) _ n63x15
    rw [← indexed] at k63
    exact (Pack.D7f9c4747fdd9.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h60) k63).trans (by decide)
  have k40 : ([15, 55] : List ℕ).contains (q 39).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → i ≠ 55 → ([15, 55] : List ℕ).contains i.val = false) _ n40x15 n40x55
  rw [← indexed] at k40
  have k63 : ([15] : List ℕ).contains (q 62).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → ([15] : List ℕ).contains i.val = false) _ n63x15
  rw [← indexed] at k63
  exact (Pack.Dab70eda80a23.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h60) k40 k63).trans (by decide)

end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.Frame47LeftTop
#print axioms DelacorteRadialBound.Eight.Frame47LeftTop
