import Eight
import Frame47LeftBottomCert0
import Frame47LeftBottomCert1
import Frame47LeftBottomCert2
import Frame47LeftBottomCert3
import Frame47LeftBottomCert4

namespace DelacorteRadialBound.Eight
set_option maxHeartbeats 1600000 in
theorem Frame47LeftBottom (q : Layout) (h12 : q 11=47) (h24 : q 23=57) (h30 : q 29=63) (h36 : q 35=56) (h42 : q 41=48) (h48 : q 47=7) (h60 : q 59=0)  :
    objective q ≤ 550468 := by
  apply cap
  by_cases n63x55 : q 62 = 55
  · have h63 := n63x55
    by_cases n20x58 : q 19 = 58
    · have h20 := n20x58
      by_cases n54x6 : q 53 = 6
      · have h54 := n54x6
        by_cases n56x62 : q 55 = 62
        · have h56 := n56x62
          exact (Pack.D11b52f35d6c8.cap (physical q) (placed h12) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) (placed h63)).trans (by decide)
        have k56 : ([62] : List ℕ).contains (q 55).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 62 → ([62] : List ℕ).contains i.val = false) _ n56x62
        rw [← indexed] at k56
        exact (Pack.Da609d3fdcb39.cap (physical q) (placed h12) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h60) (placed h63) k56).trans (by decide)
      have k54 : ([6] : List ℕ).contains (q 53).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 6 → ([6] : List ℕ).contains i.val = false) _ n54x6
      rw [← indexed] at k54
      exact (Pack.D927b1b981daa.cap (physical q) (placed h12) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h60) (placed h63) k54).trans (by decide)
    by_cases n20x61 : q 19 = 61
    · have h20 := n20x61
      by_cases n54x6 : q 53 = 6
      · have h54 := n54x6
        by_cases n56x1 : q 55 = 1
        · have h56 := n56x1
          by_cases n18x5 : q 17 = 5
          · have h18 := n18x5
            exact (Pack.D9c1f92ebc783.cap (physical q) (placed h12) (placed h18) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) (placed h63)).trans (by decide)
          have k18 : ([5] : List ℕ).contains (q 17).val = false :=
            (by decide +kernel : ∀ i : Fin 64, i ≠ 5 → ([5] : List ℕ).contains i.val = false) _ n18x5
          rw [← indexed] at k18
          exact (Pack.Dd3c070746725.cap (physical q) (placed h12) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) (placed h63) k18).trans (by decide)
        by_cases n56x62 : q 55 = 62
        · have h56 := n56x62
          by_cases n18x5 : q 17 = 5
          · have h18 := n18x5
            exact (Pack.Def266ddd87d5.cap (physical q) (placed h12) (placed h18) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) (placed h63)).trans (by decide)
          have k18 : ([5] : List ℕ).contains (q 17).val = false :=
            (by decide +kernel : ∀ i : Fin 64, i ≠ 5 → ([5] : List ℕ).contains i.val = false) _ n18x5
          rw [← indexed] at k18
          exact (Pack.Da825183cdec1.cap (physical q) (placed h12) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) (placed h63) k18).trans (by decide)
        have k56 : ([1, 62] : List ℕ).contains (q 55).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → i ≠ 62 → ([1, 62] : List ℕ).contains i.val = false) _ n56x1 n56x62
        rw [← indexed] at k56
        exact (Pack.D216b04926e29.cap (physical q) (placed h12) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h60) (placed h63) k56).trans (by decide)
      by_cases n54x15 : q 53 = 15
      · have h54 := n54x15
        exact (Pack.Db4bb7901506d.cap (physical q) (placed h12) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h60) (placed h63)).trans (by decide)
      have k54 : ([6, 15] : List ℕ).contains (q 53).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 6 → i ≠ 15 → ([6, 15] : List ℕ).contains i.val = false) _ n54x6 n54x15
      rw [← indexed] at k54
      exact (Pack.Da9c6b99c219c.cap (physical q) (placed h12) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h60) (placed h63) k54).trans (by decide)
    by_cases n20x23 : q 19 = 23
    · have h20 := n20x23
      exact (Pack.D59ee65a95080.cap (physical q) (placed h12) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h60) (placed h63)).trans (by decide)
    have k20 : ([23, 58, 61] : List ℕ).contains (q 19).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 23 → i ≠ 58 → i ≠ 61 → ([23, 58, 61] : List ℕ).contains i.val = false) _ n20x23 n20x58 n20x61
    rw [← indexed] at k20
    exact (Pack.D3121f6f002d3.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h60) (placed h63) k20).trans (by decide)
  by_cases n54x1 : q 53 = 1
  · have h54 := n54x1
    have k63 : ([55] : List ℕ).contains (q 62).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 55 → ([55] : List ℕ).contains i.val = false) _ n63x55
    rw [← indexed] at k63
    exact (Pack.D19f55dc39fbb.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h60) k63).trans (by decide)
  by_cases n54x15 : q 53 = 15
  · have h54 := n54x15
    have k63 : ([55] : List ℕ).contains (q 62).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 55 → ([55] : List ℕ).contains i.val = false) _ n63x55
    rw [← indexed] at k63
    exact (Pack.D432a7c2d96ab.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h60) k63).trans (by decide)
  have k54 : ([1, 15] : List ℕ).contains (q 53).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → i ≠ 15 → ([1, 15] : List ℕ).contains i.val = false) _ n54x1 n54x15
  rw [← indexed] at k54
  have k63 : ([55] : List ℕ).contains (q 62).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 55 → ([55] : List ℕ).contains i.val = false) _ n63x55
  rw [← indexed] at k63
  exact (Pack.D8f854a82dea8.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h60) k54 k63).trans (by decide)

end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.Frame47LeftBottom
#print axioms DelacorteRadialBound.Eight.Frame47LeftBottom
