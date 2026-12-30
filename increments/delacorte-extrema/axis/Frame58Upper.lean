import Eight
import Frame58UpperCert0
import Frame58UpperCert1
import Frame58UpperCert2
import Frame58UpperCert3
import Frame58UpperCert4
import Frame58UpperCert5
import Frame58UpperCert6
import Frame58UpperCert7
import Frame58UpperCert8
import Frame58UpperCert9

namespace DelacorteRadialBound.Eight
set_option maxHeartbeats 1600000 in
theorem Frame58Upper (q : Layout) (h10 : q 9=4) (h12 : q 11=23) (h15 : q 14=14) (h16 : q 15=49) (h18 : q 17=47) (h20 : q 19=58) (h24 : q 23=57) (h25 : q 24=22) (h27 : q 26=54) (h28 : q 27=55) (h30 : q 29=63) (h32 : q 31=2) (h36 : q 35=56) (h40 : q 39=15) (h42 : q 41=62) (h45 : q 44=48) (h48 : q 47=7) (h50 : q 49=40) (h54 : q 53=1) (h56 : q 55=8) (h60 : q 59=0) (h63 : q 62=6) (h64 : q 63=61)  :
    objective q ≤ 550468 := by
  apply cap
  by_cases n35x60 : q 34 = 60
  · have h35 := n35x60
    by_cases n21x32 : q 20 = 32
    · have h21 := n21x32
      by_cases n6x17 : q 5 = 17
      · have h6 := n6x17
        by_cases n55x3 : q 54 = 3
        · have h55 := n55x3
          exact (Pack.D49f747afcaf8.cap (physical q) (placed h6) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h21) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h54) (placed h55) (placed h56) (placed h60) (placed h63) (placed h64)).trans (by decide)
        have k55 : ([3] : List ℕ).contains (q 54).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 3 → ([3] : List ℕ).contains i.val = false) _ n55x3
        rw [← indexed] at k55
        exact (Pack.Dcef50634b754.cap (physical q) (placed h6) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h21) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k55).trans (by decide)
      by_cases n52x16 : q 51 = 16
      · have h52 := n52x16
        by_cases n51x10 : q 50 = 10
        · have h51 := n51x10
          by_cases n6x9 : q 5 = 9
          · have h6 := n6x9
            exact (Pack.Db2f9f00a8771.cap (physical q) (placed h6) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h21) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h51) (placed h52) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64)).trans (by decide)
          by_cases n19x42 : q 18 = 42
          · have h19 := n19x42
            have k6 : ([9, 17] : List ℕ).contains (q 5).val = false :=
              (by decide +kernel : ∀ i : Fin 64, i ≠ 9 → i ≠ 17 → ([9, 17] : List ℕ).contains i.val = false) _ n6x9 n6x17
            rw [← indexed] at k6
            exact (Pack.Da83de4ee7a79.cap (physical q) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h19) (placed h20) (placed h21) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h51) (placed h52) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k6).trans (by decide)
          have k6 : ([9, 17] : List ℕ).contains (q 5).val = false :=
            (by decide +kernel : ∀ i : Fin 64, i ≠ 9 → i ≠ 17 → ([9, 17] : List ℕ).contains i.val = false) _ n6x9 n6x17
          rw [← indexed] at k6
          have k19 : ([42] : List ℕ).contains (q 18).val = false :=
            (by decide +kernel : ∀ i : Fin 64, i ≠ 42 → ([42] : List ℕ).contains i.val = false) _ n19x42
          rw [← indexed] at k19
          exact (Pack.De434d4243d7a.cap (physical q) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h21) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h51) (placed h52) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k6 k19).trans (by decide)
        by_cases n51x17 : q 50 = 17
        · have h51 := n51x17
          have k6 : ([17] : List ℕ).contains (q 5).val = false :=
            (by decide +kernel : ∀ i : Fin 64, i ≠ 17 → ([17] : List ℕ).contains i.val = false) _ n6x17
          rw [← indexed] at k6
          exact (Pack.D6158b9c2b5d1.cap (physical q) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h21) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h51) (placed h52) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k6).trans (by decide)
        have k6 : ([17] : List ℕ).contains (q 5).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 17 → ([17] : List ℕ).contains i.val = false) _ n6x17
        rw [← indexed] at k6
        have k51 : ([10, 17] : List ℕ).contains (q 50).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 10 → i ≠ 17 → ([10, 17] : List ℕ).contains i.val = false) _ n51x10 n51x17
        rw [← indexed] at k51
        exact (Pack.Ddbbdf5fc3785.cap (physical q) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h21) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h52) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k6 k51).trans (by decide)
      by_cases n38x17 : q 37 = 17
      · have h38 := n38x17
        by_cases n17x42 : q 16 = 42
        · have h17 := n17x42
          have k6 : ([17] : List ℕ).contains (q 5).val = false :=
            (by decide +kernel : ∀ i : Fin 64, i ≠ 17 → ([17] : List ℕ).contains i.val = false) _ n6x17
          rw [← indexed] at k6
          have k52 : ([16] : List ℕ).contains (q 51).val = false :=
            (by decide +kernel : ∀ i : Fin 64, i ≠ 16 → ([16] : List ℕ).contains i.val = false) _ n52x16
          rw [← indexed] at k52
          exact (Pack.D07bb664e4ef9.cap (physical q) (placed h10) (placed h12) (placed h15) (placed h16) (placed h17) (placed h18) (placed h20) (placed h21) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h38) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k6 k52).trans (by decide)
        by_cases n3x18 : q 2 = 18
        · have h3 := n3x18
          have k6 : ([17] : List ℕ).contains (q 5).val = false :=
            (by decide +kernel : ∀ i : Fin 64, i ≠ 17 → ([17] : List ℕ).contains i.val = false) _ n6x17
          rw [← indexed] at k6
          have k17 : ([42] : List ℕ).contains (q 16).val = false :=
            (by decide +kernel : ∀ i : Fin 64, i ≠ 42 → ([42] : List ℕ).contains i.val = false) _ n17x42
          rw [← indexed] at k17
          have k52 : ([16] : List ℕ).contains (q 51).val = false :=
            (by decide +kernel : ∀ i : Fin 64, i ≠ 16 → ([16] : List ℕ).contains i.val = false) _ n52x16
          rw [← indexed] at k52
          exact (Pack.Dc1d5206f4995.cap (physical q) (placed h3) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h21) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h38) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k6 k17 k52).trans (by decide)
        have k3 : ([18] : List ℕ).contains (q 2).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 18 → ([18] : List ℕ).contains i.val = false) _ n3x18
        rw [← indexed] at k3
        have k6 : ([17] : List ℕ).contains (q 5).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 17 → ([17] : List ℕ).contains i.val = false) _ n6x17
        rw [← indexed] at k6
        have k17 : ([42] : List ℕ).contains (q 16).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 42 → ([42] : List ℕ).contains i.val = false) _ n17x42
        rw [← indexed] at k17
        have k52 : ([16] : List ℕ).contains (q 51).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 16 → ([16] : List ℕ).contains i.val = false) _ n52x16
        rw [← indexed] at k52
        exact (Pack.D73ecd4768c91.cap (physical q) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h21) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h38) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k3 k6 k17 k52).trans (by decide)
      by_cases n13x21 : q 12 = 21
      · have h13 := n13x21
        have k6 : ([17] : List ℕ).contains (q 5).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 17 → ([17] : List ℕ).contains i.val = false) _ n6x17
        rw [← indexed] at k6
        have k38 : ([17] : List ℕ).contains (q 37).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 17 → ([17] : List ℕ).contains i.val = false) _ n38x17
        rw [← indexed] at k38
        have k52 : ([16] : List ℕ).contains (q 51).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 16 → ([16] : List ℕ).contains i.val = false) _ n52x16
        rw [← indexed] at k52
        exact (Pack.D84bfde557ad0.cap (physical q) (placed h10) (placed h12) (placed h13) (placed h15) (placed h16) (placed h18) (placed h20) (placed h21) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k6 k38 k52).trans (by decide)
      by_cases n55x3 : q 54 = 3
      · have h55 := n55x3
        have k6 : ([17] : List ℕ).contains (q 5).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 17 → ([17] : List ℕ).contains i.val = false) _ n6x17
        rw [← indexed] at k6
        have k13 : ([21] : List ℕ).contains (q 12).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 21 → ([21] : List ℕ).contains i.val = false) _ n13x21
        rw [← indexed] at k13
        have k38 : ([17] : List ℕ).contains (q 37).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 17 → ([17] : List ℕ).contains i.val = false) _ n38x17
        rw [← indexed] at k38
        have k52 : ([16] : List ℕ).contains (q 51).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 16 → ([16] : List ℕ).contains i.val = false) _ n52x16
        rw [← indexed] at k52
        exact (Pack.Db4201bc16249.cap (physical q) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h21) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h54) (placed h55) (placed h56) (placed h60) (placed h63) (placed h64) k6 k13 k38 k52).trans (by decide)
      have k6 : ([17] : List ℕ).contains (q 5).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 17 → ([17] : List ℕ).contains i.val = false) _ n6x17
      rw [← indexed] at k6
      have k13 : ([21] : List ℕ).contains (q 12).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 21 → ([21] : List ℕ).contains i.val = false) _ n13x21
      rw [← indexed] at k13
      have k38 : ([17] : List ℕ).contains (q 37).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 17 → ([17] : List ℕ).contains i.val = false) _ n38x17
      rw [← indexed] at k38
      have k52 : ([16] : List ℕ).contains (q 51).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 16 → ([16] : List ℕ).contains i.val = false) _ n52x16
      rw [← indexed] at k52
      have k55 : ([3] : List ℕ).contains (q 54).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 3 → ([3] : List ℕ).contains i.val = false) _ n55x3
      rw [← indexed] at k55
      exact (Pack.D2681987fc3dd.cap (physical q) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h21) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k6 k13 k38 k52 k55).trans (by decide)
    by_cases n52x5 : q 51 = 5
    · have h52 := n52x5
      by_cases n6x17 : q 5 = 17
      · have h6 := n6x17
        have k21 : ([32] : List ℕ).contains (q 20).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 32 → ([32] : List ℕ).contains i.val = false) _ n21x32
        rw [← indexed] at k21
        exact (Pack.D44ed1322bc6a.cap (physical q) (placed h6) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h52) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k21).trans (by decide)
      have k6 : ([17] : List ℕ).contains (q 5).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 17 → ([17] : List ℕ).contains i.val = false) _ n6x17
      rw [← indexed] at k6
      have k21 : ([32] : List ℕ).contains (q 20).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 32 → ([32] : List ℕ).contains i.val = false) _ n21x32
      rw [← indexed] at k21
      exact (Pack.Dd86b1cdc5b9c.cap (physical q) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h52) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k6 k21).trans (by decide)
    by_cases n55x32 : q 54 = 32
    · have h55 := n55x32
      have k21 : ([32] : List ℕ).contains (q 20).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 32 → ([32] : List ℕ).contains i.val = false) _ n21x32
      rw [← indexed] at k21
      have k52 : ([5] : List ℕ).contains (q 51).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 5 → ([5] : List ℕ).contains i.val = false) _ n52x5
      rw [← indexed] at k52
      exact (Pack.D7d048b2775c6.cap (physical q) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h54) (placed h55) (placed h56) (placed h60) (placed h63) (placed h64) k21 k52).trans (by decide)
    have k21 : ([32] : List ℕ).contains (q 20).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 32 → ([32] : List ℕ).contains i.val = false) _ n21x32
    rw [← indexed] at k21
    have k52 : ([5] : List ℕ).contains (q 51).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 5 → ([5] : List ℕ).contains i.val = false) _ n52x5
    rw [← indexed] at k52
    have k55 : ([32] : List ℕ).contains (q 54).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 32 → ([32] : List ℕ).contains i.val = false) _ n55x32
    rw [← indexed] at k55
    exact (Pack.D65c266410a5b.cap (physical q) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k21 k52 k55).trans (by decide)
  by_cases n8x60 : q 7 = 60
  · have h8 := n8x60
    by_cases n35x32 : q 34 = 32
    · have h35 := n35x32
      by_cases n51x46 : q 50 = 46
      · have h51 := n51x46
        exact (Pack.D727f836c1a20.cap (physical q) (placed h8) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h51) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64)).trans (by decide)
      by_cases n52x5 : q 51 = 5
      · have h52 := n52x5
        have k51 : ([46] : List ℕ).contains (q 50).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 46 → ([46] : List ℕ).contains i.val = false) _ n51x46
        rw [← indexed] at k51
        exact (Pack.D357e29f2e3be.cap (physical q) (placed h8) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h52) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k51).trans (by decide)
      have k51 : ([46] : List ℕ).contains (q 50).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 46 → ([46] : List ℕ).contains i.val = false) _ n51x46
      rw [← indexed] at k51
      have k52 : ([5] : List ℕ).contains (q 51).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 5 → ([5] : List ℕ).contains i.val = false) _ n52x5
      rw [← indexed] at k52
      exact (Pack.D7ea06f24be4e.cap (physical q) (placed h8) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h35) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k51 k52).trans (by decide)
    by_cases n52x5 : q 51 = 5
    · have h52 := n52x5
      by_cases n21x24 : q 20 = 24
      · have h21 := n21x24
        have k35 : ([32, 60] : List ℕ).contains (q 34).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 32 → i ≠ 60 → ([32, 60] : List ℕ).contains i.val = false) _ n35x32 n35x60
        rw [← indexed] at k35
        exact (Pack.Dd25cd2448e36.cap (physical q) (placed h8) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h21) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h52) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k35).trans (by decide)
      have k21 : ([24] : List ℕ).contains (q 20).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 24 → ([24] : List ℕ).contains i.val = false) _ n21x24
      rw [← indexed] at k21
      have k35 : ([32, 60] : List ℕ).contains (q 34).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 32 → i ≠ 60 → ([32, 60] : List ℕ).contains i.val = false) _ n35x32 n35x60
      rw [← indexed] at k35
      exact (Pack.Db2485e74dcc1.cap (physical q) (placed h8) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h52) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k21 k35).trans (by decide)
    have k35 : ([32, 60] : List ℕ).contains (q 34).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 32 → i ≠ 60 → ([32, 60] : List ℕ).contains i.val = false) _ n35x32 n35x60
    rw [← indexed] at k35
    have k52 : ([5] : List ℕ).contains (q 51).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 5 → ([5] : List ℕ).contains i.val = false) _ n52x5
    rw [← indexed] at k52
    exact (Pack.D536f34d70955.cap (physical q) (placed h8) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k35 k52).trans (by decide)
  by_cases n52x5 : q 51 = 5
  · have h52 := n52x5
    by_cases n55x31 : q 54 = 31
    · have h55 := n55x31
      have k8 : ([60] : List ℕ).contains (q 7).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 60 → ([60] : List ℕ).contains i.val = false) _ n8x60
      rw [← indexed] at k8
      have k35 : ([60] : List ℕ).contains (q 34).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 60 → ([60] : List ℕ).contains i.val = false) _ n35x60
      rw [← indexed] at k35
      exact (Pack.D15161178f4b0.cap (physical q) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h52) (placed h54) (placed h55) (placed h56) (placed h60) (placed h63) (placed h64) k8 k35).trans (by decide)
    by_cases n55x60 : q 54 = 60
    · have h55 := n55x60
      have k8 : ([60] : List ℕ).contains (q 7).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 60 → ([60] : List ℕ).contains i.val = false) _ n8x60
      rw [← indexed] at k8
      have k35 : ([60] : List ℕ).contains (q 34).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 60 → ([60] : List ℕ).contains i.val = false) _ n35x60
      rw [← indexed] at k35
      exact (Pack.Db961b80a2e45.cap (physical q) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h52) (placed h54) (placed h55) (placed h56) (placed h60) (placed h63) (placed h64) k8 k35).trans (by decide)
    by_cases n6x17 : q 5 = 17
    · have h6 := n6x17
      have k8 : ([60] : List ℕ).contains (q 7).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 60 → ([60] : List ℕ).contains i.val = false) _ n8x60
      rw [← indexed] at k8
      have k35 : ([60] : List ℕ).contains (q 34).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 60 → ([60] : List ℕ).contains i.val = false) _ n35x60
      rw [← indexed] at k35
      have k55 : ([31, 60] : List ℕ).contains (q 54).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 31 → i ≠ 60 → ([31, 60] : List ℕ).contains i.val = false) _ n55x31 n55x60
      rw [← indexed] at k55
      exact (Pack.D67cf3e2e92e6.cap (physical q) (placed h6) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h52) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k8 k35 k55).trans (by decide)
    have k6 : ([17] : List ℕ).contains (q 5).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 17 → ([17] : List ℕ).contains i.val = false) _ n6x17
    rw [← indexed] at k6
    have k8 : ([60] : List ℕ).contains (q 7).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 60 → ([60] : List ℕ).contains i.val = false) _ n8x60
    rw [← indexed] at k8
    have k35 : ([60] : List ℕ).contains (q 34).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 60 → ([60] : List ℕ).contains i.val = false) _ n35x60
    rw [← indexed] at k35
    have k55 : ([31, 60] : List ℕ).contains (q 54).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 31 → i ≠ 60 → ([31, 60] : List ℕ).contains i.val = false) _ n55x31 n55x60
    rw [← indexed] at k55
    exact (Pack.D78f76caa3bcd.cap (physical q) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h52) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k6 k8 k35 k55).trans (by decide)
  by_cases n55x60 : q 54 = 60
  · have h55 := n55x60
    have k8 : ([60] : List ℕ).contains (q 7).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 60 → ([60] : List ℕ).contains i.val = false) _ n8x60
    rw [← indexed] at k8
    have k35 : ([60] : List ℕ).contains (q 34).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 60 → ([60] : List ℕ).contains i.val = false) _ n35x60
    rw [← indexed] at k35
    have k52 : ([5] : List ℕ).contains (q 51).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 5 → ([5] : List ℕ).contains i.val = false) _ n52x5
    rw [← indexed] at k52
    exact (Pack.D2fc68fcf65e2.cap (physical q) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h54) (placed h55) (placed h56) (placed h60) (placed h63) (placed h64) k8 k35 k52).trans (by decide)
  have k8 : ([60] : List ℕ).contains (q 7).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 60 → ([60] : List ℕ).contains i.val = false) _ n8x60
  rw [← indexed] at k8
  have k35 : ([60] : List ℕ).contains (q 34).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 60 → ([60] : List ℕ).contains i.val = false) _ n35x60
  rw [← indexed] at k35
  have k52 : ([5] : List ℕ).contains (q 51).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 5 → ([5] : List ℕ).contains i.val = false) _ n52x5
  rw [← indexed] at k52
  have k55 : ([60] : List ℕ).contains (q 54).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 60 → ([60] : List ℕ).contains i.val = false) _ n55x60
  rw [← indexed] at k55
  exact (Pack.Dd3deb514d5e8.cap (physical q) (placed h10) (placed h12) (placed h15) (placed h16) (placed h18) (placed h20) (placed h24) (placed h25) (placed h27) (placed h28) (placed h30) (placed h32) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h50) (placed h54) (placed h56) (placed h60) (placed h63) (placed h64) k8 k35 k52 k55).trans (by decide)

end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.Frame58Upper
#print axioms DelacorteRadialBound.Eight.Frame58Upper
