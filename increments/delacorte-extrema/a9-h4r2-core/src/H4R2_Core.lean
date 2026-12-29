import H4R1_Core
import H4R2_r48_1_79_63
import H4R2_k48_1_79_63_9
import H4R2_k48_1_79_63_54
import H4R2_r48_1_71_63
import H4R2_k48_1_71_63_9
import H4R2_k48_1_71_63_54
import H4R2_r48_9_71_63
import H4R2_k48_9_71_63_1
import H4R2_k48_9_71_63_79
import H4R2_r48_9_79_63
import H4R2_k48_9_79_63_1
import H4R2_r48_1_79_73
import H4R2_k48_1_79_73_9
import H4R2_k48_1_79_73_54
import H4R2_r48_1_79_72
import H4R2_k48_1_79_72_54
import H4R2_k48_1_79_72_71
import H4R2_k48_1_79_72_7
import H4R2_r48_9_71_73
import H4R2_k48_9_71_73_1
import H4R2_k48_9_71_73_79
import H4R2_k48_9_71_73_54
import H4R2_r48_1_71_73
import H4R2_k48_1_71_73_9
import H4R2_k48_1_71_73_79
import H4R2_k48_1_71_73_54
import H4R2_r48_1_71_72
import H4R2_k48_1_71_72_54
import H4R2_k48_1_71_72_79
import H4R2_k48_1_71_72_7
import H4R2_r48_9_71_72
import H4R2_k48_9_71_72_1
import H4R2_k48_9_71_72_79
import H4R2_k48_9_71_72_54
import H4R2_k48_9_71_72_7
import H4R2_r48_9_79_73
import H4R2_k48_9_79_73_1
import H4R2_k48_9_79_73_54
import H4R2_k48_9_79_73_71
import H4R2_r48_9_79_72
import H4R2_k48_9_79_72_1
import H4R2_k48_9_79_72_54
import H4R2_k48_9_79_72_71
import H4R2_k48_9_79_72_7
import H4R2_A_r24
import H4R2_A_24_78
import H4R2_A_24_71
import H4R2_A_62_r20
import H4R2_A_62_20_70
import H4R2_A_62_20_78
import H4R2_A_26_r54
import H4R2_A_26_54_71
import H4R2_A_26_54_17
import H4R2_A_26_54_63
import H4R2_A_26_54_73
import H4R2_B_r24
import H4R2_B_24_78
import H4R2_B_24_62
import H4R2_B_26_r54
import H4R2_B_26_54_63
import H4R2_B_26_54_73
import H4R2_B_26_54_79
import H4R2_B_26_54_17

/-!
# Complete Pure-Init `H4.R2` Reduction for Side-9 Delacorte Squares

Extends `H4R1_Core.H4_to_12core` to lock label 48 (0-indexed `47`) into the same 3-seat
bottom-left corner cluster `{63, 72, 73}` (`{(7,0), (8,0), (8,1)}`) as label 40 (`39`),
reducing all of `H4` (`34,234,200` placements of `(36, 30, 40, 48)`) to **24 exact 7-pin frames**:
  `q.f 35 ∈ {1, 9} ∧ q.f 29 ∈ {71, 79} ∧ q.f 39 ∈ {63, 72, 73} ∧ q.f 47 ∈ {63, 72, 73} ∧ q.f 39 ≠ q.f 47`.

Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace H4R2_Core
open DelacorteCore

private theorem empty_forb (q : Bij81) :
    ∀ i, i < 81 → (nthD (List.replicate 81 0) i 0).testBit (q.f i) = false := by
  intro i _
  have h0 : ∀ (n k : Nat), nthD (List.replicate n 0) k 0 = 0 := by
    intro n; induction n with
    | zero => intro k; cases k <;> rfl
    | succ m ih => intro k; cases k with | zero => rfl | succ j => exact ih j
  rw [h0, Nat.zero_testBit]

private theorem forb_zero (ms : List Nat) (h : ms = List.replicate 81 0) (q : Bij81) :
    ∀ i, i < 81 → (nthD ms i 0).testBit (q.f i) = false := by
  rw [h]; exact empty_forb q

private theorem single_forb (k0 : Nat) (mask : Nat) (ms : List Nat)
    (hspec : ∀ i, i < 81 → nthD ms i 0 = if i == k0 then mask else 0)
    (q : Bij81) (h : mask.testBit (q.f k0) = false) :
    ∀ i, i < 81 → (nthD ms i 0).testBit (q.f i) = false := by
  intro i hi
  rw [hspec i hi]
  by_cases heq : i = k0
  · subst heq; simp [h]
  · simp [beq_false_of_ne heq]

private theorem testBit_eq_false_of_ne (m : Nat) (bs : List Nat)
    (hmask : ∀ s, s < 81 → m.testBit s = true → s ∈ bs)
    {s : Nat} (hs : s < 81) (hnot : s ∉ bs) : m.testBit s = false := by
  cases h : m.testBit s with
  | false => rfl
  | true => exact absurd (hmask s hs h) hnot

private theorem kill_A (q : Bij81)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (h35 : q.f 35 = 1) (h29 : q.f 29 = 79) (h39 : q.f 39 = 72) (h47 : q.f 47 = 9)
    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) : False := by
  have h23 : q.f 23 = 26 ∨ q.f 23 = 62 ∨ q.f 23 = 71 ∨ q.f 23 = 78 := Classical.byContradiction fun hnot => by
    have hmem : q.f 23 ∉ ([26, 62, 71, 78] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hlt := H4R2_A_r24.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (single_forb 23 ((1 <<< 26) ||| (1 <<< 62) ||| (1 <<< 71) ||| (1 <<< 78)) H4R2_A_r24.forbMs (by decide) q
        (testBit_eq_false_of_ne _ [26, 62, 71, 78] (by decide) (q.flt 23 (by decide)) hmem))
    omega
  rcases h23 with h23_26 | h23_62 | h23_71 | h23_78
  · have h53 : q.f 53 = 17 ∨ q.f 53 = 63 ∨ q.f 53 = 71 ∨ q.f 53 = 73 := Classical.byContradiction fun hnot => by
      have hmem : q.f 53 ∉ ([17, 63, 71, 73] : List Nat) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
      have hlt := H4R2_A_26_r54.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (single_forb 53 ((1 <<< 17) ||| (1 <<< 63) ||| (1 <<< 71) ||| (1 <<< 73)) H4R2_A_26_r54.forbMs (by decide) q
          (testBit_eq_false_of_ne _ [17, 63, 71, 73] (by decide) (q.flt 53 (by decide)) hmem))
      omega
    rcases h53 with h53_17 | h53_63 | h53_71 | h53_73
    · have := H4R2_A_26_54_17.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
    · have := H4R2_A_26_54_63.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
    · have := H4R2_A_26_54_71.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
    · have := H4R2_A_26_54_73.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · have h19 : q.f 19 = 70 ∨ q.f 19 = 78 := Classical.byContradiction fun hnot => by
      have hmem : q.f 19 ∉ ([70, 78] : List Nat) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
      have hlt := H4R2_A_62_r20.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (single_forb 19 ((1 <<< 70) ||| (1 <<< 78)) H4R2_A_62_r20.forbMs (by decide) q
          (testBit_eq_false_of_ne _ [70, 78] (by decide) (q.flt 19 (by decide)) hmem))
      omega
    rcases h19 with h19_70 | h19_78
    · have := H4R2_A_62_20_70.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
    · have := H4R2_A_62_20_78.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · have := H4R2_A_24_71.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · have := H4R2_A_24_78.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega

private theorem kill_B (q : Bij81)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (h35 : q.f 35 = 1) (h29 : q.f 29 = 71) (h39 : q.f 39 = 72) (h47 : q.f 47 = 9)
    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) : False := by
  have h23 : q.f 23 = 26 ∨ q.f 23 = 62 ∨ q.f 23 = 78 := Classical.byContradiction fun hnot => by
    have hmem : q.f 23 ∉ ([26, 62, 78] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hlt := H4R2_B_r24.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (single_forb 23 ((1 <<< 26) ||| (1 <<< 62) ||| (1 <<< 78)) H4R2_B_r24.forbMs (by decide) q
        (testBit_eq_false_of_ne _ [26, 62, 78] (by decide) (q.flt 23 (by decide)) hmem))
    omega
  rcases h23 with h23_26 | h23_62 | h23_78
  · have h53 : q.f 53 = 17 ∨ q.f 53 = 63 ∨ q.f 53 = 73 ∨ q.f 53 = 79 := Classical.byContradiction fun hnot => by
      have hmem : q.f 53 ∉ ([17, 63, 73, 79] : List Nat) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
      have hlt := H4R2_B_26_r54.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (single_forb 53 ((1 <<< 17) ||| (1 <<< 63) ||| (1 <<< 73) ||| (1 <<< 79)) H4R2_B_26_r54.forbMs (by decide) q
          (testBit_eq_false_of_ne _ [17, 63, 73, 79] (by decide) (q.flt 53 (by decide)) hmem))
      omega
    rcases h53 with h53_17 | h53_63 | h53_73 | h53_79
    · have := H4R2_B_26_54_17.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
    · have := H4R2_B_26_54_63.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
    · have := H4R2_B_26_54_73.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
    · have := H4R2_B_26_54_79.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · have := H4R2_B_24_62.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · have := H4R2_B_24_78.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega

private theorem core_1_79_63 (q : Bij81)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (h35 : q.f 35 = 1) (h29 : q.f 29 = 79) (h39 : q.f 39 = 63)
    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) :
    q.f 47 = 63 ∨ q.f 47 = 72 ∨ q.f 47 = 73 := by
  have h47k : q.f 47 = 9 ∨ q.f 47 = 54 ∨ q.f 47 = 72 ∨ q.f 47 = 73 := Classical.byContradiction fun hnot => by
    have hmem : q.f 47 ∉ ([9, 54, 72, 73] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hlt := H4R2_r48_1_79_63.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (single_forb 47 ((1 <<< 9) ||| (1 <<< 54) ||| (1 <<< 72) ||| (1 <<< 73)) H4R2_r48_1_79_63.forbMs (by decide) q
        (testBit_eq_false_of_ne _ [9, 54, 72, 73] (by decide) (q.flt 47 (by decide)) hmem))
    omega
  rcases h47k with h47_9 | h47_54 | h47_72 | h47_73
  · exfalso; have := H4R2_k48_1_79_63_9.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exfalso; have := H4R2_k48_1_79_63_54.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exact Or.inr (Or.inl h47_72)
  · exact Or.inr (Or.inr h47_73)
private theorem core_1_71_63 (q : Bij81)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (h35 : q.f 35 = 1) (h29 : q.f 29 = 71) (h39 : q.f 39 = 63)
    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) :
    q.f 47 = 63 ∨ q.f 47 = 72 ∨ q.f 47 = 73 := by
  have h47k : q.f 47 = 9 ∨ q.f 47 = 54 ∨ q.f 47 = 72 ∨ q.f 47 = 73 := Classical.byContradiction fun hnot => by
    have hmem : q.f 47 ∉ ([9, 54, 72, 73] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hlt := H4R2_r48_1_71_63.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (single_forb 47 ((1 <<< 9) ||| (1 <<< 54) ||| (1 <<< 72) ||| (1 <<< 73)) H4R2_r48_1_71_63.forbMs (by decide) q
        (testBit_eq_false_of_ne _ [9, 54, 72, 73] (by decide) (q.flt 47 (by decide)) hmem))
    omega
  rcases h47k with h47_9 | h47_54 | h47_72 | h47_73
  · exfalso; have := H4R2_k48_1_71_63_9.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exfalso; have := H4R2_k48_1_71_63_54.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exact Or.inr (Or.inl h47_72)
  · exact Or.inr (Or.inr h47_73)
private theorem core_9_71_63 (q : Bij81)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (h35 : q.f 35 = 9) (h29 : q.f 29 = 71) (h39 : q.f 39 = 63)
    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) :
    q.f 47 = 63 ∨ q.f 47 = 72 ∨ q.f 47 = 73 := by
  have h47k : q.f 47 = 1 ∨ q.f 47 = 72 ∨ q.f 47 = 73 ∨ q.f 47 = 79 := Classical.byContradiction fun hnot => by
    have hmem : q.f 47 ∉ ([1, 72, 73, 79] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hlt := H4R2_r48_9_71_63.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (single_forb 47 ((1 <<< 1) ||| (1 <<< 72) ||| (1 <<< 73) ||| (1 <<< 79)) H4R2_r48_9_71_63.forbMs (by decide) q
        (testBit_eq_false_of_ne _ [1, 72, 73, 79] (by decide) (q.flt 47 (by decide)) hmem))
    omega
  rcases h47k with h47_1 | h47_72 | h47_73 | h47_79
  · exfalso; have := H4R2_k48_9_71_63_1.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exact Or.inr (Or.inl h47_72)
  · exact Or.inr (Or.inr h47_73)
  · exfalso; have := H4R2_k48_9_71_63_79.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
private theorem core_9_79_63 (q : Bij81)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (h35 : q.f 35 = 9) (h29 : q.f 29 = 79) (h39 : q.f 39 = 63)
    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) :
    q.f 47 = 63 ∨ q.f 47 = 72 ∨ q.f 47 = 73 := by
  have h47k : q.f 47 = 1 ∨ q.f 47 = 72 ∨ q.f 47 = 73 := Classical.byContradiction fun hnot => by
    have hmem : q.f 47 ∉ ([1, 72, 73] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hlt := H4R2_r48_9_79_63.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (single_forb 47 ((1 <<< 1) ||| (1 <<< 72) ||| (1 <<< 73)) H4R2_r48_9_79_63.forbMs (by decide) q
        (testBit_eq_false_of_ne _ [1, 72, 73] (by decide) (q.flt 47 (by decide)) hmem))
    omega
  rcases h47k with h47_1 | h47_72 | h47_73
  · exfalso; have := H4R2_k48_9_79_63_1.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exact Or.inr (Or.inl h47_72)
  · exact Or.inr (Or.inr h47_73)
private theorem core_1_79_73 (q : Bij81)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (h35 : q.f 35 = 1) (h29 : q.f 29 = 79) (h39 : q.f 39 = 73)
    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) :
    q.f 47 = 63 ∨ q.f 47 = 72 ∨ q.f 47 = 73 := by
  have h47k : q.f 47 = 9 ∨ q.f 47 = 54 ∨ q.f 47 = 63 ∨ q.f 47 = 72 := Classical.byContradiction fun hnot => by
    have hmem : q.f 47 ∉ ([9, 54, 63, 72] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hlt := H4R2_r48_1_79_73.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (single_forb 47 ((1 <<< 9) ||| (1 <<< 54) ||| (1 <<< 63) ||| (1 <<< 72)) H4R2_r48_1_79_73.forbMs (by decide) q
        (testBit_eq_false_of_ne _ [9, 54, 63, 72] (by decide) (q.flt 47 (by decide)) hmem))
    omega
  rcases h47k with h47_9 | h47_54 | h47_63 | h47_72
  · exfalso; have := H4R2_k48_1_79_73_9.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exfalso; have := H4R2_k48_1_79_73_54.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exact Or.inl h47_63
  · exact Or.inr (Or.inl h47_72)
private theorem core_1_79_72 (q : Bij81)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (h35 : q.f 35 = 1) (h29 : q.f 29 = 79) (h39 : q.f 39 = 72)
    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) :
    q.f 47 = 63 ∨ q.f 47 = 72 ∨ q.f 47 = 73 := by
  have h47k : q.f 47 = 7 ∨ q.f 47 = 9 ∨ q.f 47 = 54 ∨ q.f 47 = 63 ∨ q.f 47 = 71 ∨ q.f 47 = 73 := Classical.byContradiction fun hnot => by
    have hmem : q.f 47 ∉ ([7, 9, 54, 63, 71, 73] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hlt := H4R2_r48_1_79_72.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (single_forb 47 ((1 <<< 7) ||| (1 <<< 9) ||| (1 <<< 54) ||| (1 <<< 63) ||| (1 <<< 71) ||| (1 <<< 73)) H4R2_r48_1_79_72.forbMs (by decide) q
        (testBit_eq_false_of_ne _ [7, 9, 54, 63, 71, 73] (by decide) (q.flt 47 (by decide)) hmem))
    omega
  rcases h47k with h47_7 | h47_9 | h47_54 | h47_63 | h47_71 | h47_73
  · exfalso; have := H4R2_k48_1_79_72_7.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exfalso; exact kill_A q h59 h71 h79 h35 h29 h39 h47_9 hgt
  · exfalso; have := H4R2_k48_1_79_72_54.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exact Or.inl h47_63
  · exfalso; have := H4R2_k48_1_79_72_71.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exact Or.inr (Or.inr h47_73)
private theorem core_9_71_73 (q : Bij81)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (h35 : q.f 35 = 9) (h29 : q.f 29 = 71) (h39 : q.f 39 = 73)
    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) :
    q.f 47 = 63 ∨ q.f 47 = 72 ∨ q.f 47 = 73 := by
  have h47k : q.f 47 = 1 ∨ q.f 47 = 54 ∨ q.f 47 = 63 ∨ q.f 47 = 72 ∨ q.f 47 = 79 := Classical.byContradiction fun hnot => by
    have hmem : q.f 47 ∉ ([1, 54, 63, 72, 79] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hlt := H4R2_r48_9_71_73.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (single_forb 47 ((1 <<< 1) ||| (1 <<< 54) ||| (1 <<< 63) ||| (1 <<< 72) ||| (1 <<< 79)) H4R2_r48_9_71_73.forbMs (by decide) q
        (testBit_eq_false_of_ne _ [1, 54, 63, 72, 79] (by decide) (q.flt 47 (by decide)) hmem))
    omega
  rcases h47k with h47_1 | h47_54 | h47_63 | h47_72 | h47_79
  · exfalso; have := H4R2_k48_9_71_73_1.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exfalso; have := H4R2_k48_9_71_73_54.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exact Or.inl h47_63
  · exact Or.inr (Or.inl h47_72)
  · exfalso; have := H4R2_k48_9_71_73_79.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
private theorem core_1_71_73 (q : Bij81)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (h35 : q.f 35 = 1) (h29 : q.f 29 = 71) (h39 : q.f 39 = 73)
    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) :
    q.f 47 = 63 ∨ q.f 47 = 72 ∨ q.f 47 = 73 := by
  have h47k : q.f 47 = 9 ∨ q.f 47 = 54 ∨ q.f 47 = 63 ∨ q.f 47 = 72 ∨ q.f 47 = 79 := Classical.byContradiction fun hnot => by
    have hmem : q.f 47 ∉ ([9, 54, 63, 72, 79] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hlt := H4R2_r48_1_71_73.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (single_forb 47 ((1 <<< 9) ||| (1 <<< 54) ||| (1 <<< 63) ||| (1 <<< 72) ||| (1 <<< 79)) H4R2_r48_1_71_73.forbMs (by decide) q
        (testBit_eq_false_of_ne _ [9, 54, 63, 72, 79] (by decide) (q.flt 47 (by decide)) hmem))
    omega
  rcases h47k with h47_9 | h47_54 | h47_63 | h47_72 | h47_79
  · exfalso; have := H4R2_k48_1_71_73_9.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exfalso; have := H4R2_k48_1_71_73_54.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exact Or.inl h47_63
  · exact Or.inr (Or.inl h47_72)
  · exfalso; have := H4R2_k48_1_71_73_79.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
private theorem core_1_71_72 (q : Bij81)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (h35 : q.f 35 = 1) (h29 : q.f 29 = 71) (h39 : q.f 39 = 72)
    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) :
    q.f 47 = 63 ∨ q.f 47 = 72 ∨ q.f 47 = 73 := by
  have h47k : q.f 47 = 7 ∨ q.f 47 = 9 ∨ q.f 47 = 54 ∨ q.f 47 = 63 ∨ q.f 47 = 73 ∨ q.f 47 = 79 := Classical.byContradiction fun hnot => by
    have hmem : q.f 47 ∉ ([7, 9, 54, 63, 73, 79] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hlt := H4R2_r48_1_71_72.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (single_forb 47 ((1 <<< 7) ||| (1 <<< 9) ||| (1 <<< 54) ||| (1 <<< 63) ||| (1 <<< 73) ||| (1 <<< 79)) H4R2_r48_1_71_72.forbMs (by decide) q
        (testBit_eq_false_of_ne _ [7, 9, 54, 63, 73, 79] (by decide) (q.flt 47 (by decide)) hmem))
    omega
  rcases h47k with h47_7 | h47_9 | h47_54 | h47_63 | h47_73 | h47_79
  · exfalso; have := H4R2_k48_1_71_72_7.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exfalso; exact kill_B q h59 h71 h79 h35 h29 h39 h47_9 hgt
  · exfalso; have := H4R2_k48_1_71_72_54.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exact Or.inl h47_63
  · exact Or.inr (Or.inr h47_73)
  · exfalso; have := H4R2_k48_1_71_72_79.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
private theorem core_9_71_72 (q : Bij81)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (h35 : q.f 35 = 9) (h29 : q.f 29 = 71) (h39 : q.f 39 = 72)
    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) :
    q.f 47 = 63 ∨ q.f 47 = 72 ∨ q.f 47 = 73 := by
  have h47k : q.f 47 = 1 ∨ q.f 47 = 7 ∨ q.f 47 = 54 ∨ q.f 47 = 63 ∨ q.f 47 = 73 ∨ q.f 47 = 79 := Classical.byContradiction fun hnot => by
    have hmem : q.f 47 ∉ ([1, 7, 54, 63, 73, 79] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hlt := H4R2_r48_9_71_72.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (single_forb 47 ((1 <<< 1) ||| (1 <<< 7) ||| (1 <<< 54) ||| (1 <<< 63) ||| (1 <<< 73) ||| (1 <<< 79)) H4R2_r48_9_71_72.forbMs (by decide) q
        (testBit_eq_false_of_ne _ [1, 7, 54, 63, 73, 79] (by decide) (q.flt 47 (by decide)) hmem))
    omega
  rcases h47k with h47_1 | h47_7 | h47_54 | h47_63 | h47_73 | h47_79
  · exfalso; have := H4R2_k48_9_71_72_1.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exfalso; have := H4R2_k48_9_71_72_7.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exfalso; have := H4R2_k48_9_71_72_54.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exact Or.inl h47_63
  · exact Or.inr (Or.inr h47_73)
  · exfalso; have := H4R2_k48_9_71_72_79.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
private theorem core_9_79_73 (q : Bij81)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (h35 : q.f 35 = 9) (h29 : q.f 29 = 79) (h39 : q.f 39 = 73)
    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) :
    q.f 47 = 63 ∨ q.f 47 = 72 ∨ q.f 47 = 73 := by
  have h47k : q.f 47 = 1 ∨ q.f 47 = 54 ∨ q.f 47 = 63 ∨ q.f 47 = 71 ∨ q.f 47 = 72 := Classical.byContradiction fun hnot => by
    have hmem : q.f 47 ∉ ([1, 54, 63, 71, 72] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hlt := H4R2_r48_9_79_73.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (single_forb 47 ((1 <<< 1) ||| (1 <<< 54) ||| (1 <<< 63) ||| (1 <<< 71) ||| (1 <<< 72)) H4R2_r48_9_79_73.forbMs (by decide) q
        (testBit_eq_false_of_ne _ [1, 54, 63, 71, 72] (by decide) (q.flt 47 (by decide)) hmem))
    omega
  rcases h47k with h47_1 | h47_54 | h47_63 | h47_71 | h47_72
  · exfalso; have := H4R2_k48_9_79_73_1.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exfalso; have := H4R2_k48_9_79_73_54.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exact Or.inl h47_63
  · exfalso; have := H4R2_k48_9_79_73_71.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exact Or.inr (Or.inl h47_72)
private theorem core_9_79_72 (q : Bij81)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (h35 : q.f 35 = 9) (h29 : q.f 29 = 79) (h39 : q.f 39 = 72)
    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) :
    q.f 47 = 63 ∨ q.f 47 = 72 ∨ q.f 47 = 73 := by
  have h47k : q.f 47 = 1 ∨ q.f 47 = 7 ∨ q.f 47 = 54 ∨ q.f 47 = 63 ∨ q.f 47 = 71 ∨ q.f 47 = 73 := Classical.byContradiction fun hnot => by
    have hmem : q.f 47 ∉ ([1, 7, 54, 63, 71, 73] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hlt := H4R2_r48_9_79_72.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (single_forb 47 ((1 <<< 1) ||| (1 <<< 7) ||| (1 <<< 54) ||| (1 <<< 63) ||| (1 <<< 71) ||| (1 <<< 73)) H4R2_r48_9_79_72.forbMs (by decide) q
        (testBit_eq_false_of_ne _ [1, 7, 54, 63, 71, 73] (by decide) (q.flt 47 (by decide)) hmem))
    omega
  rcases h47k with h47_1 | h47_7 | h47_54 | h47_63 | h47_71 | h47_73
  · exfalso; have := H4R2_k48_9_79_72_1.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exfalso; have := H4R2_k48_9_79_72_7.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exfalso; have := H4R2_k48_9_79_72_54.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exact Or.inl h47_63
  · exfalso; have := H4R2_k48_9_79_72_71.kill q (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (forb_zero _ rfl q); omega
  · exact Or.inr (Or.inr h47_73)

theorem H4_to_24core (q : Bij81)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) :
    (q.f 35 = 1 ∨ q.f 35 = 9) ∧
    (q.f 29 = 71 ∨ q.f 29 = 79) ∧
    (q.f 39 = 63 ∨ q.f 39 = 72 ∨ q.f 39 = 73) ∧
    (q.f 47 = 63 ∨ q.f 47 = 72 ∨ q.f 47 = 73) ∧
    q.f 39 ≠ q.f 47 := by
  obtain ⟨h35, h29, h39⟩ := H4R1_Core.H4_to_12core q h59 h71 h79 hgt
  have h47 : q.f 47 = 63 ∨ q.f 47 = 72 ∨ q.f 47 = 73 := by
    rcases h35 with h1 | h9
    · rcases h29 with h71' | h79'
      · rcases h39 with h63 | h72 | h73
        · exact core_1_71_63 q h59 h71 h79 h1 h71' h63 hgt
        · exact core_1_71_72 q h59 h71 h79 h1 h71' h72 hgt
        · exact core_1_71_73 q h59 h71 h79 h1 h71' h73 hgt
      · rcases h39 with h63 | h72 | h73
        · exact core_1_79_63 q h59 h71 h79 h1 h79' h63 hgt
        · exact core_1_79_72 q h59 h71 h79 h1 h79' h72 hgt
        · exact core_1_79_73 q h59 h71 h79 h1 h79' h73 hgt
    · rcases h29 with h71' | h79'
      · rcases h39 with h63 | h72 | h73
        · exact core_9_71_63 q h59 h71 h79 h9 h71' h63 hgt
        · exact core_9_71_72 q h59 h71 h79 h9 h71' h72 hgt
        · exact core_9_71_73 q h59 h71 h79 h9 h71' h73 hgt
      · rcases h39 with h63 | h72 | h73
        · exact core_9_79_63 q h59 h71 h79 h9 h79' h63 hgt
        · exact core_9_79_72 q h59 h71 h79 h9 h79' h72 hgt
        · exact core_9_79_73 q h59 h71 h79 h9 h79' h73 hgt
  have hne : q.f 39 ≠ q.f 47 := by
    intro heq
    have h1 := q.li 39 (by decide)
    have h2 := q.li 47 (by decide)
    rw [heq] at h1
    omega
  exact ⟨h35, h29, h39, h47, hne⟩

end H4R2_Core
