import H4R1_c36
import H4R1_c30
import H4R1_c40a
import H4R1_c40b_1
import H4R1_c40b_9
import H4R1_k_1_78_63
import H4R1_k_1_62_63
import H4R1_k_1_62_72
import H4R1_k_1_62_73
import H4R1_k_1_78_72
import H4R1_k_1_78_73
import H4R1_k_9_62_63
import H4R1_k_9_62_72
import H4R1_k_9_62_73
import H4R1_k_9_78_63
import H4R1_k_9_78_72
import H4R1_k_9_78_73

/-!
# Complete Pure-Init `H4.R1` Reduction for Side-9 Delacorte Squares

Reduces `H4` (`60 @ (0,0), 72 @ (8,8), 80 @ (0,8)`, i.e. 0-indexed `q 59 = 0, q 71 = 80, q 79 = 8`)
to the 12 core 6-pin frames:
  `q 35 ∈ {1, 9} ∧ q 29 ∈ {71, 79} ∧ q 39 ∈ {63, 72, 73}`.

Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace H4R1_Core
open DelacorteCore

private theorem empty_forb (q : Bij81) :
    ∀ i, i < 81 → (nthD (List.replicate 81 0) i 0).testBit (q.f i) = false := by
  intro i _
  have h0 : ∀ (n k : Nat), nthD (List.replicate n 0) k 0 = 0 := by
    intro n; induction n with
    | zero => intro k; cases k <;> rfl
    | succ m ih => intro k; cases k with | zero => rfl | succ j => exact ih j
  rw [h0, Nat.zero_testBit]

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

private theorem obeys_3 (q : Bij81) (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8) :
    ObeysPins [(59, 0), (71, 80), (79, 8)] q.f := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

private theorem obeys_6 (q : Bij81) {p29 p35 p39 : Nat}
    (h29 : q.f 29 = p29) (h35 : q.f 35 = p35) (h39 : q.f 39 = p39)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8) :
    ObeysPins [(29, p29), (35, p35), (39, p39), (59, 0), (71, 80), (79, 8)] q.f := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem c36_forb_spec :
    ∀ i, i < 81 → nthD H4R1_c36.forbMs i 0 = if i == 35 then 514 else 0 := by decide

private theorem c36_mask_spec :
    ∀ s, s < 81 → (514 : Nat).testBit s = true → s ∈ [1, 9] := by decide

private theorem c30_forb_spec :
    ∀ i, i < 81 → nthD H4R1_c30.forbMs i 0 = if i == 29 then ((1 <<< 62) ||| (1 <<< 71) ||| (1 <<< 78) ||| (1 <<< 79)) else 0 := by decide

private theorem c30_mask_spec :
    ∀ s, s < 81 → (((1 <<< 62) ||| (1 <<< 71) ||| (1 <<< 78) ||| (1 <<< 79)) : Nat).testBit s = true → s ∈ [62, 71, 78, 79] := by decide

private theorem c40a_forb_spec :
    ∀ i, i < 81 → nthD H4R1_c40a.forbMs i 0 = if i == 39 then ((1 <<< 63) ||| (1 <<< 72) ||| (1 <<< 73) ||| (1 <<< 74)) else 0 := by decide

private theorem c40a_mask_spec :
    ∀ s, s < 81 → (((1 <<< 63) ||| (1 <<< 72) ||| (1 <<< 73) ||| (1 <<< 74)) : Nat).testBit s = true → s ∈ [63, 72, 73, 74] := by decide

private theorem obeys_5 (q : Bij81) {p35 p39 : Nat}
    (h35 : q.f 35 = p35) (h39 : q.f 39 = p39)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8) :
    ObeysPins [(35, p35), (39, p39), (59, 0), (71, 80), (79, 8)] q.f := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem c40b_pins_check (q : Bij81) (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (h35 : q.f 35 = 1 ∨ q.f 35 = 9)
    (h29 : q.f 29 = 62 ∨ q.f 29 = 71 ∨ q.f 29 = 78 ∨ q.f 29 = 79)
    (h39 : q.f 39 = 74) :
    scoreLHS q.f < 4 * (298864 + 1) := by
  have hforb_mk : ∀ (ms : List Nat),
      (∀ i, i < 81 → nthD ms i 0 = if i == 29 then nthD ms 29 0 else 0) →
      ((nthD ms 29 0).testBit 62 = false ∧ (nthD ms 29 0).testBit 71 = false ∧
       (nthD ms 29 0).testBit 78 = false ∧ (nthD ms 29 0).testBit 79 = false) →
      ∀ i, i < 81 → (nthD ms i 0).testBit (q.f i) = false := by
    intro ms hsp h29f i hi
    rw [hsp i hi]
    by_cases h2 : i = 29
    · subst h2; simp only [beq_self_eq_true, ↓reduceIte]
      rcases h29 with h | h | h | h <;> rw [h]
      · exact h29f.1
      · exact h29f.2.1
      · exact h29f.2.2.1
      · exact h29f.2.2.2
    · simp [beq_false_of_ne h2]
  rcases h35 with h1 | h9
  · exact H4R1_c40b_1.kill q (obeys_5 q h1 h39 h59 h71 h79)
      (hforb_mk H4R1_c40b_1.forbMs (by decide) (by decide))
  · exact H4R1_c40b_9.kill q (obeys_5 q h9 h39 h59 h71 h79)
      (hforb_mk H4R1_c40b_9.forbMs (by decide) (by decide))

private theorem forb_zero (ms : List Nat) (h : ms = List.replicate 81 0) (q : Bij81) :
    ∀ i, i < 81 → (nthD ms i 0).testBit (q.f i) = false := by
  rw [h]; exact empty_forb q

theorem H4_to_12core (q : Bij81)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) :
    (q.f 35 = 1 ∨ q.f 35 = 9) ∧
    (q.f 29 = 71 ∨ q.f 29 = 79) ∧
    (q.f 39 = 63 ∨ q.f 39 = 72 ∨ q.f 39 = 73) := by
  have ob3 := obeys_3 q h59 h71 h79
  have h35 : q.f 35 = 1 ∨ q.f 35 = 9 := Classical.byContradiction fun hnot => by
    have hmem : q.f 35 ∉ ([1, 9] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hf := single_forb 35 514 H4R1_c36.forbMs c36_forb_spec q
      (testBit_eq_false_of_ne 514 [1, 9] c36_mask_spec (q.flt 35 (by decide)) hmem)
    have hlt := H4R1_c36.kill q ob3 hf
    omega
  have h29_4 : q.f 29 = 62 ∨ q.f 29 = 71 ∨ q.f 29 = 78 ∨ q.f 29 = 79 := Classical.byContradiction fun hnot => by
    have hmem : q.f 29 ∉ ([62, 71, 78, 79] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hf := single_forb 29 ((1 <<< 62) ||| (1 <<< 71) ||| (1 <<< 78) ||| (1 <<< 79))
      H4R1_c30.forbMs c30_forb_spec q
      (testBit_eq_false_of_ne _ [62, 71, 78, 79] c30_mask_spec (q.flt 29 (by decide)) hmem)
    have hlt := H4R1_c30.kill q ob3 hf
    omega
  have h39_4 : q.f 39 = 63 ∨ q.f 39 = 72 ∨ q.f 39 = 73 ∨ q.f 39 = 74 := Classical.byContradiction fun hnot => by
    have hmem : q.f 39 ∉ ([63, 72, 73, 74] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hf := single_forb 39 ((1 <<< 63) ||| (1 <<< 72) ||| (1 <<< 73) ||| (1 <<< 74))
      H4R1_c40a.forbMs c40a_forb_spec q
      (testBit_eq_false_of_ne _ [63, 72, 73, 74] c40a_mask_spec (q.flt 39 (by decide)) hmem)
    have hlt := H4R1_c40a.kill q ob3 hf
    omega
  have h39 : q.f 39 = 63 ∨ q.f 39 = 72 ∨ q.f 39 = 73 := by
    rcases h39_4 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exfalso; have hlt := c40b_pins_check q h59 h71 h79 h35 h29_4 h; omega
  have h29 : q.f 29 = 71 ∨ q.f 29 = 79 := by
    rcases h29_4 with h62 | h71' | h78 | h79'
    · exfalso
      rcases h35 with h1 | h9
      · rcases h39 with h63 | h72 | h73
        · have := H4R1_k_1_62_63.kill q (obeys_6 q h62 h1 h63 h59 h71 h79) (forb_zero _ rfl q); omega
        · have := H4R1_k_1_62_72.kill q (obeys_6 q h62 h1 h72 h59 h71 h79) (forb_zero _ rfl q); omega
        · have := H4R1_k_1_62_73.kill q (obeys_6 q h62 h1 h73 h59 h71 h79) (forb_zero _ rfl q); omega
      · rcases h39 with h63 | h72 | h73
        · have := H4R1_k_9_62_63.kill q (obeys_6 q h62 h9 h63 h59 h71 h79) (forb_zero _ rfl q); omega
        · have := H4R1_k_9_62_72.kill q (obeys_6 q h62 h9 h72 h59 h71 h79) (forb_zero _ rfl q); omega
        · have := H4R1_k_9_62_73.kill q (obeys_6 q h62 h9 h73 h59 h71 h79) (forb_zero _ rfl q); omega
    · exact Or.inl h71'
    · exfalso
      rcases h35 with h1 | h9
      · rcases h39 with h63 | h72 | h73
        · have := H4R1_k_1_78_63.kill q (obeys_6 q h78 h1 h63 h59 h71 h79) (forb_zero _ rfl q); omega
        · have := H4R1_k_1_78_72.kill q (obeys_6 q h78 h1 h72 h59 h71 h79) (forb_zero _ rfl q); omega
        · have := H4R1_k_1_78_73.kill q (obeys_6 q h78 h1 h73 h59 h71 h79) (forb_zero _ rfl q); omega
      · rcases h39 with h63 | h72 | h73
        · have := H4R1_k_9_78_63.kill q (obeys_6 q h78 h9 h63 h59 h71 h79) (forb_zero _ rfl q); omega
        · have := H4R1_k_9_78_72.kill q (obeys_6 q h78 h9 h72 h59 h71 h79) (forb_zero _ rfl q); omega
        · have := H4R1_k_9_78_73.kill q (obeys_6 q h78 h9 h73 h59 h71 h79) (forb_zero _ rfl q); omega
    · exact Or.inr h79'
  exact ⟨h35, h29, h39⟩

end H4R1_Core
