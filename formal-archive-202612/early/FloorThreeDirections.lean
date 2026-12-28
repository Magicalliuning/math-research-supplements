import OMAStatements.S_mo_487180

open OMA.S_mo_487180

namespace FloorSumResearch.ThreeDirections

abbrev Point := ℕ × ℕ

/-- The coordinates count threes and twos-or-threes, respectively. -/
noncomputable def value (m : ℕ) (p : Point) (x : ℝ) : ℤ :=
  (m : ℤ) * ⌊x⌋ + (p.2 : ℤ) * (⌊2*x⌋ - 2*⌊x⌋) +
    (p.1 : ℤ) * (⌊3*x⌋ - ⌊2*x⌋ - ⌊x⌋)

def first (p : Point) : ℤ := p.1
def second (p : Point) : ℤ := p.2
def diagonal (p : Point) : ℤ := first p + second p

theorem of_list (a : List ℕ) (ha : ∀ n ∈ a, n = 1 ∨ n = 2 ∨ n = 3) (x : ℝ) :
    floorSum a x = value a.sum (a.count 3, a.count 2 + a.count 3) x := by
  induction a with
  | nil => simp [floorSum, value]
  | cons n a ih =>
    have tail := ih (fun k hk => ha k (List.mem_cons_of_mem _ hk))
    have step : floorSum (n :: a) x = ⌊(n : ℝ)*x⌋ + floorSum a x := rfl
    rw [step, tail]
    rcases ha n (by simp) with rfl | rfl | rfl <;>
      simp [value] <;> ring

@[simp] theorem at_third (m : ℕ) (p : Point) : value m p (1/3) = first p := by
  norm_num [value, first]

@[simp] theorem at_half (m : ℕ) (p : Point) : value m p (1/2) = second p := by
  norm_num [value, second]

@[simp] theorem at_two_thirds (m : ℕ) (p : Point) : value m p (2/3) = diagonal p := by
  norm_num [value, diagonal, first, second, add_comm]

theorem distinct_functions (m : ℕ) : Function.Injective (value m) := by
  intro p q h
  have u := congrFun h (1/3)
  have v := congrFun h (1/2)
  rw [at_third, at_third] at u
  rw [at_half, at_half] at v
  exact Prod.ext (Int.ofNat_inj.mp u) (Int.ofNat_inj.mp v)

def Winner {α : Type*} (s : Finset α) (f : α → ℤ) : Prop :=
  ∃ p ∈ s, ∀ q ∈ s, q ≠ p → f p < f q

def Counterexample (m : ℕ) (s : Finset Point) : Prop :=
  s.Nonempty ∧ ¬∃ x : ℝ, 0 < x ∧ Winner s (fun p => value m p x)

theorem winner_iff (m : ℕ) (s : Finset Point) :
    (∃ x : ℝ, 0 < x ∧ Winner s (fun p => value m p x)) ↔
      Winner s first ∨ Winner s second ∨ Winner s diagonal := by
  constructor
  · rintro ⟨x, _, p, hp, h⟩
    let a := ⌊2*x⌋ - 2*⌊x⌋
    let b := ⌊3*x⌋ - ⌊2*x⌋ - ⌊x⌋
    have aa := Int.le_floor_add x x
    have ab := Int.le_floor_add_floor x x
    have ba := Int.le_floor_add x (2*x)
    have bb := Int.le_floor_add_floor x (2*x)
    rw [← two_mul x] at aa ab
    rw [show x + 2*x = 3*x by ring] at ba bb
    have ha : a = 0 ∨ a = 1 := by dsimp [a]; omega
    have hb : b = 0 ∨ b = 1 := by dsimp [b]; omega
    change ∀ q ∈ s, q ≠ p →
      (m : ℤ)*⌊x⌋ + (p.2 : ℤ)*a + (p.1 : ℤ)*b <
      (m : ℤ)*⌊x⌋ + (q.2 : ℤ)*a + (q.1 : ℤ)*b at h
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl ⟨p, hp, fun q hq hn => by simpa [ha, hb] using h q hq hn⟩
    · exact Or.inl ⟨p, hp, fun q hq hn => by simpa [ha, hb, first] using h q hq hn⟩
    · exact Or.inr (Or.inl ⟨p, hp, fun q hq hn => by simpa [ha, hb, second] using h q hq hn⟩)
    · refine Or.inr (Or.inr ⟨p, hp, ?_⟩)
      intro q hq hn
      have e := h q hq hn
      simp only [ha, hb, mul_one] at e
      dsimp [diagonal, first, second]
      omega
  · rintro (h | h | h)
    · exact ⟨1/3, by norm_num, by simpa only [at_third] using h⟩
    · exact ⟨1/2, by norm_num, by simpa only [at_half] using h⟩
    · exact ⟨2/3, by norm_num, by simpa only [at_two_thirds] using h⟩

private theorem protecting_pair {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℤ) (h : ¬Winner s f) :
    ∃ t : Finset α, t.Nonempty ∧ t ⊆ s ∧ t.card ≤ 2 ∧
      ∀ r : Finset α, t ⊆ r → r ⊆ s → ¬Winner r f := by
  classical
  obtain ⟨a, ha, hm⟩ := s.exists_min_image f hs
  have second_min : ∃ b ∈ s, b ≠ a ∧ f b ≤ f a := by
    by_contra! H
    exact h ⟨a, ha, H⟩
  obtain ⟨b, hb, hba, hb'⟩ := second_min
  refine ⟨{a,b}, by simp, ?_, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · rintro r hin hout ⟨p, hp, H⟩
    by_cases he : p = a
    · subst p
      exact (not_lt_of_ge hb') (H b (hin (by simp)) hba)
    · exact (not_lt_of_ge (hm p (hout hp))) (H a (hin (by simp)) (Ne.symm he))

/-- A counterexample of any size contains another with at most six of its members. -/
theorem six_suffice (m : ℕ) (s : Finset Point) (hs : Counterexample m s) :
    ∃ t ⊆ s, t.card ≤ 6 ∧ Counterexample m t := by
  classical
  obtain ⟨hs, hn⟩ := hs
  rw [winner_iff] at hn
  obtain ⟨a, ha, has, hac, ha'⟩ := protecting_pair s hs first (fun h => hn (.inl h))
  obtain ⟨b, _, hbs, hbc, hb'⟩ := protecting_pair s hs second (fun h => hn (.inr (.inl h)))
  obtain ⟨c, _, hcs, hcc, hc'⟩ := protecting_pair s hs diagonal (fun h => hn (.inr (.inr h)))
  let t := a ∪ b ∪ c
  have at' : a ⊆ t := by dsimp [t]; exact (Finset.subset_union_left).trans Finset.subset_union_left
  have bt : b ⊆ t := by dsimp [t]; exact (Finset.subset_union_right).trans Finset.subset_union_left
  have ct : c ⊆ t := Finset.subset_union_right
  have ts : t ⊆ s := Finset.union_subset (Finset.union_subset has hbs) hcs
  refine ⟨t, ts, ?_, ha.mono at', ?_⟩
  · have hab := Finset.card_union_le a b
    have habc := Finset.card_union_le (a ∪ b) c
    dsimp [t]
    omega
  · rw [winner_iff]
    exact fun h => h.elim (ha' t at' ts) (fun e => e.elim (hb' t bt ts) (hc' t ct ts))

/-- Exactly the realizable lattice points for total slope m. -/
def Feasible (m : ℕ) (p : Point) : Prop := p.1 ≤ p.2 ∧ p.1 + 2*p.2 ≤ m

def coefficients (m : ℕ) (p : Point) : List ℕ :=
  List.replicate (m - (p.1 + 2*p.2)) 1 ++ List.replicate (p.2 - p.1) 2 ++ List.replicate p.1 3

theorem realize (m : ℕ) (p : Point) (hp : Feasible m p) (x : ℝ) :
    floorSum (coefficients m p) x = value m p x := by
  obtain ⟨u,v⟩ := p
  change u ≤ v ∧ u + 2*v ≤ m at hp
  have consval (n : ℕ) (a : List ℕ) :
      floorSum (n :: a) x = ⌊(n : ℝ)*x⌋ + floorSum a x := rfl
  have block (n k : ℕ) (a : List ℕ) :
      floorSum (List.replicate k n ++ a) x = (k : ℤ)*⌊(n : ℝ)*x⌋ + floorSum a x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, consval, ih]
      push_cast
      ring
  have single (n k : ℕ) : floorSum (List.replicate k n) x = (k : ℤ)*⌊(n : ℝ)*x⌋ := by
    simpa [show floorSum [] x = 0 by rfl] using block n k []
  simp only [coefficients, List.append_assoc, block, single, value,
    Nat.cast_one, Nat.cast_ofNat, one_mul]
  have h₁ : ((m - (u + 2*v) : ℕ) : ℤ) = m - (u + 2*v) := by omega
  have h₂ : ((v - u : ℕ) : ℤ) = v-u := by omega
  rw [h₁, h₂]
  ring

def example22 : Finset Point := {(0,10), (0,11), (4,5), (5,5), (1,7), (2,6)}

def example14 : Finset Point := {(0,6), (0,7), (1,4), (2,3), (3,3)}

instance {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) :
    Decidable (Winner s f) := by unfold Winner; infer_instance

instance (m : ℕ) (p : Point) : Decidable (Feasible m p) := by unfold Feasible; infer_instance

theorem example22_feasible : example22.card = 6 ∧ ∀ p ∈ example22, Feasible 22 p := by decide

theorem example14_feasible : example14.card = 5 ∧ ∀ p ∈ example14, Feasible 14 p := by decide

theorem example14_minimal (t : Finset Point) (ht : t ⊆ example14) :
    Counterexample 14 t ↔ t = example14 := by
  have certificate : ∀ s ∈ example14.powerset,
      (s.Nonempty ∧ ¬(Winner s first ∨ Winner s second ∨ Winner s diagonal)) ↔ s = example14 := by
    decide
  simpa only [Counterexample, winner_iff] using certificate t (Finset.mem_powerset.mpr ht)

/-- All 64 subfamilies are tested in the kernel against the three directions. -/
theorem example22_minimal (t : Finset Point) (ht : t ⊆ example22) :
    Counterexample 22 t ↔ t = example22 := by
  have certificate : ∀ s ∈ example22.powerset,
      (s.Nonempty ∧ ¬(Winner s first ∨ Winner s second ∨ Winner s diagonal)) ↔ s = example22 := by
    decide
  simpa only [Counterexample, winner_iff] using certificate t (Finset.mem_powerset.mpr ht)

/-- Arithmetic forced by six distinct supporting points at total slope at most 21.
The offsets on the two coordinate axes must then be identical. -/
theorem small_slope_offsets {u v m h x₁ x₂ y₂ a b c d : ℕ}
    (hm : m ≤ 21) (hx : 0 < x₁ ∧ x₁ < x₂) (hy : 0 < y₂ ∧ x₂ + y₂ = h)
    (hl : h < a ∧ a < b) (hb : h < c ∧ c < d)
    (hf : u + d ≤ v ∧ u + 2*(v+b) ≤ m) :
    u = 0 ∧ v = 5 ∧ h = 3 ∧ a = 4 ∧ b = 5 ∧ c = 4 ∧ d = 5 := by omega

theorem five_weight_bound {u v m h a b c d : ℕ}
    (hh : 2 ≤ h) (hl : h ≤ a ∧ a < b) (hb : h ≤ c ∧ c < d) (hne : a ≠ c)
    (hf : u + d ≤ v ∧ u + 2*(v+b) ≤ m) : 14 ≤ m := by omega

#print axioms of_list
#print axioms realize
#print axioms winner_iff
#print axioms distinct_functions
#print axioms six_suffice
#print axioms example14_feasible
#print axioms example14_minimal
#print axioms example22_feasible
#print axioms example22_minimal
#print axioms five_weight_bound
#print axioms small_slope_offsets

end FloorSumResearch.ThreeDirections
