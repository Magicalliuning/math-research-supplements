import OMAStatements.S_mo_487180

/-!
# The smallest floor-sum counterexample has four members

This strengthens the positive-integer version of MathOverflow 487180
formalized in `OMAStatements.S_mo_487180`. Solfanbtc gave a slope-nine
counterexample (PR 16447). The slope-eight lists appeared in PR 37833
by LordDavidDev. The upper-bound proof here adapts MMexicann (PR 97096). The
lower bound uses integer translation and reflection away from breakpoints.
-/

open OMA.S_mo_487180

namespace FloorSumResearch

/-- Translating by an integer adds that integer times the sum of the slopes. -/
theorem floorSum_add_int (a : List ℕ) (x : ℝ) (k : ℤ) :
    floorSum a (x + k) = floorSum a x + (a.sum : ℤ) * k := by
  induction a with
  | nil => simp [floorSum]
  | cons n a ih =>
    have h : ⌊(n : ℝ) * (x + k)⌋ = ⌊(n : ℝ) * x⌋ + (n : ℤ) * k := by
      rw [mul_add, ← Int.floor_add_intCast]
      push_cast
      rfl
    have cons_value (t : ℝ) :
        floorSum (n :: a) t = ⌊(n : ℝ) * t⌋ + floorSum a t := rfl
    rw [cons_value, cons_value, h, ih, List.sum_cons, Nat.cast_add]
    ring

private theorem floorSum_at_one (a : List ℕ) : floorSum a 1 = (a.sum : ℤ) := by
  induction a with
  | nil => simp [floorSum]
  | cons n a ih =>
    change ⌊(n : ℝ) * 1⌋ + floorSum a 1 = _
    simp [ih]

theorem single_least_slope (a b c : List ℕ) (hab : a.sum < b.sum) (hac : a.sum < c.sum) :
    ∃ x : ℝ, 0 < x ∧ floorSum a x < floorSum b x ∧ floorSum a x < floorSum c x := by
  refine ⟨1, zero_lt_one, ?_, ?_⟩ <;> rw [floorSum_at_one, floorSum_at_one]
  · exact Int.ofNat_lt.mpr hab
  · exact Int.ofNat_lt.mpr hac

theorem two_least_slopes (a b c : List ℕ) (hs : a.sum = b.sum) (hlt : a.sum < c.sum)
    (hne : floorSum a ≠ floorSum b) :
    ∃ x : ℝ, 0 < x ∧ ((floorSum a x < floorSum b x ∧ floorSum a x < floorSum c x) ∨
      (floorSum b x < floorSum a x ∧ floorSum b x < floorSum c x)) := by
  obtain ⟨t, ht⟩ : ∃ t, floorSum a t ≠ floorSum b t := by
    by_contra! he
    exact hne (funext he)
  let d := floorSum a t - floorSum c t
  obtain ⟨k, hk⟩ := exists_nat_gt (max (-t) (d : ℝ))
  have hp : -t < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hd : d < (k : ℤ) := by
    exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hk : (d : ℝ) < (k : ℝ))
  have hstep : (a.sum : ℤ) + 1 ≤ (c.sum : ℤ) := by omega
  have hbound := mul_le_mul_of_nonneg_right hstep (Int.natCast_nonneg k)
  have hsmall : floorSum a (t + (k : ℤ)) < floorSum c (t + (k : ℤ)) := by
    rw [floorSum_add_int, floorSum_add_int]
    dsimp [d] at hd
    linarith
  refine ⟨t + (k : ℤ), by push_cast; linarith, ?_⟩
  have hne' : floorSum a (t + (k : ℤ)) ≠ floorSum b (t + (k : ℤ)) := by
    simpa only [floorSum_add_int, hs, ne_eq, add_left_inj] using ht
  rcases lt_or_gt_of_ne hne' with hab | hba
  · exact Or.inl ⟨hab, hsmall⟩
  · exact Or.inr ⟨hba, hba.trans hsmall⟩

theorem two_distinct (a b : List ℕ) (hne : floorSum a ≠ floorSum b) :
    ∃ x : ℝ, 0 < x ∧ floorSum a x ≠ floorSum b x := by
  by_cases hs : a.sum = b.sum
  · obtain ⟨t, ht⟩ : ∃ t, floorSum a t ≠ floorSum b t := by
      by_contra! he
      exact hne (funext he)
    obtain ⟨k, hk⟩ := exists_nat_gt (-t)
    refine ⟨t + (k : ℤ), by push_cast; linarith, ?_⟩
    simpa only [floorSum_add_int, hs, ne_eq, add_left_inj] using ht
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [floorSum_at_one, floorSum_at_one]
    exact fun h => hs (Int.ofNat_inj.mp h)

/-- The next breakpoint of each of finitely many positive slopes lies strictly to the right. -/
private theorem right_bound (ns : List ℕ) (x : ℝ)
    (hp : ∀ n ∈ ns, 0 < n) :
    ∃ u : ℝ, x < u ∧ ∀ n ∈ ns, ∀ t : ℝ, x < t → t < u →
      (⌊(n : ℝ) * x⌋ : ℝ) < n * t ∧ n * t < (⌊(n : ℝ) * x⌋ : ℝ) + 1 := by
  induction ns with
  | nil => exact ⟨x + 1, by linarith, by simp⟩
  | cons n ns ih =>
    obtain ⟨u, hu, htail⟩ := ih (fun k hk => hp k (List.mem_cons_of_mem _ hk))
    have hn : (0 : ℝ) < n := by exact_mod_cast hp n (by simp)
    let v : ℝ := ((⌊(n : ℝ) * x⌋ : ℝ) + 1) / n
    have hv : x < v := (lt_div_iff₀ hn).2 (by rw [mul_comm x]; exact Int.lt_floor_add_one _)
    refine ⟨min u v, lt_min hu hv, ?_⟩
    intro k hk t hxt htu
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨lt_of_le_of_lt (Int.floor_le _) (mul_lt_mul_of_pos_left hxt hn),
        by simpa [mul_comm] using (lt_div_iff₀ hn).1 (lt_of_lt_of_le htu (min_le_right u v))⟩
    · exact htail k hk t hxt (lt_of_lt_of_le htu (min_le_left u v))

private theorem regular_right (ns : List ℕ) (x : ℝ) (hx : x < 1)
    (hp : ∀ n ∈ ns, 0 < n) :
    ∃ t : ℝ, x < t ∧ t < 1 ∧
      (∀ n ∈ ns, ⌊(n : ℝ) * t⌋ = ⌊(n : ℝ) * x⌋) ∧
      ∀ n ∈ ns, ∀ z : ℤ, (n : ℝ) * t ≠ (z : ℝ) := by
  obtain ⟨u, hu, bounds⟩ := right_bound ns x hp
  obtain ⟨t, hxt, ht⟩ := exists_between (lt_min hu hx)
  have hbounds := fun n hn => bounds n hn t hxt (lt_of_lt_of_le ht (min_le_left u 1))
  have heq (n : ℕ) (hn : n ∈ ns) : ⌊(n : ℝ) * t⌋ = ⌊(n : ℝ) * x⌋ :=
    Int.floor_eq_iff.mpr ⟨(hbounds n hn).1.le, (hbounds n hn).2⟩
  refine ⟨t, hxt, lt_of_lt_of_le ht (min_le_right u 1), heq, ?_⟩
  intro n hn z hz
  have he := heq n hn
  rw [hz, Int.floor_intCast] at he
  have hlt := (hbounds n hn).1
  rw [hz, he] at hlt
  exact lt_irrefl _ hlt

private theorem floorSum_congr_values (ns : List ℕ) (x t : ℝ)
    (h : ∀ n ∈ ns, ⌊(n : ℝ) * t⌋ = ⌊(n : ℝ) * x⌋) :
    floorSum ns t = floorSum ns x := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change ⌊(n : ℝ) * t⌋ + floorSum ns t = ⌊(n : ℝ) * x⌋ + floorSum ns x
    rw [h n (by simp), ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]

private theorem floorSum_sub_integer (ns : List ℕ) (x : ℝ) (m : ℤ) :
    floorSum ns (x - m) = floorSum ns x - (ns.sum : ℤ) * m := by
  induction ns with
  | nil => simp [floorSum]
  | cons n ns ih =>
    have h : (n : ℝ) * (x - m) = n * x - ((n : ℤ) * m : ℤ) := by push_cast; ring
    change ⌊(n : ℝ) * (x - m)⌋ + floorSum ns (x - m) =
      ⌊(n : ℝ) * x⌋ + floorSum ns x - (((n :: ns).sum : ℕ) : ℤ) * m
    rw [h, Int.floor_sub_intCast, ih, List.sum_cons, Nat.cast_add]
    ring

theorem regular_witness (a b c : List ℕ) (hp : ∀ n ∈ a ++ b ++ c, 0 < n)
    (hs : a.sum = b.sum) (hne : floorSum a ≠ floorSum b) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ floorSum a t ≠ floorSum b t ∧
      ∀ n ∈ a ++ b ++ c, ∀ z : ℤ, (n : ℝ) * t ≠ (z : ℝ) := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : ℝ, floorSum a x ≠ floorSum b x := by
    by_contra! h
    exact hne (funext h)
  let y : ℝ := x - (⌊x⌋ : ℝ)
  have hy : 0 ≤ y := sub_nonneg.mpr (Int.floor_le x)
  have hy' : y < 1 := Int.fract_lt_one x
  obtain ⟨t, hyt, ht, hvalues, hreg⟩ := regular_right _ y hy' hp
  refine ⟨t, lt_of_le_of_lt hy hyt, ht, ?_, hreg⟩
  have ha := floorSum_congr_values a y t (fun n hn => hvalues n (by simp [hn]))
  have hb := floorSum_congr_values b y t (fun n hn => hvalues n (by simp [hn]))
  intro eq
  rw [ha, hb] at eq
  change floorSum a (x - (⌊x⌋ : ℝ)) = floorSum b (x - (⌊x⌋ : ℝ)) at eq
  rw [floorSum_sub_integer, floorSum_sub_integer, hs] at eq
  exact hx (by omega)

theorem regular_near_zero (a b c : List ℕ) (hp : ∀ n ∈ a ++ b ++ c, 0 < n) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ floorSum a t = 0 ∧ floorSum b t = 0 ∧
      floorSum c t = 0 ∧ ∀ n ∈ a ++ b ++ c, ∀ z : ℤ, (n : ℝ) * t ≠ (z : ℝ) := by
  obtain ⟨t, hpos, hlt, hvalues, hreg⟩ := regular_right _ 0 zero_lt_one hp
  have at_zero (ns : List ℕ) : floorSum ns 0 = 0 := by
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      change ⌊(n : ℝ) * 0⌋ + floorSum ns 0 = 0
      simp [ih]
  have hzero (ns : List ℕ) (h : ∀ n ∈ ns, n ∈ a ++ b ++ c) : floorSum ns t = 0 :=
    (floorSum_congr_values ns 0 t (fun n hn => hvalues n (h n hn))).trans (at_zero ns)
  exact ⟨t, hpos, hlt, hzero a (by intros n hn; simp [hn]),
    hzero b (by intros n hn; simp [hn]), hzero c (by intros n hn; simp [hn]), hreg⟩

/-- Away from the breakpoints, reflection complements every floor to its slope minus one. -/
theorem floorSum_reflection (ns : List ℕ) (t : ℝ)
    (ht : ∀ n ∈ ns, ∀ z : ℤ, (n : ℝ) * t ≠ (z : ℝ)) :
    floorSum ns t + floorSum ns (1 - t) = (ns.sum : ℤ) - ns.length := by
  induction ns with
  | nil => simp [floorSum]
  | cons n ns ih =>
    have hlt : (⌊(n : ℝ) * t⌋ : ℝ) < (n : ℝ) * t :=
      lt_of_le_of_ne (Int.floor_le _) (ht n (by simp) _).symm
    have hnext := Int.lt_floor_add_one ((n : ℝ) * t)
    have href : ⌊(n : ℝ) * (1 - t)⌋ = (n : ℤ) - ⌊(n : ℝ) * t⌋ - 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> nlinarith
    have htail := ih (fun j hj => ht j (List.mem_cons_of_mem _ hj))
    have cons_value (x : ℝ) : floorSum (n :: ns) x = ⌊(n : ℝ) * x⌋ + floorSum ns x := rfl
    rw [cons_value, cons_value, href, List.sum_cons, List.length_cons]
    simp only [Nat.cast_add, Nat.cast_succ]
    omega

private def First (a b : List ℕ) : Prop :=
  a.sum < b.sum ∨ (a.sum = b.sum ∧ b.length ≤ a.length)

private def HasWitness (a b c : List ℕ) : Prop :=
  (∀ n ∈ a, 0 < n) → (∀ n ∈ b, 0 < n) → (∀ n ∈ c, 0 < n) →
  floorSum a ≠ floorSum b → floorSum a ≠ floorSum c → floorSum b ≠ floorSum c →
  ∃ t : ℝ, 0 < t ∧
    ((floorSum a t < floorSum b t ∧ floorSum a t < floorSum c t) ∨
     (floorSum b t < floorSum a t ∧ floorSum b t < floorSum c t) ∨
     (floorSum c t < floorSum a t ∧ floorSum c t < floorSum b t))

/-- To prove a symmetric statement about three inputs, put them in increasing
slope order and use decreasing list length to break ties. -/
private theorem order_three (ordered : ∀ a b c, First a b → First b c → HasWitness a b c)
    (a b c : List ℕ) : HasWitness a b c := by
  have total (i j : List ℕ) : First i j ∨ First j i := by unfold First; omega
  have swap12 (i j k : List ℕ) (h : HasWitness i j k) : HasWitness j i k := by
    intro hj hi hk hji hjk hik
    obtain ⟨t, ht, hm⟩ := h hi hj hk hji.symm hik hjk
    exact ⟨t, ht, by tauto⟩
  have swap23 (i j k : List ℕ) (h : HasWitness i j k) : HasWitness i k j := by
    intro hi hk hj hik hij hkj
    obtain ⟨t, ht, hm⟩ := h hi hj hk hij hik hkj.symm
    exact ⟨t, ht, by tauto⟩
  have insert_first (i j k : List ℕ) (hjk : First j k) : HasWitness i j k := by
    rcases total i j with hij | hji
    · exact ordered i j k hij hjk
    rcases total i k with hik | hki
    · exact swap12 j i k (ordered j i k hji hik)
    · exact swap12 j i k (swap23 j k i (ordered j k i hjk hki))
  rcases total b c with h | h
  · exact insert_first a b c h
  · exact swap23 a c b (insert_first a c b h)

private theorem list_witness (a b c : List ℕ) : HasWitness a b c := by
  apply order_three _ a b c
  intro a b c hab hbc pa pb pc dab dac dbc
  unfold First at hab hbc
  by_cases hab' : a.sum < b.sum
  · obtain ⟨t, ht, hm⟩ := single_least_slope a b c hab' (by omega)
    exact ⟨t, ht, Or.inl hm⟩
  have heq : a.sum = b.sum := by omega
  by_cases hbc' : b.sum < c.sum
  · obtain ⟨t, ht, hm⟩ := two_least_slopes a b c heq (by omega) dab
    exact ⟨t, ht, by tauto⟩
  have heq' : b.sum = c.sum := by omega
  have all_pos : ∀ n ∈ a ++ b ++ c, 0 < n := by
    intro n hn
    simp only [List.mem_append] at hn
    rcases hn with (hn | hn) | hn
    · exact pa n hn
    · exact pb n hn
    · exact pc n hn
  have reflected (t : ℝ) (hr : ∀ n ∈ a ++ b ++ c, ∀ z : ℤ, (n : ℝ) * t ≠ (z : ℝ)) :
      floorSum a t + floorSum a (1-t) = (a.sum : ℤ) - a.length ∧
      floorSum b t + floorSum b (1-t) = (b.sum : ℤ) - b.length ∧
      floorSum c t + floorSum c (1-t) = (c.sum : ℤ) - c.length := by
    exact ⟨floorSum_reflection a t (fun n hn => hr n (by simp [hn])),
           floorSum_reflection b t (fun n hn => hr n (by simp [hn])),
           floorSum_reflection c t (fun n hn => hr n (by simp [hn]))⟩
  by_cases hlen : a.length = b.length
  · obtain ⟨t, ht, ht', hdiff, hr⟩ := regular_witness a b c all_pos heq dab
    obtain ⟨ra, rb, rc⟩ := reflected t hr
    by_cases hm : (floorSum a t < floorSum b t ∧ floorSum a t < floorSum c t) ∨
                  (floorSum b t < floorSum a t ∧ floorSum b t < floorSum c t) ∨
                  (floorSum c t < floorSum a t ∧ floorSum c t < floorSum b t)
    · exact ⟨t, ht, hm⟩
    · exact ⟨1-t, by linarith, by omega⟩
  · obtain ⟨t, _, ht', za, zb, zc, hr⟩ := regular_near_zero a b c all_pos
    obtain ⟨ra, rb, rc⟩ := reflected t hr
    exact ⟨1-t, by linarith, Or.inl (by omega)⟩

/-- Two- and three-function witnesses suffice for any nonempty family of cardinality at most three. -/
theorem family_minimum_le_three
    (h2 : ∀ (a b : ℝ → ℤ), isFloorSum a → isFloorSum b → a ≠ b →
      ∃ x : ℝ, 0 < x ∧ a x ≠ b x)
    (h3 : ∀ (a b c : ℝ → ℤ), isFloorSum a → isFloorSum b → isFloorSum c →
      a ≠ b → a ≠ c → b ≠ c → ∃ x : ℝ, 0 < x ∧
        ((a x < b x ∧ a x < c x) ∨ (b x < a x ∧ b x < c x) ∨
          (c x < a x ∧ c x < b x)))
    (S : Finset (ℝ → ℤ)) (hne : S.Nonempty) (hcard : S.card ≤ 3)
    (hforms : ∀ f ∈ S, isFloorSum f) :
    ∃ x : ℝ, 0 < x ∧ ∃ f ∈ S, ∀ g ∈ S, g ≠ f → f x < g x := by
  classical
  have hp := Finset.card_pos.mpr hne
  have cases_card : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases cases_card with h | h | h
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    exact ⟨1, zero_lt_one, a, by simp, by simp⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    obtain ⟨x, hx, hdiff⟩ := h2 a b (hforms a (by simp)) (hforms b (by simp)) hab
    rcases lt_or_gt_of_ne hdiff with hlt | hgt
    · refine ⟨x, hx, a, by simp, ?_⟩
      intro g hg hga
      rcases Finset.mem_insert.mp hg with rfl | h
      · exact (hga rfl).elim
      · simpa only [Finset.mem_singleton.mp h] using hlt
    · refine ⟨x, hx, b, by simp, ?_⟩
      intro g hg hgb
      rcases Finset.mem_insert.mp hg with rfl | h
      · exact hgt
      · exact (hgb (Finset.mem_singleton.mp h)).elim
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h
    obtain ⟨x, hx, hw⟩ :=
      h3 a b c (hforms a (by simp)) (hforms b (by simp)) (hforms c (by simp)) hab hac hbc
    rcases hw with ha | hb | hc
    · refine ⟨x, hx, a, by simp, ?_⟩
      intro g hg hga
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · exact (hga rfl).elim
      · exact ha.1
      · exact ha.2
    · refine ⟨x, hx, b, by simp, ?_⟩
      intro g hg hgb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · exact hb.1
      · exact (hgb rfl).elim
      · exact hb.2
    · refine ⟨x, hx, c, by simp, ?_⟩
      intro g hg hgc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · exact hc.1
      · exact hc.2
      · exact (hgc rfl).elim

/-- Every nonempty family with at most three distinct floor sums has
a point on the positive real axis where exactly one member is least. -/
theorem minimum_le_three (S : Finset (ℝ → ℤ)) (hne : S.Nonempty) (hcard : S.card ≤ 3)
    (hforms : ∀ f ∈ S, isFloorSum f) :
    ∃ t : ℝ, 0 < t ∧ ∃ f ∈ S, ∀ g ∈ S, g ≠ f → f t < g t := by
  apply family_minimum_le_three _ _ S hne hcard hforms
  · rintro _ _ ⟨a, _, rfl⟩ ⟨b, _, rfl⟩ hab
    exact two_distinct a b hab
  · rintro _ _ _ ⟨a, pa, rfl⟩ ⟨b, pb, rfl⟩ ⟨c, pc, rfl⟩ hab hac hbc
    exact list_witness a b c pa pb pc hab hac hbc

/-- A finite family of these step functions is constant on some interval
immediately to the right of any given real number. -/
private theorem family_right (S : Finset (ℝ → ℤ)) (x : ℝ)
    (hforms : ∀ f ∈ S, isFloorSum f) :
    ∃ u : ℝ, x < u ∧ ∀ t : ℝ, x < t → t < u → ∀ f ∈ S, f t = f x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨x + 1, by linarith, by simp⟩
  | @insert f S _ ih =>
    obtain ⟨a, pa, hfa⟩ := hforms f (Finset.mem_insert_self _ _)
    obtain ⟨v, hv, hbound⟩ := right_bound a x pa
    obtain ⟨u, hu, hrest⟩ := ih (fun g hg => hforms g (Finset.mem_insert_of_mem hg))
    refine ⟨min u v, lt_min hu hv, ?_⟩
    intro t hx ht g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · rw [hfa]
      apply floorSum_congr_values
      intro n hn
      obtain ⟨hl, hh⟩ := hbound n hn t hx (lt_of_lt_of_le ht (min_le_right _ _))
      exact Int.floor_eq_iff.mpr ⟨hl.le, hh⟩
    · exact hrest t hx (lt_of_lt_of_le ht (min_le_left _ _)) g hg

/-- The witness for a family of at most three can be chosen positive and rational. -/
theorem rational_minimum_le_three (S : Finset (ℝ → ℤ)) (hne : S.Nonempty)
    (hcard : S.card ≤ 3) (hforms : ∀ f ∈ S, isFloorSum f) :
    ∃ q : ℚ, 0 < q ∧ ∃ f ∈ S, ∀ g ∈ S, g ≠ f → f q < g q := by
  obtain ⟨x, hx, f, hf, hmin⟩ := minimum_le_three S hne hcard hforms
  obtain ⟨u, hu, hconst⟩ := family_right S x hforms
  obtain ⟨q, hxq, hqu⟩ := exists_rat_btwn hu
  refine ⟨q, by exact_mod_cast hx.trans hxq, f, hf, ?_⟩
  intro g hg hne'
  rw [hconst q hxq hqu f hf, hconst q hxq hqu g hg]
  exact hmin g hg hne'

/-- A counterexample is a nonempty finite family of admissible functions
with no unique minimum anywhere on the positive real axis. -/
def Counterexample (S : Finset (ℝ → ℤ)) : Prop :=
  S.Nonempty ∧ (∀ f ∈ S, isFloorSum f) ∧
    ¬ ∃ t : ℝ, 0 < t ∧ ∃ f ∈ S, ∀ g ∈ S, g ≠ f → f t < g t

/-- The four slope-eight lists from PRs 37833 and 97096 witness the upper bound. -/
theorem four_counterexample : ∃ S : Finset (ℝ → ℤ), S.card = 4 ∧ Counterexample S := by
  classical
  let f₁ := floorSum [1, 1, 1, 2, 3]
  let f₂ := floorSum [1, 1, 2, 2, 2]
  let f₃ := floorSum [1, 1, 3, 3]
  let f₄ := floorSum [2, 2, 2, 2]
  let S : Finset (ℝ → ℤ) := {f₁, f₂, f₃, f₄}
  have hforms : ∀ f ∈ S, isFloorSum f := by
    intro g hg
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> refine ⟨_, ?_, rfl⟩ <;> decide
  have nonempty : S.Nonempty := ⟨f₁, by simp [S]⟩
  have no_min : ¬ ∃ t : ℝ, 0 < t ∧ ∃ f ∈ S, ∀ g ∈ S, g ≠ f → f t < g t := by
    rintro ⟨x, _, f, hf, uniq⟩
    have bounds (k : ℕ) (hk : 0 < k) :
        (k : ℤ) * ⌊x⌋ ≤ ⌊(k : ℝ) * x⌋ ∧ ⌊(k : ℝ) * x⌋ < (k : ℤ) * (⌊x⌋ + 1) := by
      rw [Int.le_floor, Int.floor_lt]
      push_cast
      exact ⟨mul_le_mul_of_nonneg_left (Int.floor_le x) (Nat.cast_nonneg k),
        mul_lt_mul_of_pos_left (Int.lt_floor_add_one x) (by exact_mod_cast hk)⟩
    obtain ⟨a, b⟩ := bounds 2 (by decide)
    obtain ⟨c, d⟩ := bounds 3 (by decide)
    norm_num at a b c d
    have e : 3 * ⌊2 * x⌋ < 2 * (⌊3 * x⌋ + 1) := by
      suffices (↑(3 * ⌊2 * x⌋) : ℝ) < (↑(2 * (⌊3 * x⌋ + 1)) : ℝ) by exact_mod_cast this
      push_cast
      linarith [Int.floor_le (2 * x), Int.lt_floor_add_one (3 * x)]
    have tie {g k : ℝ → ℤ} (hg : g ∈ S) (hk : k ∈ S) (hne : g ≠ k)
        (he : g x = k x) (hle : g x ≤ f x) : False := by
      by_cases hh : g = f
      · subst f
        exact (ne_of_lt (uniq k hk hne.symm)) he
      · exact (not_lt_of_ge hle) (uniq g hg hh)
    have distinct {g k : ℝ → ℤ} (t : ℝ) (hn : g t ≠ k t) : g ≠ k :=
      fun hh => hn (congrFun hh t)
    have half : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
    have third : ⌊(1 / 3 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
    have twoThirds : ⌊(2 / 3 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
    have twiceThird : ⌊2 * (1 / 3 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hf
    by_cases hb : ⌊2 * x⌋ = 2 * ⌊x⌋
    case' pos =>
      refine tie (g := f₂) (k := f₄) (by simp [S]) (by simp [S]) (distinct (1 / 2) ?_) ?_ ?_
    case' neg =>
      by_cases hc : ⌊3 * x⌋ = 3 * ⌊x⌋ + 1
      case' pos =>
        refine tie (g := f₁) (k := f₃) (by simp [S]) (by simp [S]) (distinct (1 / 3) ?_) ?_ ?_
      case' neg =>
        refine tie (g := f₁) (k := f₂) (by simp [S]) (by simp [S]) (distinct (1 / 3) ?_) ?_ ?_
    all_goals
      rcases hf with rfl | rfl | rfl | rfl <;>
        norm_num [f₁, f₂, f₃, f₄, floorSum, half, third, twoThirds, twiceThird] <;> omega
  have lower : ¬ S.card ≤ 3 := fun h => no_min (minimum_le_three S nonempty h hforms)
  have upper : S.card ≤ 4 := Finset.card_le_four
  exact ⟨S, by omega, nonempty, hforms, no_min⟩

/-- Four is the least cardinality of a counterexample. -/
theorem least_counterexample_card : IsLeast
    {k : ℕ | ∃ S : Finset (ℝ → ℤ), S.card = k ∧ Counterexample S} 4 := by
  refine ⟨four_counterexample, ?_⟩
  rintro k ⟨S, rfl, hne, hforms, no_min⟩
  have lower : ¬ S.card ≤ 3 := fun h => no_min (minimum_le_three S hne h hforms)
  omega

#print axioms least_counterexample_card
#print axioms rational_minimum_le_three

end FloorSumResearch
