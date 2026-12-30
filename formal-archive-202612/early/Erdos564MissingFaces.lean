import Mathlib.Tactic

namespace Erdos564MissingFaces

/-- A missing triple can be replaced by two effective blocks of equal mass
without increasing the contribution from its three vertices. -/
theorem one_hole (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a+b+c)^3 ≤ 4*(a^3+b^3+c^3+6*a*b*c) := by
  by_cases h : a+b ≤ 2*c
  · have first := mul_nonneg (sq_nonneg (a+b-c)) (show 0 ≤ a+b+c by linarith)
    have second := mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr h)
    nlinarith only [first, second]
  · have first := mul_nonneg hc (show 0 ≤ (a+b)^2-c*(a+b)+c^2 by
        nlinarith only [sq_nonneg (a+b-c), sq_nonneg (a+b), sq_nonneg c])
    have second := mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ a+b-2*c by linarith)
    nlinarith only [first, second]

/-- When the equal-weight input is critical, the cubic inequality reduces
to Schur's inequality. The arguments are ordered using symmetry. -/
theorem schur_sorted (a b c : ℝ) (hc : 0 ≤ c) (hab : b ≤ a) (hbc : c ≤ b) :
    (a+b+c)^3 ≤ 4*(a^3+b^3+c^3)+15*a*b*c := by
  have t : 0 ≤ a+b-c := by linarith
  have u := mul_nonneg (sq_nonneg (a-b)) t
  have v := mul_nonneg hc (mul_nonneg (show 0 ≤ a-c by linarith)
    (show 0 ≤ b-c by linarith))
  nlinarith only [u,v]

theorem weighted_one_hole (l a b c : ℝ) (hl : 0 ≤ l) (bound : 5*l ≤ 8)
    (hc : 0 ≤ c) (hab : b ≤ a) (hbc : c ≤ b) :
    l*(a+b+c)^3 ≤ 4*(l*(a^3+b^3+c^3)+6*a*b*c) := by
  have term := mul_nonneg (show 0 ≤ 8-5*l by linarith)
    (mul_nonneg (mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ b by linarith)) hc)
  have base := mul_le_mul_of_nonneg_left (schur_sorted a b c hc hab hbc) hl
  nlinarith only [term,base]

theorem equal_weight_threshold (l : ℝ) :
    l*(1+1+1)^3 ≤ 4*(l*(1^3+1^3+1^3)+6*1*1*1) ↔ 5*l ≤ 8 := by
  constructor <;> intro h <;> linarith

/-- With the three weights scaled to sum to two, endpoint vectors are
(0,1,1) and its permutations. Their probabilities are the deficits. -/
theorem balanced_endpoints (a b c : ℝ) (sum : a+b+c=2)
    (ha : a ≤ 1) (hb : b ≤ 1) :
    (1-a)+(1-b)+(1-c)=1 ∧ (1-b)+(1-c)=a ∧ 1-c ≤ a*b := by
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith only [sum, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

/-- Merging the two lighter coordinates costs 3ab(a+b) in the cubes. -/
theorem merge_cost (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a+b ≤ c) :
    (a+b)^3-a^3-b^3 ≤ 3*a*b*c := by
  nlinarith only [mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hc)]

/-- The worst common penalty is already forced on one triple. -/
theorem penalty_necessary (l d : ℝ) :
    l/4 ≤ 3*l*(1/3:ℝ)^3+6*d*(1/3:ℝ)^3 ↔ 5*l ≤ 8*d := by
  constructor <;> intro h <;> linarith

/-- Choose a deterministic endpoint even when transforming back to the
original vertex weights changes the total mass of each outcome. -/
theorem choose_endpoint {ι : Type*} (s : Finset ι) (p mass cost : ι → ℝ)
    (base : ℝ) (hb : 0 ≤ base) (nonempty : s.Nonempty)
    (positive : ∀ i ∈ s, 0 < p i) (hm : ∀ i ∈ s, 0 ≤ mass i)
    (prob : ∑ i ∈ s, p i = 1) (mean : ∑ i ∈ s, p i * mass i = 1)
    (energy : ∑ i ∈ s, p i * cost i ≤ base) :
    ∃ i ∈ s, cost i ≤ base*(mass i)^3 := by
  have tangent : ∀ i ∈ s, 3*(mass i)-2 ≤ (mass i)^3 := by
    intro i hi
    nlinarith only [mul_nonneg (sq_nonneg (mass i - 1))
      (show 0 ≤ mass i + 2 by linarith [hm i hi])]
  have lower : 1 ≤ ∑ i ∈ s, p i * (mass i)^3 := by
    calc
      (1 : ℝ) = 3*(∑ i ∈ s, p i * mass i) - 2*(∑ i ∈ s, p i) := by rw [mean,prob]; norm_num
      _ = ∑ i ∈ s, p i * (3 * mass i - 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (tangent i hi) (positive i hi).le
  by_contra! allbad
  have strict : (∑ i ∈ s, p i*(base*(mass i)^3)) < ∑ i ∈ s, p i * cost i :=
    Finset.sum_lt_sum_of_nonempty nonempty fun i hi =>
      mul_lt_mul_of_pos_left (allbad i hi) (positive i hi)
  have eq : (∑ i ∈ s, p i*(base*(mass i)^3)) = base*(∑ i ∈ s, p i*(mass i)^3) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [eq] at strict
  nlinarith only [energy,strict,mul_nonneg hb (sub_nonneg.mpr lower)]

#print axioms one_hole
#print axioms weighted_one_hole
#print axioms equal_weight_threshold
#print axioms balanced_endpoints
#print axioms merge_cost
#print axioms penalty_necessary
#print axioms choose_endpoint

/-- The 3-density slack in a proper vertex restriction of the initial clique. -/
theorem clique_density_slack (k a : ℝ) :
    (k*(k-1)*(k-2)/6-2)*(a-3) - (k-3)*(a*(a-1)*(a-2)/6-1) =
      (a-3)*((k-3)*(k^2-a^2)/6-1) := by ring

/-- Two pieces sharing at most two vertices keep the proper-subgraph bound. -/
theorem glue_short_overlap (d a b overlap m n : ℝ) (hd : 1 ≤ d)
    (ho : overlap ≤ 2) (ha : m ≤ 1+d*(a-3)) (hb : n ≤ 1+d*(b-3)) :
    m+n ≤ 1+d*(a+b-overlap-3) := by
  have charge : 1 ≤ d*(3-overlap) :=
    one_mul (1 : ℝ) ▸ mul_le_mul hd (by linarith : 1 ≤ 3-overlap) zero_le_one (by linarith)
  linarith

/-- Restoring the common triple strengthens one of the two proper bounds. -/
theorem glue_shared_triple (d a b m n : ℝ)
    (ha : m+1 ≤ 1+d*(a-3)) (hb : n ≤ 1+d*(b-3)) :
    m+n ≤ 1+d*(a+b-6) := by linarith

#print axioms clique_density_slack
#print axioms glue_short_overlap
#print axioms glue_shared_triple

/-- A disjoint extension system spends its private points in the common pool
at most once, even when different roots request different colours. -/
theorem reservoir_obstruction {ι α : Type*} [DecidableEq α]
    (roots : Finset ι) (pool : Finset α) (petal : ι → Finset α) (d : ℕ)
    (disjoint : (↑roots : Set ι).PairwiseDisjoint (fun i => petal i ∩ pool))
    (cost : ∀ i ∈ roots, d ≤ (petal i ∩ pool).card)
    (short : pool.card < roots.card * d) : False := by
  have subset : roots.biUnion (fun i => petal i ∩ pool) ⊆ pool := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp hi).2
  have budget := Finset.card_le_card subset
  rw [Finset.card_biUnion disjoint] at budget
  have charge := Finset.sum_le_sum cost
  simp only [Finset.sum_const, smul_eq_mul] at charge
  omega

/-- Quantitative slack for the 127-type construction at k ≥ 100.
Here q=k-3, s=floor(k/2), d=q-s+1 and r=choose(k,3). -/
theorem one_fortieth_slack (k q d r L : ℝ)
    (hk : 100 ≤ k) (hq : q = k-3) (hd : k-4 ≤ 2*d)
    (hr : 50000 ≤ r) (hL : r*d-254 ≤ 254*L) :
    k+r*q/40 < 13*(L-q+1) := by
  have hd' : 3*k ≤ 520*d-254*q := by linarith
  have mulD := mul_nonneg (show 0 ≤ r by linarith) (sub_nonneg.mpr hd')
  have mulR := mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ k by linarith)
  nlinarith only [hk, hq, hL, mulD, mulR]

#print axioms reservoir_obstruction
#print axioms one_fortieth_slack

/-- If each root can avoid every previously occupied set up to the final
step's budget, the private sets can be chosen simultaneously. -/
theorem pack_private_sets {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (roots : Finset ι) (centre : Finset α) (q : ℕ)
    (allowed : ι → Finset α → Prop)
    (fresh : ∀ i ∈ roots, ∀ used : Finset α, centre ⊆ used →
      used.card ≤ centre.card + (roots.card - 1) * q →
      ∃ p : Finset α, allowed i p ∧ p.card ≤ q ∧ Disjoint p used) :
    ∃ f : ι → Finset α,
      (∀ i ∈ roots, allowed i (f i) ∧ (f i).card ≤ q ∧ Disjoint (f i) centre) ∧
      (↑roots : Set ι).PairwiseDisjoint f := by
  classical
  suffices aux : ∀ s : Finset ι, s ⊆ roots → ∃ f : ι → Finset α,
      (∀ i ∈ s, allowed i (f i) ∧ (f i).card ≤ q ∧ Disjoint (f i) centre) ∧
      (↑s : Set ι).PairwiseDisjoint f by
    exact aux roots (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => ∅, by simp, by simp⟩
  | @insert i s hi ih =>
    intro within
    have smaller : s ⊆ roots := (Finset.subset_insert i s).trans within
    obtain ⟨f, hf, pairs⟩ := ih smaller
    let used := centre ∪ s.biUnion f
    have oldCard : s.card ≤ roots.card - 1 := by
      have bound := Finset.card_le_card within
      rw [Finset.card_insert_of_notMem hi] at bound
      omega
    have sumBound : (∑ j ∈ s, (f j).card) ≤ s.card * q := by
      simpa using (Finset.sum_le_sum (fun j hj => (hf j hj).2.1))
    have usedBound : used.card ≤ centre.card + (roots.card-1)*q := by
      calc
        _ ≤ centre.card + (s.biUnion f).card := Finset.card_union_le _ _
        _ ≤ _ := Nat.add_le_add_left
          ((Finset.card_biUnion_le).trans (sumBound.trans (Nat.mul_le_mul_right q oldCard))) _
    obtain ⟨p, hp, size, free⟩ := fresh i (within (Finset.mem_insert_self _ _))
      used Finset.subset_union_left usedBound
    refine ⟨Function.update f i p, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · simpa using And.intro hp (And.intro size (free.mono_right Finset.subset_union_left))
      · have hji : j ≠ i := fun eq => hi (eq ▸ hjs)
        simpa [Function.update_of_ne hji] using hf j hjs
    · have disj : ∀ j ∈ s, Disjoint p (f j) := by
        intro j hj
        exact free.mono_right ((Finset.subset_biUnion_of_mem f hj).trans Finset.subset_union_right)
      intro a ha b hb hab
      change Disjoint (Function.update f i p a) (Function.update f i p b)
      rcases Finset.mem_insert.mp ha with rfl | has <;>
        rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact (hab rfl).elim
      · simpa [Function.update_of_ne hab.symm] using disj b hbs
      · simpa [Function.update_of_ne hab] using (disj a has).symm
      · have hai : a ≠ i := fun eq => hi (eq ▸ has)
        have hbi : b ≠ i := fun eq => hi (eq ▸ hbs)
        simpa [Function.update_of_ne hai, Function.update_of_ne hbi] using pairs has hbs hab

#print axioms pack_private_sets

/-- In one old block the cheaper of the root count and the point budget
is bounded by a linear charge in the number of central points. -/
theorem local_block_charge (a h : ℝ) (ha : 2 ≤ a) (hh : 3 ≤ h) :
    min (a*(a-1)*(a-2)) (h*(h-1)*(h-2)) ≤ a*(h-1)*(h-2) := by
  by_cases order : a ≤ h
  · refine le_trans (min_le_left _ _) ?_
    have prod := mul_le_mul (show a-1 ≤ h-1 by linarith)
      (show a-2 ≤ h-2 by linarith) (by linarith) (by linarith)
    nlinarith only [mul_nonneg (show 0 ≤ a by linarith) (sub_nonneg.mpr prod)]
  · refine le_trans (min_le_right _ _) ?_
    nlinarith only [mul_nonneg (show 0 ≤ a-h by linarith)
      (mul_nonneg (show 0 ≤ h-1 by linarith) (show 0 ≤ h-2 by linarith))]

theorem total_block_charge (k h : ℝ) (hh : 3 ≤ h) (size : 4*h ≤ k) :
    16*(h-1)*(h-2) ≤ (k-1)*(k-2) := by
  have prod := mul_le_mul (show 4*(h-1) ≤ k-1 by linarith)
    (show 4*(h-2) ≤ k-2 by linarith) (by linarith) (by linarith)
  linarith

noncomputable def tripleCount (k : ℝ) := k*(k-1)*(k-2)/6

theorem overlapping_extensions (j : ℝ) :
    tripleCount (j+3)-1 = j*(j^2+6*j+11)/6 := by unfold tripleCount; ring

theorem extension_overlap_gap (k i : ℝ) :
    tripleCount k-tripleCount (k-i) =
      i*(3*k^2-3*k*i+i^2-6*k+3*i+2)/6 := by unfold tripleCount; ring

#print axioms local_block_charge
#print axioms total_block_charge
#print axioms overlapping_extensions
#print axioms extension_overlap_gap

/-- Two saturated pools use every group element once on each side. -/
theorem full_pool_shifts {G : Type*} [AddCommGroup G] [Fintype G]
    (left right : Equiv.Perm G) (shift : G → G)
    (fits : ∀ i, right i = left i + shift i) : ∑ i, shift i = 0 := by
  have lhs : (∑ i, left i) = ∑ i : G, i := Equiv.sum_comp left id
  have rhs : (∑ i, right i) = ∑ i : G, i := Equiv.sum_comp right id
  have eqn : (∑ i, right i) = ∑ i, (left i + shift i) :=
    Finset.sum_congr rfl (fun i _ => fits i)
  rw [Finset.sum_add_distrib, lhs, rhs] at eqn
  apply add_left_cancel (a := ∑ i : G, i)
  simpa only [add_zero] using eqn.symm

theorem mixed_bits_nonzero (r ones : ℕ) (pos : 0 < ones) (mixed : ones < r) :
    (ones : ZMod r) ≠ 0 := by
  intro zero
  exact (Nat.not_le_of_lt mixed)
    (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff ..).mp zero))

#print axioms full_pool_shifts
#print axioms mixed_bits_nonzero

end Erdos564MissingFaces
