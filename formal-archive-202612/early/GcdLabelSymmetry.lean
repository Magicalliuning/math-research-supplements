import Mathlib

/-! Classifying all label permutations of 1..n which preserve the gcd of
every distinct pair. A divisor d can be read from the off-diagonal table
exactly where it has at least two multiples, i.e. for 2*d ≤ n. -/
namespace GcdLabelSymmetry

def number {n : ℕ} (i : Fin n) : ℕ := i.val+1
def edge {n : ℕ} (i j : Fin n) : ℕ := Nat.gcd (number i) (number j)
def Preserves {n : ℕ} (g : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, i ≠ j → edge (g i) (g j) = edge i j

def SameDivisors {n : ℕ} (i j : Fin n) : Prop :=
  ∀ d, 0 < d → 2*d ≤ n → (d ∣ number i ↔ d ∣ number j)

/-- A second vertex certifies divisibility, even when the first is d itself. -/
theorem visible {n d : ℕ} (positive : 0 < d) (small : 2*d ≤ n) (i : Fin n) :
    d ∣ number i ↔ ∃ j, j ≠ i ∧ d ∣ edge i j := by
  constructor
  · intro hit
    by_cases same : number i = d
    · let j : Fin n := ⟨2*d-1,by omega⟩
      have val : number j = 2*d := by dsimp [number,j]; omega
      have ne : j ≠ i := fun he => by have hh := (congrArg number he); rw [val,same] at hh; omega
      exact ⟨j,ne,Nat.dvd_gcd hit (by rw [val]; exact dvd_mul_left _ _)⟩
    · let j : Fin n := ⟨d-1,by omega⟩
      have val : number j = d := by dsimp [number,j]; omega
      exact ⟨j,fun he => same ((congrArg number he).symm.trans val),
        Nat.dvd_gcd hit (by rw [val])⟩
  · rintro ⟨j,_,h⟩
    exact h.trans (Nat.gcd_dvd_left _ _)

private theorem twice_gcd {a b : ℕ} (pos : 0 < a) (ord : a < b) : 2*Nat.gcd a b ≤ b := by
  have left := Nat.gcd_dvd_left a b
  have right := Nat.gcd_dvd_right a b
  have h := Nat.le_of_dvd pos left
  have h' := Nat.le_of_dvd (Nat.sub_pos_of_lt ord) (Nat.dvd_sub right left)
  omega

theorem edge_visible {n : ℕ} {i j : Fin n} (ne : i ≠ j) : 2*edge i j ≤ n := by
  have distinct : number i ≠ number j := fun eq => ne (Fin.ext (Nat.add_right_cancel eq))
  have pos (k : Fin n) : 0 < number k := Nat.succ_pos _
  have le (k : Fin n) : number k ≤ n := k.isLt
  rcases lt_or_gt_of_ne distinct with h | h
  · exact (twice_gcd (pos i) h).trans (le j)
  · simpa only [edge,Nat.gcd_comm (number i) (number j)] using (twice_gcd (pos j) h).trans (le i)

theorem inverse {n : ℕ} (g : Equiv.Perm (Fin n)) (h : Preserves g) : Preserves g.symm := by
  intro i j ne
  simpa only [g.apply_symm_apply] using (h _ _ (g.symm.injective.ne ne)).symm

private theorem transport {n d : ℕ} (g : Equiv.Perm (Fin n)) (h : Preserves g)
    (pos : 0 < d) (small : 2*d ≤ n) (i : Fin n) (hit : d ∣ number i) : d ∣ number (g i) := by
  obtain ⟨j,neq,hj⟩ := (visible pos small i).mp hit
  exact (visible pos small (g i)).mpr ⟨g j,g.injective.ne neq,(h i j (Ne.symm neq)) ▸ hj⟩

private theorem edge_divides {n : ℕ} (g : Equiv.Perm (Fin n))
    (same : ∀ i, SameDivisors i (g i)) {i j : Fin n} (ne : i ≠ j) : edge i j ∣ edge (g i) (g j) := by
  have pos : 0 < edge i j := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  have small := edge_visible ne
  exact Nat.dvd_gcd ((same i _ pos small).mp (Nat.gcd_dvd_left _ _))
    ((same j _ pos small).mp (Nat.gcd_dvd_right _ _))

/-- The automorphism group is the product of permutation groups of the
classes with equal divisors up to floor(n/2). This criterion holds for
every n, including the empty and one-label tables. -/
theorem classify {n : ℕ} (g : Equiv.Perm (Fin n)) : Preserves g ↔ ∀ i, SameDivisors i (g i) := by
  constructor
  · intro h i d pos small
    refine ⟨transport g h pos small i,fun hit => ?_⟩
    simpa only [g.symm_apply_apply] using transport g.symm (inverse g h) pos small (g i) hit
  · intro same i j ne
    have back (k : Fin n) : SameDivisors k (g.symm k) := by
      intro d pos hd
      simpa only [g.apply_symm_apply] using (same (g.symm k) d pos hd).symm
    apply Nat.dvd_antisymm _ (edge_divides g same ne)
    simpa only [g.symm_apply_apply] using edge_divides g.symm back (g.injective.ne ne)

def visibleDivisors (n a : ℕ) : Finset ℕ := (Finset.Icc 1 (n/2)).filter (fun d => d ∣ a)
def representative (n a : ℕ) : ℕ := (visibleDivisors n a).lcm id

private theorem mem_visible {n a d : ℕ} :
    d ∈ visibleDivisors n a ↔ 0 < d ∧ 2*d ≤ n ∧ d ∣ a := by
  simp only [visibleDivisors,Finset.mem_filter,Finset.mem_Icc]
  omega

private theorem rep_dvd (n a : ℕ) : representative n a ∣ a :=
  Finset.lcm_dvd (fun _ h => (mem_visible.mp h).2.2)

private theorem dvd_rep {n a d : ℕ} (positive : 0 < d) (small : 2*d ≤ n) (hit : d ∣ a) :
    d ∣ representative n a :=
  Finset.dvd_lcm (f := id) (mem_visible.mpr ⟨positive,small,hit⟩)

theorem same_iff_key {n : ℕ} (i j : Fin n) :
    SameDivisors i j ↔ representative n (number i) = representative n (number j) := by
  constructor
  · intro h
    apply congrArg (fun s : Finset ℕ => s.lcm id)
    ext d
    rw [mem_visible,mem_visible]
    exact ⟨fun ⟨p,b,z⟩ => ⟨p,b,(h d p b).mp z⟩,fun ⟨p,b,z⟩ => ⟨p,b,(h d p b).mpr z⟩⟩
  · intro h d p b
    constructor
    · intro z
      have left := dvd_rep p b z
      rw [h] at left
      exact left.trans (rep_dvd n (number j))
    · intro z
      have right := dvd_rep p b z
      rw [←h] at right
      exact right.trans (rep_dvd n (number i))

private theorem twice_proper {a d : ℕ} (pos : 0 < a) (div : d ∣ a) (ne : d ≠ a) : 2*d ≤ a := by
  have le := Nat.le_of_dvd pos div
  have low : d < a := by omega
  have sub := Nat.le_of_dvd (Nat.sub_pos_of_lt low) (Nat.dvd_sub div (dvd_refl d))
  omega

theorem key_of_small {n a : ℕ} (pos : 0 < a) (small : 2*a ≤ n) : representative n a = a :=
  Nat.dvd_antisymm (rep_dvd _ _) (dvd_rep pos small (dvd_refl a))

/-- Every prime power dividing such a label is a proper divisor (except
possibly 1), and is therefore visible in the off-diagonal table. -/
theorem key_of_not_prime_power {n a : ℕ} (pos : 0 < a) (le : a ≤ n) (h : ¬ IsPrimePow a) :
    representative n a = a := by
  apply Nat.dvd_antisymm (rep_dvd _ _)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hit
  by_cases zero : k = 0
  · simp [zero]
  · have ne : p^k ≠ a := fun eq => h ((isPrimePow_nat_iff a).mpr ⟨p,k,hp,by omega,eq⟩)
    exact dvd_rep (pow_pos hp.pos _) ((twice_proper pos hit ne).trans le) hit

/-- A prime power in the upper half shares exactly the visible divisors
of the preceding power. Hence a large prime shares the class of 1. -/
theorem key_of_large_power {n p k : ℕ} (hp : p.Prime) (included : p^(k+1) ≤ n)
    (large : n < 2*p^(k+1)) : representative n (p^(k+1)) = p^k := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro d hd
    obtain ⟨_,small,hit⟩ := mem_visible.mp hd
    obtain ⟨j,le,rfl⟩ := (Nat.dvd_prime_pow hp).mp hit
    have ne : j ≠ k+1 := fun eq => by subst j; omega
    exact pow_dvd_pow p (by omega : j ≤ k)
  · have b : 2*p^k ≤ p^(k+1) := by
      calc
        2*p^k ≤ p*p^k := Nat.mul_le_mul_right _ hp.two_le
        _ = p^(k+1) := by rw [pow_succ,Nat.mul_comm]
    exact dvd_rep (pow_pos hp.pos _) (b.trans included) (pow_dvd_pow p (by omega))

def key {n : ℕ} (i : Fin n) : Fin (n+1) :=
  ⟨representative n (number i),Nat.lt_succ_of_le ((Nat.le_of_dvd (Nat.succ_pos _) (rep_dvd _ _)).trans i.isLt)⟩

theorem preserves_iff_key {n : ℕ} (g : Equiv.Perm (Fin n)) : Preserves g ↔ ∀ i, key (g i) = key i := by
  rw [classify]
  exact ⟨fun h i => Fin.ext ((same_iff_key _ _).mp (h i)).symm,
    fun h i => (same_iff_key _ _).mpr (congrArg Fin.val (h i)).symm⟩

abbrev Fiber {n : ℕ} (c : Fin (n+1)) := {i : Fin n // key i = c}
abbrev Family (n : ℕ) := (c : Fin (n+1)) → Equiv.Perm (Fiber c)
abbrev Aut (n : ℕ) := {g : Equiv.Perm (Fin n) // Preserves g}

private def join {n : ℕ} (f : Family n) : Equiv.Perm (Fin n) :=
  let e := Equiv.sigmaFiberEquiv (key (n := n))
  (e.symm.trans (Equiv.sigmaCongrRight f)).trans e

private def split {n : ℕ} (g : Equiv.Perm (Fin n)) (h : ∀ i, key (g i) = key i) : Family n := fun c =>
  ⟨fun i => ⟨g i,(h _).trans i.property⟩,
    fun i => ⟨g.symm i,(h (g.symm i)).symm.trans (by simpa only [g.apply_symm_apply] using i.property)⟩,
    fun i => Subtype.ext (g.symm_apply_apply i),fun i => Subtype.ext (g.apply_symm_apply i)⟩

def all_relabelings (n : ℕ) : Family n ≃ Aut n where
  toFun f := ⟨join f,(preserves_iff_key _).mpr (fun i => (f (key i) ⟨i,rfl⟩).property)⟩
  invFun g := split g.val ((preserves_iff_key _).mp g.property)
  left_inv f := by
    funext c
    apply Equiv.ext
    rintro ⟨i,rfl⟩
    rfl
  right_inv g := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rfl

theorem number_of_relabelings (n : ℕ) :
    Nat.card (Aut n) = ∏ c : Fin (n+1), (Fintype.card (Fiber c)).factorial := by
  rw [←Nat.card_congr (all_relabelings n),Nat.card_eq_fintype_card,Fintype.card_pi]
  simp_rw [Fintype.card_perm]

#print axioms visible
#print axioms edge_visible
#print axioms classify
#print axioms same_iff_key
#print axioms key_of_small
#print axioms key_of_not_prime_power
#print axioms key_of_large_power
#print axioms all_relabelings
#print axioms number_of_relabelings
end GcdLabelSymmetry
