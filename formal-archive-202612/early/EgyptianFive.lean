import EgyptianTopLayer

/-! The multiplier-five case of Jon E. Schoenfield's largest-denominator
criterion (OEIS A092671). At n=10 the largest prime-power assumption matters. -/
namespace EgyptianFive
open Finset Erdos292 EgyptianTopLayer

private structure Row where
  prime : ℕ
  anchor : ℕ
  keep : Finset ℕ
  finish : Finset ℕ

/-- Rows expand 1/anchor first to a new maximum anchor*prime, and
finally to a new maximum 5*prime. Every identity is checked over ℚ. -/
private def rows : Fin 13 → Row := ![
  ⟨3, 6, {9,18}, {10,15}⟩,
  ⟨7, 6, {7,42}, {14,15,35}⟩,
  ⟨11, 6, {12,22,44,66}, {20,22,33,44,55}⟩,
  ⟨13, 6, {10,26,65,78}, {13,26,52,60,65}⟩,
  ⟨17, 6, {12,17,68,102}, {15,17,34,85}⟩,
  ⟨19, 20, {24,342,360,380}, {38,76,95}⟩,
  ⟨23, 15, {20,120,184,345}, {23,69,115}⟩,
  ⟨29, 20, {24,232,435,580}, {29,116,145}⟩,
  ⟨31, 30, {31,930}, {62,93,155}⟩,
  ⟨47, 60, {66,1598,1870,2820}, {141,188,235}⟩,
  ⟨61, 30, {36,244,1098,1830}, {61,122,183,305}⟩,
  ⟨107, 60, {66,1070,2354,6420}, {107,321,428,535}⟩,
  ⟨137, 60, {66,1370,1507,8220}, {137,274,411,548,685}⟩]

private def base : ℕ → Finset ℕ
  | 6 => {2,3,6}
  | 15 => {2,3,10,15}
  | 20 => {2,4,5,20}
  | 30 => {2,4,6,20,30}
  | 60 => {2,3,10,20,60}
  | _ => ∅

private def partition (s : Finset ℕ) (m : ℕ) : Prop :=
  s ⊆ Icc 1 m ∧ m ∈ s ∧ ∑ d ∈ s, (1:ℚ)/d = 1

private def split (s : Finset ℕ) (a b : ℕ) : Prop :=
  s ⊆ Ioc a b ∧ b ∈ s ∧ ∑ d ∈ s, (1:ℚ)/d = 1/a

private instance (s : Finset ℕ) (m : ℕ) : Decidable (partition s m) := by
  unfold partition; infer_instance
private instance (s : Finset ℕ) (a b : ℕ) : Decidable (split s a b) := by
  unfold split; infer_instance

private lemma verified : ∀ i : Fin 13, let r := rows i
    0 < r.prime ∧ partition (base r.anchor) r.anchor ∧
      split r.keep r.anchor (r.anchor*r.prime) ∧ split r.finish r.anchor (5*r.prime) := by
  decide +kernel

theorem candidates_five : primeCandidates 5 = {2,3,7,11,13,17,19,23,29,31,47,61,107,137} := by
  decide +kernel

private lemma rows_complete : (primeCandidates 5).erase 2 = univ.image (fun i => (rows i).prime) := by
  decide +kernel

private lemma from_row (i : Fin 13) (k : ℕ) : 5*(rows i).prime^(k+1) ∈ A := by
  let r := rows i
  obtain ⟨hp,base_ok,keep,finish⟩ := verified i
  have aux (j : ℕ) : r.anchor*r.prime^j ∈ A := by
    induction j with
    | zero => simpa using (show r.anchor ∈ A from ⟨base r.anchor, base_ok⟩)
    | succ j ih =>
      have h := expand (a:=r.anchor) (b:=r.anchor*r.prime) ⟨r.keep,keep⟩ (pow_pos hp j) ih
      convert h using 1
      rw [pow_succ]
      ring
  have h := expand (a:=r.anchor) (b:=5*r.prime) ⟨r.finish,finish⟩ (pow_pos hp k) (aux k)
  change 5*r.prime^(k+1) ∈ A
  convert h using 1
  rw [pow_succ]
  ring

/-- van Doorn's doubling argument, which works for every maximum greater than one. -/
private lemma double_mem {n : ℕ} (hn : n ∈ A) (hn' : 1 < n) : 2*n ∈ A := by
  obtain ⟨S,hS,hm,hs⟩ := hn
  simp at hs
  have h1 : 1 ∉ S := fun c => by
    simpa [hs] using single_lt_sum (f := fun k : ℕ => (1:ℚ)/k) hn'.ne' c hm
      (by positivity) (by simp)
  refine ⟨insert 2 (S.image (2*·)), by grind, by simp [hm], ?_⟩
  rw [sum_insert (by simpa using h1), sum_image (by simp)]
  norm_num [← sum_mul, hs]

private lemma two_from_square (k : ℕ) : 5*2^(k+2) ∈ A := by
  induction k with
  | zero => exact ⟨{2,4,5,20}, by decide, by decide, by decide +kernel⟩
  | succ k ih =>
    have h := double_mem ih (by have := pow_pos (by decide : 0 < 2) (k+2); omega)
    convert h using 1
    rw [pow_succ 2 (k+2)]
    ring

/-- The only exceptional input for the strengthened test on arbitrary
prime-power divisors with quotient five is n=10, divisor 2. -/
theorem ten_boundary : 10 ∉ A ∧
    ∃ T ⊆ Ico 1 (5:ℕ), (2:ℤ) ∣ (1/(5:ℚ) + ∑ x ∈ T, 1/(x:ℚ)).num := by
  constructor
  · intro mem
    have h := (EgyptianPrimePowers.two_iff (p:=5) (k:=1) (by decide) (by decide)).mp mem
    omega
  · exact ⟨{1},by decide,by decide +kernel⟩

set_option maxHeartbeats 1800000 in
theorem five_iff {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    5*p^k ∈ A ↔ p ∈ primeCandidates 5 ∧ (p ≠ 2 ∨ 1 < k) := by
  constructor
  · intro h
    refine ⟨candidate_necessary (m:=5) hp hk h, ?_⟩
    by_cases h2 : p=2
    · subst p
      right
      by_contra hk'
      have eq : k=1 := by omega
      subst k
      exact ten_boundary.1 h
    · exact Or.inl h2
  · rintro ⟨can,bound⟩
    by_cases h2 : p=2
    · subst p
      have h : 2 ≤ k := bound.resolve_left (fun ne => ne rfl)
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h
      subst k
      simpa [Nat.add_comm] using two_from_square a
    · have mem := mem_erase.mpr ⟨h2,can⟩
      rw [rows_complete] at mem
      obtain ⟨i,_,rfl⟩ := mem_image.mp mem
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact from_row i a

private lemma candidate_of_witness {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (w : ∃ T ⊆ Ico 1 m, (p:ℤ) ∣ (1/(m:ℚ) + ∑ x ∈ T, 1/(x:ℚ)).num) :
    p ∈ primeCandidates m := by
  obtain ⟨z,hz,hd⟩ := test_iff_witness.mpr w
  have positive : 0 < z := by
    obtain ⟨T,_,rfl⟩ := mem_spectrum.mp hz
    apply Rat.num_pos.mpr
    positivity
  apply mem_biUnion.mpr
  refine ⟨z,hz,Nat.mem_primeFactors.mpr ⟨hp,?_,Int.natAbs_ne_zero.mpr positive.ne'⟩⟩
  apply Int.natCast_dvd_natCast.mp
  rwa [Int.natAbs_of_nonneg positive.le]

set_option maxHeartbeats 1800000 in
/-- Full original biconditional when the greatest prime-power divisor has quotient at most five. -/
theorem schoenfield_le_five {n p e : ℕ} (hn : 1 < n) (hp : p.Prime) (he : 0 < e)
    (greatest : IsGreatest {d : ℕ | d ∣ n ∧ IsPrimePow d} (p^e)) (hm : n / p^e ≤ 5) :
    OMA.S_oeis_a092671.InA092671 n ↔
      ∃ T ⊆ Ico 1 (n / p^e), (p:ℤ) ∣ (1/((n / p^e : ℕ):ℚ) + ∑ x ∈ T, 1/(x:ℚ)).num := by
  have hd : p^e ∣ n := greatest.1.1
  by_cases small : n/p^e ≤ 4
  · exact schoenfield_le_four hn hp he hd small
  refine ⟨schoenfield_necessary hp he hd, ?_⟩
  obtain ⟨m,rfl⟩ := hd
  simp only [Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] at hm small ⊢
  have eq : m=5 := by omega
  subst m
  intro w
  change p^e * 5 ∈ A
  rw [Nat.mul_comm]
  refine (five_iff hp he).mpr ⟨candidate_of_witness (m:=5) (by decide) hp w, ?_⟩
  by_contra! exceptional
  obtain ⟨rfl,le⟩ := exceptional
  have eq : e=1 := by omega
  subst e
  have h := greatest.2 (show 5 ∈ {d : ℕ | d ∣ 2^1*5 ∧ IsPrimePow d} from
    ⟨by decide, (by decide : Nat.Prime 5).isPrimePow⟩)
  norm_num at h

end EgyptianFive

#print axioms EgyptianFive.candidates_five
#print axioms EgyptianFive.ten_boundary
#print axioms EgyptianFive.five_iff
#print axioms EgyptianFive.schoenfield_le_five

