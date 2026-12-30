import BabaiSeressPeriodCover
import Mathlib.Data.Nat.Log

/-!
# 把原题化为在词球中遇到指定阶区间

对充分大的 `n`，为素数 `p = 3,5,7,11,13` 各取一个长度为 `p` 的幂的循环。
每个长度都取不超过 `n/5` 的最大 `p` 幂。它们之和不超过 `n`，两两互素且都是奇数。
五个循环的乘积是一个偶置换，阶在 `(n^4,n^5]` 内。其余点都固定。
-/

namespace BabaiSeressOrderWindow

open Equiv Equiv.Perm BabaiSeressConjectures BabaiSeressDiameterTransfer
  BabaiSeressQuarterSupport BabaiSeressElementOrder

private def lengthAt (m p : ℕ) := p ^ Nat.log p m

private theorem length_bounds {m p : ℕ} (p2 : 2 ≤ p) (pm : p ≤ m) :
    2 ≤ lengthAt m p ∧ lengthAt m p ≤ m ∧ m < p*lengthAt m p := by
  have lelog : 1 ≤ Nat.log p m := Nat.le_log_of_pow_le p2 (by simpa)
  refine ⟨p2.trans ?_, Nat.pow_log_le_self _ (by omega), ?_⟩
  · simpa [lengthAt] using Nat.pow_le_pow_right (by omega : 0 < p) lelog
  · simpa [lengthAt, pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self p2 m

theorem exists_odd_order_in_window (n : ℕ) (big : 100^5 < n) :
    ∃ g : alternatingGroup (Fin n), n^4 < orderOf (g : Perm (Fin n)) ∧
      orderOf (g : Perm (Fin n)) ≤ n^5 ∧ Odd (orderOf g.val) := by
  let L := lengthAt (n/5)
  let lens : Multiset ℕ := L 3 ::ₘ L 5 ::ₘ L 7 ::ₘ L 11 ::ₘ L 13 ::ₘ 0
  have size (p : ℕ) (hp : 2 ≤ p) (ht : p ≤ 13) :
      2 ≤ L p ∧ L p ≤ n/5 ∧ n < 100*L p := by
    obtain ⟨lo, hi, scale⟩ := length_bounds hp (show p ≤ n/5 by omega)
    change n/5 < p*L p at scale
    have scale' := scale.trans_le (Nat.mul_le_mul_right (L p) ht)
    exact ⟨lo, hi, by omega⟩
  have b3 := size 3 (by decide) (by decide)
  have b5 := size 5 (by decide) (by decide)
  have b7 := size 7 (by decide) (by decide)
  have b11 := size 11 (by decide) (by decide)
  have b13 := size 13 (by decide) (by decide)
  obtain ⟨g, typeG⟩ := (exists_with_cycleType_iff (Fin n) (m := lens)).mpr (by
    constructor
    · simp only [lens, Multiset.sum_cons, Multiset.sum_zero, Fintype.card_fin]
      omega
    · simp only [lens, Multiset.mem_cons, Multiset.notMem_zero, or_false]
      rintro a (rfl | rfl | rfl | rfl | rfl) <;> omega)
  have ev : g ∈ alternatingGroup (Fin n) := by
    rw [mem_alternatingGroup, sign_of_cycleType, typeG]
    have oddL {p : ℕ} (h : Odd p) : Odd (L p) := h.pow
    have odd3 := oddL (by decide : Odd 3)
    have odd5 := oddL (by decide : Odd 5)
    have odd7 := oddL (by decide : Odd 7)
    have odd11 := oddL (by decide : Odd 11)
    have odd13 := oddL (by decide : Odd 13)
    have he : Even (lens.sum + lens.card) := by
      simp only [lens, Multiset.sum_cons, Multiset.sum_zero, Multiset.card_cons, Multiset.card_zero]
      simp only [Nat.odd_iff] at odd3 odd5 odd7 odd11 odd13
      rw [Nat.even_iff]
      omega
    exact Even.neg_one_pow he
  have cp (i j : ℕ) (hc : Nat.Coprime i j) : Nat.Coprime (L i) (L j) := hc.pow _ _
  have ord : orderOf g = L 3 * (L 5 * (L 7 * (L 11 * L 13))) := by
    rw [← lcm_cycleType, typeG]
    simp only [lens, Multiset.lcm_cons, Multiset.lcm_zero, lcm_eq_nat_lcm, Nat.lcm_one_right]
    have c11 := cp 11 13 (by decide)
    have c7 := (cp 7 11 (by decide)).mul_right (cp 7 13 (by decide))
    have c5 := (cp 5 7 (by decide)).mul_right
      ((cp 5 11 (by decide)).mul_right (cp 5 13 (by decide)))
    have c3 := (cp 3 5 (by decide)).mul_right ((cp 3 7 (by decide)).mul_right
      ((cp 3 11 (by decide)).mul_right (cp 3 13 (by decide))))
    rw [c11.lcm_eq_mul, c7.lcm_eq_mul, c5.lcm_eq_mul, c3.lcm_eq_mul]
  let M := L 3 * (L 5 * (L 7 * (L 11 * L 13)))
  have scaled : n^5 < 100^5*M := by
    calc
      n^5 = n*(n*(n*(n*n))) := by ring
      _ < (100*L 3)*((100*L 5)*((100*L 7)*((100*L 11)*(100*L 13)))) := by
        gcongr <;> omega
      _ = 100^5*M := by dsimp [M]; ring
  refine ⟨⟨g,ev⟩, ?_, ?_, ?_⟩
  · change n^4 < orderOf g
    rw [ord]
    change n^4 < M
    by_contra! low
    have bad := (Nat.mul_le_mul (le_of_lt big) low)
    have eq : n*n^4 = n^5 := by ring
    omega
  · change orderOf g ≤ n^5
    rw [ord, show n^5 = n*(n*(n*(n*n))) by ring]
    gcongr <;> omega
  · change Odd (orderOf g)
    rw [ord]
    have oddL {p : ℕ} (hp : Odd p) : Odd (L p) := hp.pow
    exact (oddL (by decide : Odd 3)).mul ((oddL (by decide : Odd 5)).mul
      ((oddL (by decide : Odd 7)).mul ((oddL (by decide : Odd 11)).mul (oddL (by decide : Odd 13)))))

theorem exists_order_in_window (n : ℕ) (big : 100^5 < n) :
    ∃ g : alternatingGroup (Fin n), n^4 < orderOf (g : Perm (Fin n)) ∧
      orderOf (g : Perm (Fin n)) ≤ n^5 := by
  obtain ⟨g,lo,hi,_⟩ := exists_odd_order_in_window n big
  exact ⟨g,lo,hi⟩

theorem short_of_cayley_diameter {G : Type*} [Group G] [Fintype G] {S : Set G}
    (gen : Subgroup.closure S = ⊤) {K : ℕ} (diam : (cayleyGraph S).diam ≤ K) (p : G) : Short S K p := by
  have conn : (cayleyGraph S).Connected := by
    refine (cayleyGraph S).connected_iff.mpr ⟨?_, inferInstance⟩
    intro x y
    obtain ⟨h, hh, eq⟩ := short_transporter gen (1 : G) (x⁻¹*y)
    have he : h = x⁻¹*y := by simpa using eq
    have d : (cayleyGraph S).edist x y ≤ Fintype.card G := by simpa [he] using hh x
    exact SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) d)
  intro x
  rw [← (conn x _).coe_dist_eq_edist]
  exact_mod_cast (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp conn)).trans diam

theorem short_of_global_diameter {G : Type*} [Group G] [Fintype G] {S : Set G}
    (gen : Subgroup.closure S = ⊤) {K : ℕ} (diam : groupDiam G ≤ K) (p : G) : Short S K p := by
  have le : (cayleyGraph S).diam ≤ groupDiam G := by
    apply le_csSup
    · apply (Set.finite_range (fun T : Set G => (cayleyGraph T).diam)).bddAbove.mono
      rintro _ ⟨T, _, rfl⟩
      exact ⟨T, rfl⟩
    · exact ⟨S, gen, rfl⟩
  exact short_of_cayley_diameter gen (le.trans diam) p

theorem conjecture_iff_short_order_window :
    (type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating) ↔
      ∃ D : ℕ, ∀ n : ℕ, 100^5 < n → ∀ S : Set (alternatingGroup (Fin n)),
        Subgroup.closure S = ⊤ → ∃ g : alternatingGroup (Fin n), Short S (n^D) g ∧
          n^4 < orderOf (g : Perm (Fin n)) ∧ orderOf (g : Perm (Fin n)) ≤ n^5 := by
  constructor
  · rintro ⟨D, diam⟩
    refine ⟨D, fun n hn S gen => ?_⟩
    obtain ⟨g, lo, hi⟩ := exists_order_in_window n hn
    exact ⟨g, short_of_global_diameter gen (by exact_mod_cast diam n) g, lo, hi⟩
  · rintro ⟨D, get⟩
    apply conjecture_iff_quarter_support.mpr
    let C := max (D+5) (100^5)
    refine ⟨C, fun n hn S gen => ?_⟩
    by_cases big : 100^5 < n
    · obtain ⟨g, hg, lo, hi⟩ := get n big S gen
      obtain ⟨e, he, ne, small⟩ := sparse_power (g : Perm (Fin n))
        (by simp; omega) (by simpa using lo)
      have powers (j : ℕ) : Short S (n^D*j) (g^j) := by
        induction j with
        | zero => intro x; simp
        | succ j ih => simpa [Nat.mul_succ, pow_succ] using short_mul ih hg
      refine ⟨g^e, fun eq => ne (congrArg Subtype.val eq), short_mono ?_ (powers e), by simpa using small⟩
      calc
        _ ≤ n^D*n^5 := Nat.mul_le_mul_left _ (he.trans hi)
        _ = n^(D+5) := (pow_add ..).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (le_max_left ..)
    · let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      let c : Fin n := ⟨2, by omega⟩
      have hc := isThreeCycle_swap_mul_swap_same (show a ≠ b by simp [a,b])
        (show a ≠ c by simp [a,c]) (show b ≠ c by simp [b,c])
      let g : alternatingGroup (Fin n) := ⟨_, hc.mem_alternatingGroup⟩
      obtain ⟨h, cost, eq⟩ := short_transporter gen (1 : alternatingGroup (Fin n)) g
      have eq' : h = g := by simpa using eq
      have supp : (g : Perm (Fin n)).support.card = 3 := hc.card_support
      refine ⟨g, ?_, short_mono ?_ (eq' ▸ cost), by omega⟩
      · rintro eq
        simp [eq] at supp
      · calc
          Fintype.card (alternatingGroup (Fin n)) ≤ Fintype.card (Perm (Fin n)) :=
            Fintype.card_le_of_injective _ Subtype.val_injective
          _ = n.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
          _ ≤ n^n := n.factorial_le_pow
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by dsimp [C]; omega)

end BabaiSeressOrderWindow

#print axioms BabaiSeressOrderWindow.exists_order_in_window
#print axioms BabaiSeressOrderWindow.conjecture_iff_short_order_window
