import IntervalLayers
import TaggedBounds

/-! A sufficient layer criterion for the original integer multiset statement.
All positive layers may be used at their given multiplicities, with the original number of blocks.
Written with OpenAI Codex. -/
open Finset DenewadePair
namespace OMA.S_finance_monotone_count_vector_blocks

def positiveBag (K : ℕ) (y : ℕ → ℕ) : Bag :=
  ∑ i ∈ range K, Multiset.replicate (y (i+1)) (i+1)

def heightCount (K : ℕ) (y : ℕ → ℕ) (i : ℕ) :=
  if i=K then y i else y i - y (i+1)

def perHeight (K m : ℕ) (y : ℕ → ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ K → DenewadePair.Divisible m i (heightCount K y i)

theorem decomposeZero (K : ℕ) (y : ℕ → ℕ) :
    countMultiset K y = positiveBag K y + pad (y 0) := by
  rw [countMultiset,sum_range_succ',positiveBag,pad_eq]

private theorem takeLayer (K : ℕ) (y : ℕ → ℕ)
    (hy : ∀ v, v < K+1 → y (v+1) ≤ y v) :
    positiveBag (K+1) y =
      positiveBag K (fun i => y i-y (K+1)) + y (K+1) • stretch 1 (K+1) := by
  have hmono (i : ℕ) (h : i < K) : y (K+1) ≤ y (i+1) := by
    have hs (j : ℕ) (hj : i+1 ≤ j) (hj' : j ≤ K+1) : y j ≤ y (i+1) := by
      induction j,hj using Nat.le_induction with
      | base => rfl
      | succ j _ ih => exact (hy j (by omega)).trans (ih (by omega))
    exact hs _ (by omega) le_rfl
  rw [positiveBag,positiveBag,sum_range_succ,← cat 1 K 1,single,nsmul_add,
    ← add_assoc,add_comm 1 K, Multiset.nsmul_singleton]
  congr 1
  rw [stretch,seq,← Finset.sum_nsmul,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [add_comm 1 i, Multiset.nsmul_singleton, ← Multiset.replicate_add,
    Nat.sub_add_cancel (hmono _ (mem_range.mp hi))]

theorem balancedLayers {m : ℕ} (hm : 1 ≤ m) (K : ℕ) (y : ℕ → ℕ)
    (hy : ∀ v, v < K → y (v+1) ≤ y v) (hh : perHeight K m y) :
    ∃ c, Near m c (positiveBag K y) := by
  induction K generalizing y with
  | zero => exact ⟨0,by simpa [positiveBag] using Near.empty m⟩
  | succ K ih =>
    have hq := hh (K+1) (by omega) le_rfl
    simp only [heightCount,if_true] at hq
    obtain ⟨b,hb⟩ := common hm hq
    let f := fun v => y v-y (K+1)
    have ha : perHeight K m f := by
      intro i hi hl
      have he : heightCount K f i = heightCount (K+1) y i := by
        dsimp only [heightCount,f]
        rw [if_neg (by omega : i ≠ K+1)]
        split_ifs with he
        · subst i; rfl
        · have h1 : y (K+1) ≤ y (i+1) := by
            have hs (j : ℕ) (hj : i+1 ≤ j) (hj' : j ≤ K+1) : y j ≤ y (i+1) := by
              induction j,hj using Nat.le_induction with
              | base => rfl
              | succ j _ ih => exact (hy j (by omega)).trans (ih (by omega))
            exact hs _ (by omega) le_rfl
          omega
      rw [he]
      exact hh _ hi (by omega)
    obtain ⟨a,ha'⟩ := ih f (fun i hi => Nat.sub_le_sub_right (hy i (by omega)) _) ha
    rw [takeLayer K y hy]
    exact ⟨a+b,ha'.add hb⟩

theorem usePositive {n K m c : ℕ} (hm : 1 ≤ m)
    (y : ℕ → ℕ) (hmass : ∑ v ∈ range (K+1), y v = n*m)
    (hweight : ∑ v ∈ range (K+1), v*y v = c*m)
    (hp : ∃ d, Near m d (positiveBag K y)) :
    ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (blocks i)) ∧
      ∑ i, blocks i = countMultiset K y := by
  obtain ⟨d,hd⟩ := hp
  have hs := congrArg Multiset.card (decomposeZero K y)
  rw [Tagged.inventory_card,hmass,Multiset.card_add,pad_eq,Multiset.card_replicate] at hs
  have hx := hd.pad_to (n:=n) (by omega)
  rw [show n*m-(positiveBag K y).card=y 0 by omega,← decomposeZero] at hx
  obtain ⟨f,hf,he⟩ := hx.asFin
  have h := congrArg Multiset.sum he
  rw [Multiset.sum_sum,Tagged.inventory_sum,hweight,
      sum_congr rfl (fun i _ => (hf i).2),sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,mul_comm c m] at h
  have hdc := Nat.eq_of_mul_eq_mul_left hm h
  refine ⟨f,fun i => ⟨(hf i).1,?_,(hf i).2.trans hdc⟩,he⟩
  intro v hv
  apply Tagged.entryBound (y:=y)
  rw [← he]
  exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩

theorem per_height_solution (n K m c : ℕ) (_hn : 2 ≤ n) (_hK : 1 ≤ K)
    (hm : 1 ≤ m) (_hkc : K ≤ c) (y : ℕ → ℕ)
    (hy : ∀ v, v < K → y (v + 1) ≤ y v)
    (hmass : ∑ v ∈ Finset.range (K + 1), y v = n * m)
    (hweight : ∑ v ∈ Finset.range (K + 1), v * y v = c * m)
    (hh : perHeight K m y) :
    ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (blocks i)) ∧
      ∑ i, blocks i = countMultiset K y :=
  usePositive hm y hmass hweight (balancedLayers hm K y hy hh)

end OMA.S_finance_monotone_count_vector_blocks
