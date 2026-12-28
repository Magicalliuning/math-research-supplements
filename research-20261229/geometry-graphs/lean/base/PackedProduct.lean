import WordPacking
import RankedKeys

/-!
Multiplication at a legal index is exactly disjoint subset convolution.
The width includes a bound on the contributions at all illegal slots.
-/
open Finset SimpleGraph

namespace OMA.S_half_connected_spanning_subgraphs.RootDP.Words
open Masks

variable {n : ℕ} {w : Fin n → ℕ} {l : List (Fin n)} {r : Fin n}
variable {v t : Finset (Fin n) → ℕ} {S : Finset (Fin n)} {b d : ℕ}

def width (k b : ℕ) : ℕ := k+k+(b+b)+1

lemma enough (k b : ℕ) : b < width k b := by
  unfold width
  omega

private lemma pair_fit (hn : l.Nodup)
    (hd : l.length+l.length+(b+b) < d)
    (hv : ∀ X ∈ l.toFinset.powerset, v X < 2^b)
    (ht : ∀ Y ∈ l.toFinset.powerset, t Y < 2^b) (w : Fin n → ℕ) (j : ℕ) :
    (∑ p ∈ l.toFinset.powerset ×ˢ l.toFinset.powerset
        with code w p.1 + code w p.2 = j, v p.1 * t p.2) < base d := by
  let I := l.toFinset.powerset
  let A := (I ×ˢ I).filter fun p => code w p.1 + code w p.2 = j
  have hcard : I.card = 2^l.length := by
    unfold I
    rw [Finset.card_powerset, List.toFinset_card_of_nodup hn]
  calc
    (∑ p ∈ A, v p.1 * t p.2) ≤ ∑ _p ∈ A, (2^b * 2^b : ℕ) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
      exact Nat.mul_le_mul (hv p.1 hx).le (ht p.2 hy).le
    _ = A.card * (2^b * 2^b) := by simp
    _ ≤ (I ×ˢ I).card * (2^b * 2^b) :=
      Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
    _ = (2:ℕ) ^ (l.length+l.length+(b+b)) := by
      rw [Finset.card_product, hcard, pow_add, pow_add, pow_add]
    _ < base d := Nat.pow_lt_pow_right (by decide : 1 < 2) hd

theorem product_lane (hn : l.Nodup) (hr : rankTest w (2^l.length) 1 l = true)
    (hd : l.length+l.length+(b+b) < d)
    (hv : ∀ X ∈ l.toFinset.powerset, v X < 2^b)
    (ht : ∀ Y ∈ l.toFinset.powerset, t Y < 2^b)
    (hs : S ⊆ l.toFinset) :
    lane d (pack d l.toFinset.powerset (code w) v *
        pack d l.toFinset.powerset (code w) t) (code w S) =
      ∑ X ∈ S.powerset, v X * t (S \ X) := by
  rw [pack_mul, lane_pack (pair_fit hn hd hv ht w)]
  symm
  refine Finset.sum_bij (fun X _ => (X, S \ X)) ?_ ?_ ?_ ?_
  · intro X hx
    have hi := mem_powerset.mp hx
    have hpc : code w X + code w (S \ X) = code w S := by
      rw [add_comm]
      exact Finset.sum_sdiff hi
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr (hi.trans hs),
      mem_powerset.mpr (Finset.sdiff_subset.trans hs)⟩, hpc⟩
  · intro X _ Y _ hi
    exact congrArg Prod.fst hi
  · rintro ⟨X,Y⟩ hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    obtain ⟨htx,hey⟩ := key_add hn hr (mem_powerset.mp hx) (mem_powerset.mp hy) hs he
    exact ⟨X, mem_powerset.mpr htx, Prod.ext rfl hey.symm⟩
  · intro X _
    rfl

private lemma rooted_sum (G : SimpleGraph (Fin n)) (r : Fin n)
    (v : Finset (Fin n) → ℕ) {S : Finset (Fin n)} (hr : r ∈ S) :
    (∑ X ∈ (S.erase r).powerset, v X * 2 ^ (inside G (S.erase r \ X)).edgeSet.ncard) =
    ∑ T ∈ subs S r, v (T.erase r) * 2 ^ (inside G (S \ T)).edgeSet.ncard := by
  have hno {X : Finset (Fin n)} (hx : X ∈ (S.erase r).powerset) : r ∉ X :=
    fun h => notMem_erase _ _ (mem_powerset.mp hx h)
  refine Finset.sum_bij (fun X _ => insert r X) ?_ ?_ ?_ ?_
  · intro X hx
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hr
      ((mem_powerset.mp hx).trans (erase_subset _ _))), mem_insert_self _ _⟩
  · intro X hx Y hy h
    have := congrArg (fun Z : Finset (Fin n) => Z.erase r) h
    simpa only [erase_insert (hno hx), erase_insert (hno hy)] using this
  · intro T hT
    obtain ⟨ht,hrt⟩ := mem_filter.mp hT
    exact ⟨T.erase r, mem_powerset.mpr (Finset.erase_subset_erase r (mem_powerset.mp ht)),
      insert_erase hrt⟩
  · intro X hx
    have he : S \ insert r X = S.erase r \ X := by
      ext i
      simp only [mem_sdiff, mem_erase, mem_insert]
      exact ⟨fun h => ⟨⟨fun he => h.2 (Or.inl he), h.1⟩, fun hm => h.2 (Or.inr hm)⟩,
        fun h => ⟨h.1.2, fun hh => hh.elim h.1.1 h.2⟩⟩
    rw [erase_insert (hno hx), he]

theorem count_from_convolution (G : SimpleGraph (Fin n)) (r : Fin n)
    (v : Finset (Fin n) → ℕ)
    (h : ∀ S ⊆ univ.erase r,
      (∑ X ∈ S.powerset, v X * 2 ^ (inside G (S \ X)).edgeSet.ncard) =
        2 ^ (inside G (insert r S)).edgeSet.ncard) :
    v (univ.erase r) = connectingCount G := by
  have hc : check r (fun S => (inside G S).edgeSet.ncard) (fun S => v (S.erase r)) := by
    intro S hs
    have hr : r ∈ S := (mem_filter.mp hs).2
    have hS : S ∈ subs S r := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hr⟩
    have hm := h (S.erase r) (Finset.erase_subset_erase r (Finset.subset_univ _))
    rw [rooted_sum G r v hr, insert_erase hr, ← Finset.add_sum_erase _ _ hS,
      show S \ S = ∅ by ext; simp, inside_empty, edgeSet_bot, Set.ncard_empty,
      pow_zero, mul_one] at hm
    exact (Nat.sub_eq_of_eq_add hm.symm).symm
  exact (valid (G := G) (fun _ => rfl) hc univ (mem_univ r)).trans (count_full G r)

#print axioms product_lane
#print axioms count_from_convolution

end OMA.S_half_connected_spanning_subgraphs.RootDP.Words
