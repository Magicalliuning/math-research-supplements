import Price
import Short
import LeftCounts

namespace Tri286.SortCost
open Finset Tri286.Parity Tri286.Short
open OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1

def advances (r : ℕ → ℕ) (N : ℕ) :=
  ∑ i ∈ rights r N, (i-r i-((rights r i).card+1))

lemma earlier_count (r : ℕ → ℕ) (N : ℕ) (j : Fin (rights r N).card) :
    (rights r ((rights r N).orderEmbOfFin rfl j)).card = j.val := by
  let x := (rights r N).orderEmbOfFin (k:=(rights r N).card) rfl
  have e : (Iio j).image x = rights r (x j) := by
    ext i
    constructor
    · intro hi
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      have hm : x t ∈ rights r N := orderEmbOfFin_mem _ _ _
      exact mem_filter.mpr ⟨mem_range.mpr (x.strictMono (mem_Iio.mp ht)),(mem_filter.mp hm).2⟩
    intro hi
    obtain ⟨hl,hr⟩ := mem_filter.mp hi
    have hn : x j ∈ rights r N := orderEmbOfFin_mem _ _ _
    have hin : i ∈ rights r N := mem_filter.mpr
      ⟨mem_range.mpr ((mem_range.mp hl).trans (mem_range.mp (mem_filter.mp hn).1)),hr⟩
    have him : i ∈ univ.image x := by
      rw [show univ.image x=rights r N from image_orderEmbOfFin_univ _ _]
      exact hin
    obtain ⟨t,_,rfl⟩ := mem_image.mp him
    exact mem_image.mpr ⟨t,mem_Iio.mpr (x.strictMono.lt_iff_lt.mp (mem_range.mp hl)),rfl⟩
  change (rights r (x j)).card = j.val
  rw [← e,card_image_of_injective _ x.injective,Fin.card_Iio]

variable {r : ℕ → ℕ} {v : ℕ}

theorem finite_price (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (N n : ℕ) :
    ∃ b ≤ n,
      (∑ i ∈ rights r N, (b-(2*r i-i)))+
      (∑ j ∈ range (rights r N).card, (n-b-2*(j+1))) ≤
        (∑ i ∈ rights r N, (n-i))+4*advances r N := by
  let x := (rights r N).orderEmbOfFin (k:=(rights r N).card) rfl
  let p (i : Fin (rights r N).card) := x i-r (x i)
  let y (i : Fin (rights r N).card) := 2*r (x i)-x i
  have right (i) : r (x i)<x i := (mem_filter.mp (show x i ∈ rights r N from orderEmbOfFin_mem _ _ _)).2
  have ip : Function.Injective p := by
    intro i j h
    have := right i
    have := right j
    apply x.injective
    exact projection_inj_Y r hr _ _ (Or.inl (by dsimp [p] at h;omega))
  obtain ⟨b,hb,cost⟩ := positive_price x p (fun i => r (x i)) y x.strictMono ip
    ((row_inj_Y r hr).comp x.injective) (fun i => Nat.sub_pos_of_lt (right i))
    (by intro i;have := right i;dsimp [p];omega)
    (by intro i;have := (hr (x i)).1;have := right i;dsimp [p,y];omega) n
  have sums (f : ℕ → ℕ) : (∑ i ∈ rights r N, f i) = ∑ j, f (x j) := by
    have eq : univ.image x=rights r N := image_orderEmbOfFin_univ _ _
    rw [← sum_image x.injective.injOn,eq]
  refine ⟨b,hb,?_⟩
  rw [advances,sums,sums,sums,← Fin.sum_univ_eq_sum_range (fun j => n-b-2*(j+1))]
  have e (j : Fin (rights r N).card) : (rights r (x j)).card=j.val := earlier_count r N j
  simp only [e]
  exact cost

lemma opposite_inj (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) :
    Function.Injective (fun i => 2*r i-i) := by
  intro i j h
  have := (hr i).1
  have := (hr j).1
  exact projection_inj_Y r hr i j (Or.inr (by dsimp at h;omega))

lemma enough_right (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (n N : ℕ)
    (hN : 2048*(6*n+v+1) ≤ N) : n ≤ (rights r N).card := by
  let g (i : ℕ) := 2*r i-i
  let S := (lefts r N).filter (fun i => g i < 2*n)
  have sub : range (2*n) ⊆ S.image g ∪ (rights r N).image g := by
    intro y hy
    obtain ⟨i,e⟩ := opposite_rows r hr y
    change g i=y at e
    subst y
    have hi : i<N := by
      have h := short_prefix r hr i (mem_range.mp hy)
      omega
    rcases le_or_gt i (r i) with l|p
    · exact mem_union_left _ (mem_image.mpr
        ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hi,l⟩,mem_range.mp hy⟩,rfl⟩)
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,p⟩,rfl⟩)
  have sc : S.card ≤ n := by
    have inj : Set.InjOn (fun i => r i-i) ↑S := by
      intro i hi j hj e
      have := (mem_filter.mp (mem_filter.mp hi).1).2
      have := (mem_filter.mp (mem_filter.mp hj).1).2
      exact projection_inj_Y r hr _ _ (Or.inl (by dsimp at e;omega))
    have st : S.image (fun i => r i-i) ⊆ range n := by
      intro d hd
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      have := (mem_filter.mp hi).2
      dsimp [g] at this
      exact mem_range.mpr (by omega)
    have := card_le_card st
    rwa [card_image_of_injOn inj,card_range] at this
  have c := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  rw [card_range] at c
  omega

end Tri286.SortCost
