import EdgeBundle
import PartitionColors
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod

/-! Attach an independent set to an arbitrary simple core, with one
neighborhood per new vertex. Separate all monochrome edges exactly. -/
namespace OMA.S_half_connected_spanning_subgraphs.Stars
open SimpleGraph Join Bundle Finset Colors
open scoped Classical
variable {n k q : ℕ}

abbrev Fans (n k : ℕ) := Fin k → Finset (Fin n)
abbrev Arm (n k : ℕ) := Σ _ : Fin k, Fin n

def old (n k : ℕ) : Fin n ↪ Fin (n+k) :=
  ⟨Fin.castAdd k, fun _ _ h => Fin.ext (congrArg (@Fin.val (n+k)) h)⟩
def tip (n k : ℕ) : Fin k ↪ Fin (n+k) :=
  ⟨Fin.natAdd n, fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (n+k)) h))⟩

lemma apart (i : Fin n) (j : Fin k) : old n k i ≠ tip n k j := by
  intro h
  have he : i.val = n+j.val := congrArg Fin.val h
  omega

def base (z : Arm n k) := old n k z.2
def apex (z : Arm n k) := tip n k z.1

def attach (G : SimpleGraph (Fin n)) (S : Fans n k) : SimpleGraph (Fin (n+k)) :=
  G.map (old n k) ⊔ links base apex (univ.sigma S)

theorem fresh (G : SimpleGraph (Fin n)) :
    Fresh (G.map (old n k)) (@base n k) apex where
  distinct z := apart _ _
  separate := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h g
    have hx : x=y := (old n k).injective h
    have hi : i=j := (tip n k).injective g
    subst y j
    rfl
  noFlip _ _ h := (apart _ _ h).elim
  absent := by
    intro z h
    obtain ⟨x,y,_,_,he⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
    exact apart _ _ he

theorem total (G : SimpleGraph (Fin n)) (S : Fans n k) :
    2^(attach G S).edgeSet.ncard = 2^G.edgeSet.ncard * ∏ i, (2:ℕ)^(S i).card := by
  unfold attach
  rw [bundle_total (fresh G),edgeSet_map,Set.ncard_image_of_injective _ (old n k).sym2Map.injective,
    card_sigma,Finset.prod_pow_eq_pow_sum,mul_comm]

def restrictFans (S : Fans n k) (c : Fin n → Fin q) (d : Fin k → Fin q) : Fans n k :=
  fun i => (S i).filter (fun x => c x = d i)

theorem mono (G : SimpleGraph (Fin n)) (S : Fans n k) (u : Fin (n+k) → Fin q) :
    samePart (attach G S) (Setoid.ker u) =
      attach (samePart G (Setoid.ker (u ∘ old n k)))
        (restrictFans S (u ∘ old n k) (u ∘ tip n k)) := by
  ext x y
  constructor
  · rintro ⟨he,hu⟩
    change u x = u y at hu
    rcases he with he|he
    · obtain ⟨i,j,e,rfl,rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp he
      exact Or.inl ((SimpleGraph.map_adj _ _ _ _).mpr ⟨i,j,⟨e,hu⟩,rfl,rfl⟩)
    obtain ⟨z,hz,h|h⟩ := at_link he
    · rw [h.1,h.2] at hu ⊢
      exact Or.inr (present (mem_sigma.mpr ⟨mem_univ z.1,
        mem_filter.mpr ⟨(mem_sigma.mp hz).2,hu⟩⟩) (apart _ _))
    rw [h.1,h.2] at hu ⊢
    exact Or.inr (present (mem_sigma.mpr ⟨mem_univ z.1,
      mem_filter.mpr ⟨(mem_sigma.mp hz).2,hu.symm⟩⟩) (apart _ _)).symm
  · rintro (he|he)
    · obtain ⟨i,j,e,rfl,rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp he
      exact ⟨Or.inl (SimpleGraph.map_adj_apply.mpr e.1),e.2⟩
    obtain ⟨z,hz,h⟩ := at_link he
    have h0 := mem_filter.mp (mem_sigma.mp hz).2
    have hb : (links base apex (univ.sigma S)).Adj (base z) (apex z) :=
      present (mem_sigma.mpr ⟨mem_univ _,h0.1⟩) (apart _ _)
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨Or.inr hb,h0.2⟩
    exact ⟨Or.inr hb.symm,h0.2.symm⟩

def splitColors (n k q : ℕ) : (Fin (n+k) → Fin q) ≃ (Fin n → Fin q) × (Fin k → Fin q) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem colored (G : SimpleGraph (Fin n)) (S : Fans n k) (q : ℕ) :
    (∑ u : Fin (n+k) → Fin q, (2:ℕ)^internal (attach G S) (Setoid.ker u)) =
      ∑ c : Fin n → Fin q, 2^internal G (Setoid.ker c) *
        ∏ i, ∑ b : Fin q, 2^((S i).filter (fun v => c v = b)).card := by
  let f := fun z : (Fin n → Fin q) × (Fin k → Fin q) =>
    2^internal G (Setoid.ker z.1) * ∏ i, (2:ℕ)^(restrictFans S z.1 z.2 i).card
  calc
    _ = ∑ u : Fin (n+k) → Fin q, f (splitColors n k q u) := by
      apply sum_congr rfl
      intro u _
      unfold internal
      rw [mono,total]
      rfl
    _ = ∑ z, f z := Equiv.sum_comp (splitColors n k q) f
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro c _
      rw [Fintype.prod_sum,mul_sum]
      rfl

#print axioms total
#print axioms mono
#print axioms colored
end OMA.S_half_connected_spanning_subgraphs.Stars
