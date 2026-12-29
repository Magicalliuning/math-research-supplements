import SegreBase
import BaseZ2
open MvPolynomial
namespace Wave.Segre
noncomputable section
def constraint (a : Vec) : Big := ∑ p, C (a p) * X p
def equations (v : Fin 4 → Vec) : Finset R := by
  classical
  exact Finset.univ.image (fun i => φ (constraint (v i)))
def systemI (v : Fin 4 → Vec) := Ideal.span (↑(equations v) : Set R)
theorem generators (v : Fin 4 → Vec) (i : Fin 4) :
    φ (constraint (v i)) ∈ systemI v := by
  apply Ideal.subset_span
  simp [equations]
theorem origin (v : Fin 4 → Vec) : systemI v ≤ chain 5 := by
  classical
  rw [systemI,Ideal.span_le]
  intro z hz
  rcases Finset.mem_image.mp (show z ∈ Finset.univ.image (fun i => φ (constraint (v i))) from hz)
    with ⟨i,_,rfl⟩
  rw [SetLike.mem_coe,in_chain]
  simp only [constraint,map_sum,map_mul,param,aeval_X,eraseAt]
  apply Finset.sum_eq_zero
  intro p _
  have he : order (.inl p.1) < 5 := (by decide : ∀ a : I3, order (.inl a) < 5) p.1
  simp [he]
theorem dim_loss (v : Fin 4 → Vec) : chain 5 ∉ (systemI v).minimalPrimes := by
  intro h
  have a := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s:=equations v) h
  have c : (equations v).card ≤ 4 := by
    classical
    unfold equations
    exact Finset.card_image_le.trans (by simp)
  have b := vertex_height.trans a
  have d : 5 ≤ (equations v).card := by exact_mod_cast b
  omega
theorem segre (v : Fin 4 → Vec) :
    ∃ x y : I3 → ℂ, Zeta2.tensorCol x y ≠ 0 ∧
      ∀ i, v i ⬝ᵥ Zeta2.tensorCol x y = 0 := by
  classical
  by_contra hs
  apply dim_loss v
  refine ⟨⟨chain_prime _,origin v⟩,?_⟩
  rintro I ⟨hp,hi⟩ _
  intro a ha
  obtain ⟨p,rfl⟩ := param.rangeRestrict_surjective a
  change φ p ∈ I
  rw [← Ideal.mem_comap]
  let J := Ideal.comap φ I
  have hJ : J.IsPrime := Ideal.comap_isPrime _ _
  change p ∈ J
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=ℂ) J,mem_vanishingIdeal_iff]
  intro z hz
  by_cases he : z = 0
  · subst z
    exact at_zero ha
  obtain ⟨x,y,hxy⟩ := rank_one_prod hz he
  change z = Zeta2.tensorCol x y at hxy
  exfalso
  apply hs
  rw [hxy] at he
  refine ⟨x,y,he,fun i => ?_⟩
  have hb := (mem_zeroLocus_iff.mp hz) (constraint (v i))
    (Ideal.mem_comap.mpr (hi (generators v i)))
  rw [hxy] at hb
  simpa [constraint,dotProduct] using hb
end
end Wave.Segre
#print axioms Wave.Segre.segre

