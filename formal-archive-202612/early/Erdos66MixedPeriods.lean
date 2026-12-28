import Mathlib

/-! Finite counts for the transition between periods `q` and `q + 1`. -/

namespace Erdos66MixedPeriods

open Finset

/-- Replace a chosen coarse digit by an entire interval of `w` fine digits. -/
def thick (C : Finset ℕ) (w : ℕ) : Finset ℕ :=
  (C ×ˢ range w).image fun z ↦ z.2 + w * z.1

private theorem pack {d w u v : ℕ} (hu : u < d) (hv : v < w) :
    v + w * u < w * d := by
  calc v + w * u < w + w * u := Nat.add_lt_add_right hv _
       _ = w * (u+1) := by ring
       _ ≤ w * d := Nat.mul_le_mul_left _ hu

/-- Each chosen tile has at least `w-K` surviving positions in each of `K`
periods, when intersecting a mask with its copy read modulo the next integer. -/
theorem overlap_successors (C : Finset ℕ) {d w K : ℕ} (hd : 0 < d) (hw : 0 < w)
    (hK : K ≤ w) (hC : ∀ u ∈ C, u < d) :
    K * (C.card * (w-K)) ≤ ((range (K*(w*d))).filter fun x ↦
      x % (w*d) ∈ thick C w ∧ x % (w*d+1) ∈ thick C w).card := by
  classical
  let q := w*d
  have hq : 0 < q := Nat.mul_pos hw hd
  let source := range K ×ˢ (C ×ˢ range (w-K))
  let code (z : ℕ × ℕ × ℕ) := ((z.2.2+K) + w*z.2.1) + q*z.1
  have decode (z : ℕ × ℕ × ℕ) (hz : z ∈ source) :
      code z / q = z.1 ∧ code z % q / w = z.2.1 ∧ code z % q % w = z.2.2+K := by
    obtain ⟨hi, hu, hv⟩ : z.1 < K ∧ z.2.1 ∈ C ∧ z.2.2 < w-K := by simpa [source] using hz
    have hv' : z.2.2 + K < w := by omega
    have ha := pack (hC _ hu) hv'
    simp [code, q, Nat.add_mul_div_left, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt ha,
      Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt hv', Nat.mod_eq_of_lt hv', hw, hd]
  have bound : source.card ≤ ((range (K*q)).filter fun x ↦
      x % q ∈ thick C w ∧ x % (q+1) ∈ thick C w).card := by
    apply Finset.card_le_card_of_injOn code
    · intro z hz
      obtain ⟨hi, hu, hv⟩ : z.1 < K ∧ z.2.1 ∈ C ∧ z.2.2 < w-K := by simpa [source] using hz
      have hv' : z.2.2+K < w := by omega
      have hb : z.2.2+K-z.1 < w := by omega
      have ha : z.2.2+K+w*z.2.1 < q := pack (hC _ hu) hv'
      have hc : z.2.2+K-z.1+w*z.2.1 < q+1 := Nat.lt_succ_of_lt (pack (hC _ hu) hb)
      have shift : code z = (z.2.2+K-z.1+w*z.2.1)+(q+1)*z.1 := by
        dsimp [code]
        rw [Nat.add_mul, one_mul]
        omega
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by simpa [code, Nat.mul_comm K q] using pack hi ha), ?_, ?_⟩
      · apply mem_image.mpr
        exact ⟨(z.2.1,z.2.2+K), mem_product.mpr ⟨hu,mem_range.mpr hv'⟩,
          by simp [code, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]⟩
      · apply mem_image.mpr
        exact ⟨(z.2.1,z.2.2+K-z.1), mem_product.mpr ⟨hu,mem_range.mpr hb⟩,
          by rw [shift, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]⟩
    · intro a ha b hb eq
      obtain ⟨ia,ua,va⟩ := decode a ha
      obtain ⟨ib,ub,vb⟩ := decode b hb
      rw [eq] at ia ua va
      exact Prod.ext (ia.symm.trans ib) (Prod.ext (ua.symm.trans ub) (by omega))
  simpa [source,q] using bound

/-- Incrementing an integer target moves one unit of interpolation weight. -/
theorem tile_increment {a b w t U : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haU : a ≤ U) (hbU : b ≤ U) :
    |((t+2)*a+(w-2-t)*b)-((t+1)*a+(w-1-t)*b)| ≤ U := by
  rw [show ((t+2)*a+(w-2-t)*b)-((t+1)*a+(w-1-t)*b)=a-b by ring]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The exact contribution of one pair of prescribed residues in a full joint period. -/
theorem crt_fiber (a b : ℕ) {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) :
    ((range (q.lcm r)).filter fun x ↦ x ≡ a [MOD q] ∧ x ≡ b [MOD r]).card =
      if a ≡ b [MOD q.gcd r] then 1 else 0 := by
  by_cases h : a ≡ b [MOD q.gcd r]
  · let z := Nat.chineseRemainder' h
    have hz : z.val < q.lcm r := Nat.chineseRemainder'_lt_lcm h hq hr
    rw [if_pos h]
    have e : ((range (q.lcm r)).filter fun x ↦ x ≡ a [MOD q] ∧ x ≡ b [MOD r]) = {z.val} := by
      ext x
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hx,ha,hb⟩
        exact (Nat.mod_lcm (ha.trans z.property.1.symm) (hb.trans z.property.2.symm)).eq_of_lt_of_lt hx hz
      · rintro rfl
        exact ⟨hz,z.property⟩
    simp [e]
  · rw [if_neg h, card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hx
    exact h ((ha.of_dvd (Nat.gcd_dvd_left q r)).symm.trans (hb.of_dvd (Nat.gcd_dvd_right q r)))

/-- Sum over actual first-coordinate addresses. Uniformity after mapping the first
mask into the second group controls an arbitrary collection of whole first periods. -/
theorem full_blocks {r : ℕ} [NeZero r] (q : ℕ) (S C : Finset ℕ) (D : Finset (ZMod r))
    (n : ZMod r) (lower upper : ℕ)
    (flat : ∀ t : ZMod r, lower ≤ (C.filter fun (a : ℕ) ↦ t-(a : ZMod r) ∈ D).card ∧
      (C.filter fun (a : ℕ) ↦ t-(a : ZMod r) ∈ D).card ≤ upper) :
    let hits := ((S ×ˢ C).filter fun z ↦ n - ((q : ZMod r)*z.1 + z.2) ∈ D).card
    S.card * lower ≤ hits ∧ hits ≤ S.card * upper := by
  classical
  dsimp only
  have e : ((S ×ˢ C).filter fun z ↦ n - ((q : ZMod r)*z.1 + z.2) ∈ D).card =
      ∑ i ∈ S, (C.filter fun (a : ℕ) ↦ n - (q : ZMod r)*i - (a : ZMod r) ∈ D).card := by
    simp only [Finset.card_filter, Finset.sum_product, sub_add_eq_sub_sub]
  rw [e]
  constructor
  · simpa using Finset.sum_le_sum (s := S) (fun i _ ↦ (flat (n-(q : ZMod r)*i)).1)
  · simpa using Finset.sum_le_sum (s := S) (fun i _ ↦ (flat (n-(q : ZMod r)*i)).2)

end Erdos66MixedPeriods

#print axioms Erdos66MixedPeriods.overlap_successors
#print axioms Erdos66MixedPeriods.tile_increment

#print axioms Erdos66MixedPeriods.crt_fiber
#print axioms Erdos66MixedPeriods.full_blocks
