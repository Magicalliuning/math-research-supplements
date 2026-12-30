import TableSearch

/-! Crossing a large set and the simultaneous supporting inequalities
that any common-sum table must satisfy. -/
noncomputable section
open Finset
namespace Wang.Grid

variable {d n m a : ℕ} {B : Finset (Site d)}

def Uses (a : ℕ) (B : Finset (Site d)) (n : ℕ) (s : Site d) :=
  ∃ (x : Fin (B.card+1) → Fin n → Site d) (c : Fin (B.card+1) → ℕ),
    (∀ j, (∀ i, x j i ∈ B) ∧ ∑ i, x j i = s) ∧
    2*(B.card+1)*a ≤ ∑ j, c j ∧
    ∀ b ∈ B, ∑ j, c j * copies (x j) b ≤ 2*(B.card+1)*n

lemma Table.uses (h : Table a B n) : ∃ s, Uses a B n s := by
  obtain ⟨s,x,c,he,hl,_,hc⟩ := h
  exact ⟨s,x,c,he,hl,hc⟩

variable {s : Site d}

theorem Uses.meet (h : Uses a B n s) (hn : 0 < n) (C : Finset (Site d)) (hc : C.card < a) :
    ∃ x : Fin n → Site d, (∀ i, x i ∈ B) ∧ (∑ i, x i = s) ∧ ∃ i, x i ∉ C := by
  obtain ⟨x,c,hx,hl,hc'⟩ := h
  let f : Site d → ℤ := fun b => if b ∈ C then 1 else 0
  have hf (b) : 0 ≤ f b := by unfold f; split <;> simp
  obtain ⟨j,hj⟩ := select_word (a := a) (Nat.succ_pos _) x c (fun j => (hx j).1) hl hc' f
    (fun b _ => hf b)
  refine ⟨x j,(hx j).1,(hx j).2,?_⟩
  by_contra! hall
  have he : ∑ i, f (x j i) = (n:ℤ) := by
    simp [f,hall]
  have hb : ∑ b ∈ B, f b ≤ (C.card:ℤ) := by
    have hEq : ∑ b ∈ B, f b = ∑ b ∈ B ∩ C, f b := by
      apply Eq.symm
      exact Finset.sum_subset (Finset.inter_subset_left) fun b hb hbc => by
        simp only [Finset.mem_inter,hb,true_and] at hbc
        simp [f,hbc]
    rw [hEq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun b _ _ => hf b)).trans (by simp [f])
  rw [he,mul_comm] at hj
  have hpos : 0 < (n:ℤ) := by positivity
  have hh := (le_of_mul_le_mul_left hj hpos).trans hb
  exact hc.not_ge (by exact_mod_cast hh)

/-- Any linear statistic with a lower bound on B and a higher value
off fewer than a letters gives an inequality at the same unknown sum. -/
theorem Uses.cut (h : Uses a B n s) (hn : 0 < n)
    (L : Site d →+ ℤ) (b u : ℤ) (hb : ∀ x ∈ B, b ≤ L x)
    (hc : (B.filter fun x => L x < u).card < a) :
    u - b ≤ L s - (n:ℤ)*b := by
  obtain ⟨x,hx,he,i,hi⟩ := h.meet hn _ hc
  have hu : u ≤ L (x i) := le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨hx i,h⟩)
  have hl := Finset.single_le_sum (s := Finset.univ) (f := fun j => L (x j)-b)
    (fun j _ => sub_nonneg.mpr (hb _ (hx j))) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib,← map_sum,he,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hl
  exact (sub_le_sub_right hu b).trans hl

/-- A finite nonnegative dependence between the normals would make
incompatible cuts impossible to satisfy at any common sum. -/
theorem no_table_of_cuts {ι : Type} [Fintype ι] (hn : 0 < n)
    (L : ι → Site d →+ ℤ) (b u : ι → ℤ) (hzero : ∀ z, ∑ i, L i z = 0)
    (hb : ∀ i, ∀ x ∈ B, b i ≤ L i x)
    (hc : ∀ i, (B.filter fun x => L i x < u i).card < a)
    (hp : 0 < ∑ i, (u i + ((n:ℤ)-1)*b i)) : ¬ Table a B n := by
  intro h
  obtain ⟨s,hs⟩ := h.uses
  have hh : ∑ i, (u i + ((n:ℤ)-1)*b i) ≤ ∑ i, L i s := by
    apply Finset.sum_le_sum
    intro i _
    linarith only [hs.cut hn (L i) (b i) (u i) (hb i) (hc i)]
  rw [hzero] at hh
  exact hp.not_ge hh

end Wang.Grid
