import FinitePrice
import Bootstrap

/-! A finite right-side price controls left input moments. -/
namespace Tri286.SortCost
open Finset Tri286.Parity Tri286.Short
open OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open scoped Classical

def weight (r : ℕ → ℕ) (n : ℕ) := 2*(∑ i ∈ lefts r n, (n-i))
def opposite (r : ℕ → ℕ) (n : ℕ) := 2*(∑ i ∈ lefts r n, (n-(2*r i-i)))

lemma partition_mass (r f : ℕ → ℕ) (hf : Function.Bijective f)
    (half : ∀ i, i ≤ r i → i ≤ f i)
    (n N : ℕ) (hn : n ≤ N) (all : ∀ i, f i < n → i < N) :
    2*(∑ i ∈ rights r N, (n-f i)) + 2*(∑ i ∈ lefts r n, (n-f i)) = n*n+n := by
  have s : range n ⊆ (range N).image f := by
    intro x h
    obtain ⟨i,rfl⟩ := hf.2 x
    exact mem_image.mpr ⟨i,mem_range.mpr (all i (mem_range.mp h)),rfl⟩
  have e : (∑ i ∈ range n, (n-i)) = ∑ i ∈ range N, (n-f i) := by
    rw [← sum_image (f:=fun j => n-j) hf.1.injOn]
    exact sum_subset s (by intro i _ hi; simp at hi; omega)
  have h : (∑ i ∈ lefts r n, (n-f i)) = ∑ i ∈ lefts r N, (n-f i) := by
    apply sum_subset (filter_subset_filter _ (range_mono hn))
    intro i hi him
    have hh := (mem_filter.mp hi).2
    have h₁ := half i hh
    have h₂ : n ≤ i := le_of_not_gt fun ht => him (mem_filter.mpr ⟨mem_range.mpr ht,hh⟩)
    omega
  have eq : range N \ lefts r N=rights r N := by ext; simp [lefts,rights];omega
  rw [h,← mul_add,← eq,sum_sdiff (show lefts r N ⊆ range N from filter_subset _ _),← e]
  exact weight_full_Y n

lemma half_mass (n a N : ℕ) (ha : a≤n) (hn : n≤N) :
    (n-a)*(n-a) ≤ 4*(∑ j ∈ range N, (n-a-2*(j+1))) + 2*(n-a) := by
  let m := n-a
  let d := m/2
  have sub : range d ⊆ range N := range_mono (by dsimp [d,m]; omega)
  have lo : (∑ _ ∈ range d, m) ≤
      ∑ j ∈ range d, ((n-a-2*(j+1))+2*(j+1)) := by
    apply sum_le_sum
    intro j _
    dsimp [m]
    omega
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,← mul_sum,sum_add_distrib,
    sum_const,card_range,smul_eq_mul,mul_one] at lo
  have up := sum_le_sum_of_subset (f:=fun j => n-a-2*(j+1)) sub
  change m*m ≤ _ + 2*m
  rcases (show m=2*d ∨ m=2*d+1 by dsimp [d];omega) with h|h <;>
    rw [h] at lo ⊢ <;> linarith only [up,lo,twice_tri_Q d]

lemma other_bound {v : ℕ} (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (b d : ℕ) : opposite r (b+2*d) ≤ weight r b + 2*(d*d+d) := by
  let S := lefts r (b+2*d)
  let f (i : ℕ) := r i-i
  have hi : Set.InjOn f ↑S := by
    intro i he j hj eq
    have := (mem_filter.mp he).2
    have := (mem_filter.mp hj).2
    exact projection_inj_Y r hr i j (Or.inl (by dsimp [f] at eq;omega))
  have h := weight_cap_Y (S.image f) d
  rw [sum_image hi] at h
  have eq : (∑ i ∈ lefts r b, (b-i)) = ∑ i ∈ S, (b-i) := by
    apply sum_subset (filter_subset_filter _ (range_mono (by omega)))
    intro i h₁ h₂
    have : b ≤ i := le_of_not_gt fun e =>
      h₂ (mem_filter.mpr ⟨mem_range.mpr e,(mem_filter.mp h₁).2⟩)
    omega
  have cost : (∑ i ∈ S, (b+2*d-(2*r i-i))) ≤ ∑ i ∈ S, ((b-i)+2*(d-f i)) := by
    apply sum_le_sum
    intro i he
    have := (mem_filter.mp he).2
    dsimp [f]
    omega
  rw [sum_add_distrib,← mul_sum,← eq] at cost
  dsimp [opposite,weight]
  dsimp only [S] at cost h eq
  omega

lemma comparison {v : ℕ} (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (n N : ℕ) (hN : 2048*(6*n+v+1) ≤ N) :
    ∃ a ≤ n, 2*weight r n + 2*(a*a+a)+(n-a)*(n-a) ≤
      2*(n*n+n)+2*opposite r a+2*(n-a)+16*advances r N := by
  obtain ⟨a,ha,h⟩ := finite_price hr N n
  have hn : n≤N := by omega
  have h1 := partition_mass r id Function.bijective_id (fun _ _ => le_rfl) n N hn
    (fun i hi => hi.trans_le hn)
  have h2 := partition_mass r (fun i => 2*r i-i) ⟨opposite_inj hr,opposite_rows r hr⟩
    (fun i hi => by omega) a N (by omega) (by
      intro i hi
      have := short_prefix r hr i hi
      omega)
  have h3 := half_mass n a _ ha (enough_right hr n N hN)
  refine ⟨a,ha,?_⟩
  dsimp [weight,opposite]
  simp only [id] at h1
  linarith only [h,h1,h2,h3]

end Tri286.SortCost
