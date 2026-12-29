import SortCost
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A bound for every finite positive-column list. Nonmonotone opposite
labels are handled by first sorting the original rows. No displacement
bound is assumed. Only advances, not delays, enter the right side. -/
namespace Tri286.SortCost
open Finset
variable {N : ℕ}

lemma monotone_split (b : Fin N → ℕ) (hb : Monotone b) (n : ℕ) :
    ∃ a ≤ n, ∀ i : Fin N,
      (a-b i)+(n-a-2*(i.val+1)) = n-(b i+2*(i.val+1)) := by
  let q (i : Fin N) := n-2*(i.val+1)
  let g (i : Fin N) := min (b i) (q i)
  let a := univ.sup g
  have ha : a ≤ n := by
    apply Finset.sup_le
    intro i _
    exact (min_le_right _ _).trans (Nat.sub_le _ _)
  refine ⟨a,ha,fun i => ?_⟩
  have low : min (b i) (q i) ≤ a := le_sup (f:=g) (mem_univ i)
  have high : a ≤ max (b i) (q i) := by
    apply Finset.sup_le
    intro j _
    rcases le_total j i with h|h
    · exact (min_le_left _ _).trans ((hb h).trans (le_max_left _ _))
    have he := Fin.le_def.mp h
    exact (min_le_right _ _).trans ((show q j ≤ q i by dsimp [q];omega).trans (le_max_right _ _))
  dsimp [q] at low high
  omega

lemma balance (q w : Fin N → ℕ) (h : (∑ i, w i) ≤ ∑ i, q i) :
    (∑ i, (w i-q i)) ≤ ∑ i, (q i-w i) := by
  have e : (∑ i, ((w i-q i)+q i)) = ∑ i, ((q i-w i)+w i) := by
    apply sum_congr rfl
    intro i _
    omega
  rw [sum_add_distrib,sum_add_distrib] at e
  omega

lemma advance_controls (x p r w : Fin N → ℕ) (hx : StrictMono x)
    (hp : Function.Injective p) (hr : Function.Injective r)
    (hw : StrictMono w) (im : univ.image w=univ.image r)
    (sw : (∑ i, w i)=∑ i, r i)
    (pos : ∀ i, 0<p i) (e : ∀ i, x i = r i + p i) :
    let q := fun i : Fin N => x i-(i.val+1)
    (∑ i, (q i-w i)) ≤ (∑ i, (p i-(i.val+1))) ∧
    (∑ i, (w i-q i)) ≤ (∑ i, (p i-(i.val+1))) := by
  intro q
  have hx' (i : Fin N) : i.val+1 ≤ x i :=
    offset x hx (fun i => by have := e i;have := pos i;omega) i
  have hq : Monotone q := by
    intro i j h
    have := gaps x hx i j h
    dsimp [q]
    omega
  have cost := sort_cost r w q im hr hw hq
  have eq (i : Fin N) : q i-r i=p i-(i.val+1) := by
    have := e i
    dsimp [q]
    omega
  simp_rw [eq] at cost
  refine ⟨cost,le_trans (balance q w ?_) cost⟩
  obtain ⟨u,hu,himg,hs⟩ := ordered p hp
  have hpos (i : Fin N) : 0 < u i := by
    have hi : u i ∈ univ.image p := himg ▸ mem_image_of_mem u (mem_univ i)
    obtain ⟨j,_,hj⟩ := mem_image.mp hi
    exact hj ▸ pos j
  have bound := sum_le_sum (s:=univ) (fun i _ => offset u hu hpos i)
  rw [hs] at bound
  have same : (∑ i, (q i+(i.val+1))) = ∑ i, (r i+p i) := by
    apply sum_congr rfl
    intro i _
    have := e i
    have := hx' i
    dsimp [q]
    omega
  simp only [sum_add_distrib] at same bound
  omega

theorem positive_price (x p r y : Fin N → ℕ) (hx : StrictMono x)
    (hp : Function.Injective p) (hr : Function.Injective r)
    (pos : ∀ i, 0<p i) (e : ∀ i, x i=r i+p i) (e' : ∀ i, r i=y i+p i)
    (n : ℕ) : ∃ a ≤ n,
    (∑ i, (a-y i)) + (∑ i : Fin N, (n-a-2*(i.val+1))) ≤
      (∑ i, (n-x i)) + 4*(∑ i, (p i-(i.val+1))) := by
  obtain ⟨w,hw,im,sw⟩ := ordered r hr
  let b (i : Fin N) := w i-(i.val+1)
  have hb : Monotone b := by
    intro i j h
    have := gaps w hw i j h
    dsimp [b]
    omega
  have hw' (i : Fin N) : i.val+1 ≤ w i := by
    apply offset w hw _ i
    intro j
    have hj : w j ∈ univ.image r := im ▸ mem_image_of_mem w (mem_univ j)
    obtain ⟨k,_,he⟩ := mem_image.mp hj
    have := pos k
    have := e' k
    omega
  obtain ⟨a,ha,bend⟩ := monotone_split b hb n
  refine ⟨a,ha,?_⟩
  let q (i : Fin N) := x i-(i.val+1)
  have hc (i : Fin N) (_ : i ∈ univ) :
      (a-y i)+(n-a-2*(i.val+1)) ≤
        (n-x i)+(q i-w i)+(w i-q i)+2*(p i-(i.val+1)) := by
    have := bend i
    have := e i
    have := e' i
    have := hw' i
    dsimp [q,b] at *
    omega
  have h := sum_le_sum hc
  simp only [sum_add_distrib,← mul_sum] at h
  obtain ⟨h₁,h₂⟩ := advance_controls x p r w hx hp hr hw im sw pos e
  dsimp only [q] at h
  dsimp only at h₁ h₂
  omega

end Tri286.SortCost
