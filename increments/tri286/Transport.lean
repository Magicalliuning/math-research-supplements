import PeriodMean

/-! Bounds for the cost of transporting a weighted count from a far
endpoint to its near endpoint. The signs of the weights are arbitrary.
The same weight must be read on both ends of each selected interval. -/
namespace Tri286.Transport
open Finset Tri286.Offset OMA.R_oeis_a286297_R1_H2_R1
open scoped Classical

def tally (f : ℕ → ℕ) (w : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ range n, (f i:ℤ)*w i

lemma small_strip (S : Finset ℕ) (g : ℕ → ℕ) (inj : Set.InjOn g ↑S)
    (h : ℕ) (u : ℕ → ℤ) (b : ∀ i ∈ S, u i ≤ h-(g i:ℤ)) :
    2*(∑ i ∈ S, u i) ≤ (h:ℤ)*h+h := by
  have e := weight_cap_Y (S.image g) h
  rw [sum_image inj] at e
  have ee : 2*(∑ i ∈ S, ((h-g i:ℕ):ℤ)) ≤ (h:ℤ)*h+h := by exact_mod_cast e
  apply le_trans _ ee
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro i hi
  have := b i hi
  omega

lemma shift_cost (S F : Finset ℕ) (a h : ℕ) (w : ℕ → ℤ) (hw : ∀ i, |w i| ≤ (h:ℤ))
    (lo : ∀ x ∈ F, x<a) (hi : ∀ x ∈ S, x<a → x ∈ F) :
    (∑ x ∈ S, ((a:ℤ)-x+w x)) ≤ (∑ x ∈ F, ((a:ℤ)-x+w x)) + (h:ℤ)*h+h := by
  let u (x : ℕ) := (a:ℤ)-x+w x
  have hh (x : ℕ) (hx : x ∈ S \ F) : a≤x :=
    le_of_not_gt (fun v => (mem_sdiff.mp hx).2 (hi x (mem_sdiff.mp hx).1 v))
  have left := small_strip (S \ F) (fun i => i-a)
    (by intro x hx y hy e;have := hh x hx;have := hh y hy;dsimp at e;omega) h u
    (by intro i e;have := hh i e;have := abs_le.mp (hw i);dsimp [u];omega)
  have ll (x : ℕ) (hx : x ∈ F \ S) : x<a := lo x (mem_sdiff.mp hx).1
  have right := small_strip (F \ S) (fun i => a-i)
    (by intro x hx y hy e;have := ll x hx;have := ll y hy;dsimp at e;omega) h (fun i => -u i)
    (by intro i e;have := ll i e;have := abs_le.mp (hw i);dsimp [u];omega)
  rw [sum_neg_distrib] at right
  have e := sum_sdiff (f:=u) (show S ∩ F ⊆ S from inter_subset_left)
  have v := sum_sdiff (f:=u) (show S ∩ F ⊆ F from inter_subset_right)
  rw [show S \ (S ∩ F)=S \ F by ext i;simp] at e
  rw [show F \ (S ∩ F)=F \ S by ext i;simp] at v
  change (∑ x ∈ S, u x) ≤ (∑ x ∈ F, u x) + (h:ℤ)*h+h
  omega

lemma on_support (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (w : ℕ → ℤ) (n : ℕ) :
    cone f n + tally f w n =
      ∑ i ∈ (range n).filter (fun i => f i=1), ((n:ℤ)-i+w i) := by
  rw [cone,tally,← sum_add_distrib,sum_filter]
  apply sum_congr rfl
  intro i hi
  rw [Nat.cast_sub (mem_range.mp hi).le]
  rcases show f i=0 ∨ f i=1 by have := hf i;omega with e|e <;> simp [e]

lemma transport (f g : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (hg : ∀ i, g i ≤ 1)
    (x D : ℕ → ℕ) (ix : Function.Injective x) (iD : Set.InjOn D {i | g i=1})
    (rel : ∀ i, g i=1 → f (x i)=1 ∧ x i+2*D i=i)
    (a d h : ℕ) (w : ℕ → ℤ) (bw : ∀ i, |w i| ≤ (h:ℤ))
    (same : ∀ i, g i=1 → w i=w (x i)) :
    cone g (a+2*d)+tally g w (a+2*d) ≤
      cone f a+tally f w a + (d:ℤ)*d+d + (h:ℤ)*h+h := by
  let S := (range (a+2*d)).filter (fun i => g i=1)
  let F := (range a).filter (fun i => f i=1)
  have mem (i : ℕ) (hi : i ∈ S) : g i=1 := (mem_filter.mp hi).2
  have p := shift_cost (S.image x) F a h w bw (fun _ hi => mem_range.mp (mem_filter.mp hi).1)
    (by
      intro y hy l
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_range.mpr l,(rel i (mem i hi)).1⟩)
  rw [sum_image ix.injOn] at p
  have q := small_strip S D (iD.mono (fun i hi => mem i hi)) d
    (fun i => (d:ℤ)-D i) (fun _ _ => le_rfl)
  have eq : (∑ i ∈ S, (((a+2*d:ℕ):ℤ)-i+w i)) =
      (∑ i ∈ S, ((a:ℤ)-x i+w (x i))) + 2*(∑ i ∈ S, ((d:ℤ)-D i)) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := (rel i (mem i hi)).2
    rw [same i (mem i hi)]
    omega
  rw [on_support _ hg,on_support _ hf,eq]
  dsimp only [F] at p
  omega

end Tri286.Transport
