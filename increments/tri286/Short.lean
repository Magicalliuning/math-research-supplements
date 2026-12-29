import Parity

/-!
An explicit deadline for a mark in terms of its opposite label.
The block decomposition adapts the diagonal packing proof by
simondev-yt-bot and LRC07 (A286297.R2 and R1.H2.R1, Apache-2.0)
to finitely many exceptional rows, as suggested by root note 2809088.
-/
namespace Tri286.Short
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

def rows (r : ℕ → ℕ) (n : ℕ) := (range (2*n)).filter (fun i => r i<n)

lemma sum_excess (f : ℕ → ℕ) (hf : Function.Injective f) (S : Finset ℕ) (n : ℕ) :
    2*(∑ i ∈ S, (f i-n))+2*n*S.card ≤ 2*(∑ i ∈ S, f i)+n*n+n := by
  have h := weight_cap_Y (S.image f) n
  rw [sum_image hf.injOn] at h
  have e : (∑ i ∈ S, ((f i-n)+n)) = ∑ i ∈ S, (f i+(n-f i)) := by
    apply sum_congr rfl
    intro i _
    omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm S.card,sum_add_distrib] at e
  rw [mul_assoc]
  omega

lemma spare (r g : ℕ → ℕ) (ri : Function.Injective r) (gi : Function.Injective g)
    (rel : ∀ i, i+g i=2*r i) (n B : ℕ) (h : n ≤ (rows r n).card+B) :
    (∑ i ∈ rows r n, ((i-n)+(g i-n))) ≤ 2*B*n := by
  let S := rows r n
  have sub : S.image r ⊆ range n := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (mem_filter.mp hi).2
  have low := sum_le_sum_of_subset (f:=fun x : ℕ => x) sub
  rw [sum_image ri.injOn] at low
  have a := sum_excess id Function.injective_id S n
  have b := sum_excess g gi S n
  have e : (∑ i ∈ S, i)+(∑ i ∈ S, g i) = 2*(∑ i ∈ S, r i) := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl (fun i _ => rel i)
  simp only [id] at a
  rw [sum_add_distrib]
  change n ≤ S.card+B at h
  change _ ≤ 2*B*n
  linarith only [a,b,e,low,twice_tri_Q n,Nat.mul_le_mul_left n h]

lemma deadline (r g : ℕ → ℕ) (ri : Function.Injective r) (gi : Function.Injective g)
    (rel : ∀ i, i+g i=2*r i) (ci : Function.Injective (fun i : ℕ => (i:ℤ)-r i))
    (T B : ℕ) (h : ∀ n ≤ T, n ≤ (rows r n).card+B) : T < 1024*(B+1) := by
  by_contra! hn
  let L := 64*(B+1)
  have hL : 0 < L := by omega
  let c (i : ℕ) := (i:ℤ)-r i
  let inside (i : ℕ) : Prop := -(2*(L:ℤ)) < c i ∧ c i < 2*(L:ℤ)
  let S := rows r (16*L)
  let good := S.filter inside
  let bad := S.filter (fun i => ¬ inside i)
  let block (k : ℕ) := S.filter (fun i => ¬ inside i ∧ k*L ≤ r i ∧ r i < (k+1)*L)
  have hblock (k : ℕ) (hk : k ∈ range 16) : (block k).card ≤ 32*B := by
    let n := (k+1)*L
    have hk' : k+1≤16 := mem_range.mp hk
    have hn' : n≤T := (Nat.mul_le_mul_right L hk').trans (by dsimp [L]; omega)
    have sub : block k ⊆ rows r n := by
      intro i hi
      have him : r i<n := (mem_filter.mp hi).2.2.2
      have := rel i
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),him⟩
    have large (i : ℕ) (hi : i ∈ block k) : L ≤ (i-n)+(g i-n) := by
      obtain ⟨hp,hl,_⟩ := (mem_filter.mp hi).2
      have h' : n=k*L+L := by simp [n,add_mul]
      dsimp only [inside,c] at hp
      have := rel i
      omega
    have bound : (block k).card*L ≤ 2*B*n := by
      calc
        _ = ∑ _ ∈ block k, L := by simp
        _ ≤ ∑ i ∈ block k, ((i-n)+(g i-n)) := sum_le_sum large
        _ ≤ _ := (sum_le_sum_of_subset sub).trans (spare r g ri gi rel n B (h n hn'))
    have b : (block k).card ≤ 2*B*(k+1) :=
      Nat.le_of_mul_le_mul_right (by simpa [n,mul_assoc] using bound) hL
    exact b.trans ((Nat.mul_le_mul_left (2*B) hk').trans (by omega))
  have sub : bad ⊆ (range 16).biUnion block := by
    intro i hi
    obtain ⟨hs,hb⟩ := mem_filter.mp hi
    have him : r i<16*L := (mem_filter.mp hs).2
    refine mem_biUnion.mpr ⟨r i/L,mem_range.mpr ((Nat.div_lt_iff_lt_mul hL).mpr him),
      mem_filter.mpr ⟨hs,hb,Nat.div_mul_le_self _ _,?_⟩⟩
    have h₁ := Nat.mod_add_div (r i) L
    have h₂ := Nat.mod_lt (r i) hL
    rw [mul_comm L (r i/L)] at h₁
    rw [add_mul,one_mul]
    omega
  have hbad : bad.card ≤ 512*B :=
    (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum hblock).trans (by simp;omega)))
  have gs : good.image c ⊆ Icc (-(2*(L:ℤ))) (2*(L:ℤ)-1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := (mem_filter.mp hi).2
    dsimp only [inside] at this
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hgood : good.card ≤ 4*L := by
    have he := card_le_card gs
    rw [card_image_of_injective _ (show Function.Injective c from ci),Int.card_Icc] at he
    omega
  have sep : good.card + bad.card = S.card := S.card_filter_add_card_filter_not inside
  have count : 16*L ≤ S.card+B := h _ (by dsimp [L];omega)
  dsimp only [L] at *
  omega

theorem row_deadline {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (x : ℕ) :
    r x < 1024*(3*(2*r x-x)+v+1) := by
  let g (i : ℕ) := 2*r i-i
  let y := g x
  let atY (m : ℕ) := a (m*m+(2*m-y))
  have rel (i : ℕ) : i+g i=2*r i := by have := (hr i).1;dsimp [g];omega
  have gi : Function.Injective g := by
    intro i j e
    have := rel i
    have := rel j
    exact projection_inj_Y r hr i j (Or.inr (by omega))
  have ci : Function.Injective (fun i : ℕ => (i:ℤ)-r i) := by
    intro i j e
    exact projection_inj_Y r hr i j (Or.inl (by dsimp at e; omega))
  have ey : y ≤ 2*r x := by dsimp [y,g];omega
  have hit : atY (r x)=v := by
    dsimp [atY,y,g]
    rw [show 2*r x-(2*r x-x)=x by have := (hr x).1;omega]
    exact (hr x).2
  choose p hp using Parity.opposite_rows r hr
  let low := (range (r x)).filter (fun t => y ≤ t ∧ atY t<v)
  have lc : low.card ≤ v := by
    have inj : Set.InjOn atY ↑low := by
      intro i hi j hj h
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hj).2
      exact right_unique (by omega : y ≤ 2*i) (by omega : y ≤ 2*j) h
    have hs : low.image atY ⊆ range v := by
      intro i hi
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (mem_filter.mp ht).2.2
    have := card_le_card hs
    rwa [card_image_of_injOn inj,card_range] at this
  let one (u : ℕ) := r (p u)+(y-u)
  let two (u : ℕ) := r (p u)+(y-u)/2
  let E := (range y ∪ low) ∪ ((range y).image one ∪ (range y).image two)
  have ec : E.card ≤ 3*y+v := by
    have b := (card_union_le (range y) low)
    have bound := (card_union_le ((range y).image one) ((range y).image two)).trans
      (Nat.add_le_add card_image_le card_image_le)
    have q := (show E.card ≤ _ from card_union_le _ _).trans (Nat.add_le_add b bound)
    rw [card_range] at q
    omega
  have actual (m : ℕ) (hm : m < r x) (hn : m ∉ E) :
      ∃ i, r i=m := by
    have hmy : y ≤ m := le_of_not_gt (fun e =>
      hn (mem_union_left _ (mem_union_left _ (mem_range.mpr e))))
    have hv : v ≤ atY m := le_of_not_gt (fun e =>
      hn (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hm,hmy,e⟩))))
    have he : v < atY m := lt_of_le_of_ne hv (by
      intro e
      exact hm.ne (right_unique (by omega : y ≤ 2*m) ey (e.symm.trans hit.symm)))
    obtain ⟨t,u,hu,ht,hv',attack⟩ := right_previous (by omega : y ≤ 2*m) he
    have hti : r (2*t-u)=t :=
      actual_left_injective (hr _).1 (by omega : 2*t-u ≤ 2*t) ((hr _).2.trans hv'.symm)
    by_cases e : t=m
    · exact ⟨_,hti.trans e⟩
    have lt : t < m := by omega
    have ne : u ≠ y := by
      rintro rfl
      exact (lt.trans hm).ne (right_unique hu ey (hv'.trans hit.symm))
    have hpu : p u=2*t-u := by
      apply gi
      have hp' : g (p u)=u := hp u
      rw [hp']
      dsimp [g]
      rw [hti]
      omega
    have hul : u < y := by omega
    exfalso
    apply hn
    apply mem_union_right
    rcases attack with h|h|h|h
    · contradiction
    · contradiction
    · exact mem_union_left _ (mem_image.mpr
        ⟨u,mem_range.mpr hul,by dsimp [one];rw [hpu,hti];omega⟩)
    exact mem_union_right _ (mem_image.mpr
      ⟨u,mem_range.mpr hul,by dsimp [two];rw [hpu,hti];omega⟩)
  apply deadline r g (row_inj_Y r hr) gi rel ci (r x) (3*y+v)
  intro n hn
  have sub : range n ⊆ (rows r n).image r ∪ E := by
    intro m hm
    rcases em (m∈E) with h|h
    · exact mem_union_right _ h
    have := mem_range.mp hm
    obtain ⟨i,he⟩ := actual m (by omega) h
    have := (hr i).1
    exact mem_union_left _ (mem_image.mpr
      ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,he⟩)
  have b := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le ec))
  rwa [card_range] at b

theorem short_prefix {v n : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (i : ℕ) (hi : 2*r i-i < n) :
    i < 2048*(3*n+v+1) := by
  have := row_deadline r hr i
  have := (hr i).1
  omega

end Tri286.Short
