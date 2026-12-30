import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.GCongr

open Finset
namespace Chess

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ F : Finset (Finset (ℕ × ℕ)),
    (∀ p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n, ∃ S ∈ F, p ∈ S) →
    (∀ S ∈ F, S ⊆ Finset.Icc 1 n ×ˢ Finset.Icc 1 n ∧
      ∃ A B : ℤ, 0 < |A| + |B| ∧ |A| + |B| ≤ 4 * (n : ℤ) ∧
        ∀ p ∈ S, ∀ q ∈ S, A * ((p.1 : ℤ) - q.1) + B * ((p.2 : ℤ) - q.2) < |A| + |B|) →
    n - 1 ≤ F.card

abbrev Cell := ℕ × ℕ
abbrev Family := Finset (Finset Cell)

def U (n : ℕ) (p : Cell) : ℤ := p.1 + (p.2 : ℤ) - n - 1

def V (p : Cell) : ℤ := (p.1 : ℤ) - p.2

def Diamond (n : ℕ) (u v : ℤ) : Prop :=
  |u| + |v| ≤ (n : ℤ) - 1 ∧ (u + v + n - 1) % 2 = 0

def Hit (n : ℕ) (S : Finset Cell) (u v : ℤ) : Prop :=
  ∃ p ∈ S, U n p = u ∧ V p = v

def Width (n : ℕ) (S : Finset Cell) (A B : ℤ) : Prop :=
  0 < |A| + |B| ∧ |A| + |B| ≤ 4 * (n : ℤ) ∧
    ∀ p ∈ S, ∀ q ∈ S,
      A * ((p.1 : ℤ) - q.1) + B * ((p.2 : ℤ) - q.2) < |A| + |B|

def Legal (n : ℕ) (F : Family) : Prop :=
  ∀ S ∈ F, S ⊆ Finset.Icc 1 n ×ˢ Finset.Icc 1 n ∧ ∃ A B : ℤ, Width n S A B

def Covers (n : ℕ) (F : Family) : Prop :=
  ∀ u v : ℤ, Diamond n u v → ∃ S ∈ F, Hit n S u v

theorem to_diamond {n : ℕ} {p : Cell}
    (hp : p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n) : Diamond n (U n p) (V p) := by
  simp only [Finset.mem_product, Finset.mem_Icc] at hp
  unfold Diamond U V
  rw [abs_eq_max_neg, abs_eq_max_neg]
  omega

theorem of_diamond {n : ℕ} {u v : ℤ} (hd : Diamond n u v) :
    ∃ p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n, U n p = u ∧ V p = v := by
  unfold Diamond at hd
  rw [abs_eq_max_neg, abs_eq_max_neg] at hd
  refine ⟨(((u + v + n + 1) / 2).toNat, ((u - v + n + 1) / 2).toNat), ?_⟩
  simp only [Finset.mem_product, Finset.mem_Icc, U, V]
  omega

theorem cover_iff {n : ℕ} {F : Family} :
    (∀ p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n, ∃ S ∈ F, p ∈ S) ↔ Covers n F := by
  constructor
  · intro h u v hd
    obtain ⟨p,hp,hu,hv⟩ := of_diamond hd
    obtain ⟨S,hs,hsp⟩ := h p hp
    exact ⟨S,hs,p,hsp,hu,hv⟩
  · intro h p hp
    obtain ⟨S,hs,q,hq,hu,hv⟩ := h _ _ (to_diamond hp)
    have he : q = p := by
      unfold U at hu
      unfold V at hv
      exact Prod.ext (by omega) (by omega)
    exact ⟨S,hs,he ▸ hq⟩

theorem exact_scope : H2 ↔
    ∀ (n : ℕ), 3 ≤ n → ∀ F : Family, Covers n F → Legal n F → n - 1 ≤ F.card := by
  constructor
  · exact fun h n hn F hc hf => h n hn F (cover_iff.mpr hc) hf
  · exact fun h n hn F hc hf => h n hn F (cover_iff.mp hc) hf

theorem norm_cases (A B : ℤ) : |A + B| = |A| + |B| ∨ |A - B| = |A| + |B| := by
  simp only [abs_eq_max_neg]
  omega

theorem proj_width {n : ℕ} {S : Finset Cell} {A B : ℤ}
    (h : Width n S A B) {u v u' v' : ℤ} (w : Hit n S u v) (w' : Hit n S u' v') :
    |(A+B)*(u-u') + (A-B)*(v-v')| < 2 * (|A|+|B|) ∧
    (u+v-u'-v') % 2 = 0 := by
  obtain ⟨p,hp,rfl,rfl⟩ := w
  obtain ⟨q,hq,rfl,rfl⟩ := w'
  have h₁ := h.2.2 p hp q hq
  have h₂ := h.2.2 q hq p hp
  unfold U V
  constructor
  · rw [abs_lt]
    constructor <;> linarith
  · omega

theorem unique_of_dom {a d : ℤ} (hd : 0 < |a|) (hp : d % 2 = 0)
    (hw : |a*d| < 2*|a|) : d = 0 := by
  rw [abs_mul, mul_comm (2:ℤ)] at hw
  have h : |d| < 2 := lt_of_mul_lt_mul_left hw hd.le
  rw [abs_lt] at h
  omega

theorem unique_left {n : ℕ} {S : Finset Cell} {A B : ℤ}
    (h : Width n S A B) (hA : |A+B| = |A|+|B|)
    {u v u' : ℤ} (w : Hit n S u v) (w' : Hit n S u' v) : u = u' := by
  obtain ⟨hw,hp⟩ := proj_width h w w'
  rw [sub_self, mul_zero, add_zero, ← hA] at hw
  have := unique_of_dom (a:=A+B) (d:=u-u') (by rw [hA]; exact h.1) (by omega) hw
  omega

theorem unique_right {n : ℕ} {S : Finset Cell} {A B : ℤ}
    (h : Width n S A B) (hB : |A-B| = |A|+|B|)
    {u v v' : ℤ} (w : Hit n S u v) (w' : Hit n S u v') : v = v' := by
  obtain ⟨hw,hp⟩ := proj_width h w w'
  rw [sub_self, mul_zero, zero_add, ← hB] at hw
  have := unique_of_dom (a:=A-B) (d:=v-v') (by rw [hB]; exact h.1) (by omega) hw
  omega


/-- A dominant coefficient forces a nonexpanding graph on the parity lattice. -/
theorem dom_lipschitz {a b x y : ℤ}
    (ha : 0 < |a|) (hb : |b| ≤ |a|) (h2 : (x+y)%2 = 0)
    (hh : |a*x+b*y| < 2*|a|) : |x| ≤ |y| := by
  have htri : |a*x| ≤ |a*x+b*y| + |b*y| := by
    simpa only [add_sub_cancel_right] using abs_sub (a*x+b*y) (b*y)
  rw [abs_mul, abs_mul] at htri
  have hm := mul_le_mul_of_nonneg_right hb (abs_nonneg y)
  have hlt : |a| * |x| < |a| * (2 + |y|) := by linarith
  have hh' := lt_of_mul_lt_mul_left hlt ha.le
  simp only [abs_eq_max_neg] at hh' ⊢
  omega

theorem right_lip {n : ℕ} {S : Finset Cell} {A B : ℤ}
    (h : Width n S A B) (hB : |A-B| = |A|+|B|)
    {u v u' v' : ℤ} (w : Hit n S u v) (w' : Hit n S u' v') :
    |v-v'| ≤ |u-u'| := by
  obtain ⟨hw,hp⟩ := proj_width h w w'
  rw [← hB, add_comm ((A+B)*(u-u'))] at hw
  exact dom_lipschitz (hB.symm ▸ h.1) (by rw [hB]; exact abs_add_le A B) (by omega) hw

theorem left_lip {n : ℕ} {S : Finset Cell} {A B : ℤ}
    (h : Width n S A B) (hA : |A+B| = |A|+|B|)
    {u v u' v' : ℤ} (w : Hit n S u v) (w' : Hit n S u' v') :
    |u-u'| ≤ |v-v'| := by
  obtain ⟨hw,hp⟩ := proj_width h w w'
  rw [← hA] at hw
  exact dom_lipschitz (hA.symm ▸ h.1) (by rw [hA]; exact abs_sub A B) (by omega) hw

/-- If the input coordinate increases, the output steps of length two
    may not change direction across a single trace. -/
theorem no_reversal {a b x y : ℤ}
    (hx : x ≤ 0) (hy : 0 ≤ y)
    (h₁ : |a*2+b*x| < 2*|a|) (h₂ : |a*2+b*y| < 2*|a|) : False := by
  rw [abs_lt] at h₁ h₂
  rcases le_total b 0 with hb|hb
  · have h₃ := mul_nonneg_of_nonpos_of_nonpos hb hx
    have h₄ := mul_nonpos_of_nonpos_of_nonneg hb hy
    rw [abs_eq_max_neg] at h₁ h₂
    rcases le_total a (-a) with hp|hp
    · rw [max_eq_right hp] at h₂
      linarith
    · rw [max_eq_left hp] at h₁
      linarith
  · have h₃ := mul_nonpos_of_nonneg_of_nonpos hb hx
    have h₄ := mul_nonneg hb hy
    rw [abs_eq_max_neg] at h₁ h₂
    rcases le_total a (-a) with hp|hp
    · rw [max_eq_right hp] at h₁
      linarith
    · rw [max_eq_left hp] at h₂
      linarith

section Selection

def Valley (g : ℤ → ℕ) : Prop :=
  ∀ x y z : ℤ, x ≤ y → y ≤ z → g y ≤ max (g x) (g z)

theorem valley_split {g : ℤ → ℕ} (h : Valley g) :
    ∃ m : ℤ, (∀ x y, x ≤ y → y ≤ m → g y ≤ g x) ∧
      (∀ x y, m ≤ x → x ≤ y → g x ≤ g y) := by
  classical
  have hne : ∃ k : ℕ, ∃ x, g x = k := ⟨_,0,rfl⟩
  obtain ⟨m,hm⟩ := Nat.find_spec hne
  have low (x : ℤ) : g m ≤ g x := by
    rw [hm]
    exact Nat.find_min' hne ⟨x,rfl⟩
  refine ⟨m,?_,?_⟩
  · intro x y hxy hym
    simpa only [max_eq_left (low x)] using h x y m hxy hym
  · intro x y hmx hxy
    simpa only [max_eq_right (low y)] using h m x y hmx hxy

theorem least_fixed {f : ℕ → ℕ} {M : ℕ}
    (h : Monotone f) (hb : ∀ a, f a ≤ M) :
    ∃ q : ℕ, f q = q ∧ ∀ a, f a ≤ a → q ≤ a := by
  have hne : ∃ a, f a ≤ a := ⟨M,hb M⟩
  let q := Nat.find hne
  have hq : f q ≤ q := Nat.find_spec hne
  have low : ∀ a, f a ≤ a → q ≤ a := fun a ha => Nat.find_min' hne ha
  exact ⟨q,le_antisymm hq (low (f q) (h hq)),low⟩

theorem steep_selection {g : ℤ → ℕ} {M : ℕ} (h : Valley g) (hb : ∀ x, g x ≤ M) :
    ∃ f : ℤ → ℤ, (∀ x, |f x - x| = (g (f x) : ℤ)) ∧
      ∀ x y, x < y → |(g (f x) : ℤ) - g (f y)| < f y - f x := by
  obtain ⟨m,left,right⟩ := valley_split h
  let atQ (x : ℤ) (q : ℕ) := if x ≤ m then x - q else x + q
  let G (x : ℤ) (q : ℕ) := g (atQ x q)
  have mon (x : ℤ) : Monotone (G x) := by
    intro i j hij
    unfold G atQ
    split
    · exact left _ _ (by omega) (by omega)
    · exact right _ _ (by omega) (by omega)
  have fixQ (x : ℤ) := least_fixed (mon x) (M:=M) (fun a => hb (atQ x a))
  choose q hq hl using fixQ
  refine ⟨fun x => atQ x (q x), ?_, ?_⟩
  · intro x
    have hx : g (atQ x (q x)) = q x := hq x
    rw [hx, abs_eq_max_neg]
    dsimp only [atQ]
    split <;> omega
  · intro x y hxy
    have hx : g (atQ x (q x)) = q x := hq x
    have hy : g (atQ y (q y)) = q y := hq y
    rw [hx,hy,abs_lt]
    have hleft : y ≤ m → q y ≤ q x := by
      intro hle
      refine hl y (q x) (le_trans ?_ (hq x).le)
      unfold G atQ
      simp only [if_pos hle, if_pos (hxy.le.trans hle)]
      exact left _ _ (by omega) (by omega)
    have hright : m < x → q x ≤ q y := by
      intro hgt
      refine hl x (q y) (le_trans ?_ (hq y).le)
      unfold G atQ
      simp only [if_neg (not_le.mpr hgt), if_neg (not_le.mpr (hgt.trans hxy))]
      exact right _ _ (by omega) (by omega)
    dsimp only [atQ]
    split_ifs <;> omega

end Selection


section MissingInterval

variable {ι : Type} (s : Finset ι) (P : ι → ℕ → Prop)

noncomputable def reach (l r : ℕ) : Finset ι := by
  classical
  exact s.filter fun i => ∃ j, l ≤ j ∧ j < r ∧ P i j

theorem mem_reach {l r : ℕ} {i : ι} :
    i ∈ reach s P l r ↔ i ∈ s ∧ ∃ j, l ≤ j ∧ j < r ∧ P i j := by
  classical
  exact mem_filter

theorem least_block {m : ℕ} (hbad : (reach s P 0 m).card < m) :
    ∃ l r : ℕ, l < r ∧ r ≤ m ∧
      (reach s P l r).card < r-l ∧
      ∀ j : ℕ, l ≤ j → j+1 < r →
        j+1-l ≤ (reach s P l (j+1)).card ∧
        r-(j+1) ≤ (reach s P (j+1) r).card := by
  classical
  have he : ∃ k : ℕ, ∃ l r, l < r ∧ r ≤ m ∧ r-l = k ∧
      (reach s P l r).card < k :=
    ⟨m,0,m,by omega,le_rfl,by omega,hbad⟩
  obtain ⟨l,r,hl,hr,hk,hc⟩ := Nat.find_spec he
  refine ⟨l,r,hl,hr,by omega,?_⟩
  intro j hlj hj
  constructor
  · by_contra! h
    have hx := Nat.find_min' he (m:=j+1-l) ⟨l,j+1,by omega,by omega,rfl,h⟩
    omega
  · by_contra! h
    have hx := Nat.find_min' he (m:=r-(j+1)) ⟨j+1,r,hj,hr,rfl,h⟩
    omega

theorem bridge {l r j : ℕ} (h : (reach s P l r).card < r-l)
    (hc : j+1-l ≤ (reach s P l (j+1)).card ∧ r-(j+1) ≤ (reach s P (j+1) r).card)
    (hl : l ≤ j) (hr : j+1 < r)
    (hp : ∀ i ∈ s, ∀ a b, P i a → P i b → b ≤ a+1) :
    ∃ i ∈ s, P i j ∧ P i (j+1) := by
  classical
  by_contra! hno
  have dis : Disjoint (reach s P l (j+1)) (reach s P (j+1) r) := by
    rw [disjoint_left]
    intro i hi hi'
    obtain ⟨hs,a,_,ha,ha'⟩ := (mem_reach s P).mp hi
    obtain ⟨_,b,hb,_,hb'⟩ := (mem_reach s P).mp hi'
    have hb1 := hp i hs a b ha' hb'
    obtain rfl : a = j := by omega
    obtain rfl : b = a+1 := by omega
    exact hno i hs ha' hb'
  have sub : reach s P l (j+1) ∪ reach s P (j+1) r ⊆ reach s P l r := by
    intro i hi
    rw [mem_union, mem_reach, mem_reach] at hi
    rw [mem_reach]
    rcases hi with ⟨hs,k,hk,hk',hh⟩ | ⟨hs,k,hk,hk',hh⟩
    · exact ⟨hs,k,hk,by omega,hh⟩
    · exact ⟨hs,k,by omega,hk',hh⟩
  have hle := card_le_card sub
  rw [card_union_of_disjoint dis] at hle
  omega

theorem edge_cover [Nonempty ι] {m : ℕ} (hbad : (reach s P 0 m).card < m)
    (hp : ∀ i ∈ s, ∀ a b, P i a → P i b → b ≤ a+1) :
    ∃ l r : ℕ, l < r ∧ r ≤ m ∧ ∃ e : ℕ → ι,
      (∀ j, l ≤ j → j+1 < r → e j ∈ s ∧ P (e j) j ∧ P (e j) (j+1)) ∧
      ∀ i ∈ s, ∀ j, l ≤ j → j < r → P i j →
        ∃ k, l ≤ k ∧ k+1 < r ∧ i = e k ∧ (j = k ∨ j = k+1) := by
  classical
  obtain ⟨l,r,hl,hr,hc,hj⟩ := least_block s P hbad
  have aux (j : ℕ) : ∃ i : ι, l ≤ j → j+1 < r → i ∈ s ∧ P i j ∧ P i (j+1) := by
    by_cases h₁ : l ≤ j ∧ j+1 < r
    · obtain ⟨i,hi,ha,hb⟩ := bridge s P hc (hj j h₁.1 h₁.2) h₁.1 h₁.2 hp
      exact ⟨i,fun _ _ => ⟨hi,ha,hb⟩⟩
    · exact ⟨Classical.arbitrary _,fun a b => (h₁ ⟨a,b⟩).elim⟩
  choose e he using aux
  let J := Ico l (r-1)
  have act {j} (h : j ∈ J) : e j ∈ s ∧ P (e j) j ∧ P (e j) (j+1) := by
    rw [show J = Ico l (r-1) from rfl,mem_Ico] at h
    exact he _ h.1 (by omega)
  have inj : Set.InjOn e ↑J := by
    intro j hj k hk hjk
    obtain ⟨hij,pa,pb⟩ := act hj
    obtain ⟨_,pc,pd⟩ := act hk
    rw [← hjk] at pc pd
    have := hp _ hij _ _ pa pd
    have := hp _ hij _ _ pc pb
    omega
  have eq : J.image e = reach s P l r := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨hs,pa,_⟩ := act hj
      unfold J at hj
      rw [mem_Ico] at hj
      exact (mem_reach s P).mpr ⟨hs,j,hj.1,by omega,pa⟩
    · rw [card_image_iff.mpr inj]
      unfold J
      rw [Nat.card_Ico]
      omega
  refine ⟨l,r,hl,hr,e,he,?_⟩
  intro i hs j hlj hjr pi
  have hi : i ∈ J.image e := eq.symm ▸ ((mem_reach s P).mpr ⟨hs,j,hlj,hjr,pi⟩)
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨_,pa,pb⟩ := act hk
  have := hp _ hs _ _ pi pb
  have := hp _ hs _ _ pa pi
  unfold J at hk
  rw [mem_Ico] at hk
  exact ⟨k,hk.1,by omega,rfl,by omega⟩

end MissingInterval


section Gap

variable {ι : Type} [Nonempty ι] (s : Finset ι) (R : ι → ℕ → ℤ → Prop)

/-- A gap chosen by the outermost edge that does not point inward.
There is no bound on the range of the time parameter. -/
theorem gap_valley {m : ℕ}
    (hbad : (reach s (fun i j => ∃ x, R i j x) 0 m).card < m)
    (hn : ∀ i ∈ s, ∀ j k x y, R i j x → R i k y → k ≤ j+1)
    (ho : ∀ i ∈ s, ∀ j x y z, x ≤ y → y ≤ z →
      R i (j+1) x → R i j y → R i (j+1) z → False) :
    ∃ g : ℤ → ℕ, Valley g ∧ (∀ x, g x < m) ∧ ∀ x, ∀ i ∈ s, ¬ R i (g x) x := by
  classical
  let P (i : ι) (j : ℕ) := ∃ x, R i j x
  have h : ∀ i ∈ s, ∀ a b, P i a → P i b → b ≤ a+1 := by
    rintro i hi a b ⟨x,hx⟩ ⟨y,hy⟩
    exact hn i hi a b x y hx hy
  obtain ⟨l,r,hl,hr,e,he,hcov⟩ := edge_cover s P hbad h
  let inner (j : ℕ) (y : ℤ) := ∃ x z, x ≤ y ∧ y ≤ z ∧ R (e j) (j+1) x ∧ R (e j) (j+1) z
  have inter (j : ℕ) {x y z} (hxy : x ≤ y) (hyz : y ≤ z)
      (hx : inner j x) (hz : inner j z) : inner j y := by
    obtain ⟨a,_,ha,_,ha',_⟩ := hx
    obtain ⟨_,b,_,hb,_,hb'⟩ := hz
    exact ⟨a,b,ha.trans hxy,hyz.trans hb,ha',hb'⟩
  let us (x : ℤ) := insert l (((Ico l (r-1)).filter fun j => ¬ inner j x).image Nat.succ)
  have ne (x : ℤ) : (us x).Nonempty := ⟨l, mem_insert_self _ _⟩
  let g (x : ℤ) := (us x).max' (ne x)
  have low (x : ℤ) : l ≤ g x := Finset.le_max' _ _ (mem_insert_self _ _)
  have rep (x : ℤ) : g x = l ∨ ∃ j, l ≤ j ∧ j+1 < r ∧ ¬ inner j x ∧ g x = j+1 := by
    have hm : g x ∈ us x := max'_mem _ (ne x)
    rcases mem_insert.mp hm with eq | hi
    · exact Or.inl eq
    · obtain ⟨j,hj,hgj⟩ := mem_image.mp hi
      obtain ⟨hj,hh⟩ := mem_filter.mp hj
      rw [mem_Ico] at hj
      exact Or.inr ⟨j,hj.1,by omega,hh,hgj.symm⟩
  have high (x : ℤ) : g x < r := by
    rcases rep x with eq|⟨j,_,hj,_,hg⟩ <;> omega
  have goes (x : ℤ) (j : ℕ) (hjl : l ≤ j) (hjr : j+1 < r)
      (hj : g x ≤ j) : inner j x := by
    by_contra hno
    have hx : j+1 ∈ us x := by
      apply mem_insert_of_mem
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_Ico.mpr ⟨hjl,by omega⟩,hno⟩,rfl⟩
    have hle : j+1 ≤ g x := Finset.le_max' _ _ hx
    omega
  refine ⟨g,?_,fun x => (high x).trans_le hr,?_⟩
  · intro x y z hxy hyz
    rcases rep y with eql|⟨j,hj,hj',no,eq⟩
    · rw [eql]
      exact (low x).trans (le_max_left _ _)
    · by_contra! hh
      exact no (inter j hxy hyz (goes x j hj hj' (by omega)) (goes z j hj hj' (by omega)))
  · intro y i hi hit
    obtain ⟨j,hj,hj',rfl,hg⟩ := hcov i hi (g y) (low y) (high y) ⟨y,hit⟩
    rcases hg with eq|eq
    · obtain ⟨x,z,hx,hz,h₁,h₂⟩ := goes y j hj hj' eq.le
      rw [eq] at hit
      exact ho _ hi j x y z hx hz h₁ hit h₂
    · rw [eq] at hit
      have yes : inner j y := ⟨y,y,le_rfl,le_rfl,hit,hit⟩
      rcases rep y with eq'|⟨k,_,_,no,eq'⟩
      · omega
      · have hkj : k = j := by omega
        exact no (hkj.symm ▸ yes)

end Gap


def AffineTrace (L : ℤ → ℤ → Prop) : Prop :=
  ∃ a b : ℤ, 0 < |a| ∧ |b| ≤ |a| ∧
    ∀ x y x' y', L x y → L x' y' →
      |a*(x-x') + b*(y-y')| < 2 * |a| ∧ (x+y-x'-y') % 2 = 0

def ThinAt (r : ℕ) (L : ℤ → ℤ → Prop) : Prop :=
  ∀ x y x' y' : ℤ, L x y → L x' y' →
    (x-r) % 2 = 0 → (x'-r) % 2 = 0 → |x-x'| ≤ 2

theorem aff_lip {L : ℤ → ℤ → Prop} (h : AffineTrace L)
    {x y x' y' : ℤ} (hw : L x y) (hw' : L x' y') : |x-x'| ≤ |y-y'| := by
  obtain ⟨a,b,ha,hb,hp⟩ := h
  obtain ⟨hs,hc⟩ := hp _ _ _ _ hw hw'
  exact dom_lipschitz ha hb (by omega) hs

theorem aff_left {n : ℕ} {S : Finset Cell} {A B : ℤ}
    (h : Width n S A B) (hu : |A+B| = |A|+|B|) : AffineTrace (Hit n S) := by
  refine ⟨A+B,A-B,by rw [hu]; exact h.1,by rw [hu]; exact abs_sub A B,?_⟩
  intro u v u' v' hw hw'
  rw [hu]
  exact proj_width h hw hw'

theorem aff_right {n : ℕ} {S : Finset Cell} {A B : ℤ}
    (h : Width n S A B) (hv : |A-B| = |A|+|B|) :
    AffineTrace (fun v u => Hit n S u v) := by
  refine ⟨A-B,A+B,by rw [hv]; exact h.1,by rw [hv]; exact abs_add_le A B,?_⟩
  intro v u v' u' hw hw'
  obtain ⟨hs,hp⟩ := proj_width h hw hw'
  rw [hv,add_comm ((A-B)*(v-v'))]
  exact ⟨hs,by omega⟩

def rail (a : ℕ) (neg : Bool) (j : ℕ) : ℤ :=
  if neg then 2 * (j:ℤ) - a else a - 2 * (j:ℤ)

def scan (b : ℕ) (x : ℤ) : ℤ := 2 * x - b

def sample (a b : ℕ) (neg : Bool) (L : ℤ → ℤ → Prop) (j : ℕ) (x : ℤ) : Prop :=
  L (rail a neg j) (scan b x)

theorem sample_short {a : ℕ} {L : ℤ → ℤ → Prop} (h : ThinAt a L)
    {b : ℕ} {neg : Bool} {j k : ℕ} {x y : ℤ}
    (hx : sample a b neg L j x) (hy : sample a b neg L k y) : k ≤ j+1 := by
  unfold sample at hx hy
  have hs := h _ _ _ _ hx hy
  unfold rail at hs
  simp only [abs_eq_max_neg] at hs
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs <;> omega

theorem sample_turn {L : ℤ → ℤ → Prop} (h : AffineTrace L)
    {a b : ℕ} {neg : Bool} {j : ℕ} {x y z : ℤ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hx : sample a b neg L (j+1) x) (hy : sample a b neg L j y)
    (hz : sample a b neg L (j+1) z) : False := by
  obtain ⟨c,d,_,_,hp⟩ := h
  unfold sample at hx hy hz
  cases neg
  · have hs := (hp _ _ _ _ hy hz).1
    have ht := (hp _ _ _ _ hy hx).1
    have hdiff : rail a false j - rail a false (j+1) = 2 := by simp [rail]; omega
    rw [hdiff] at hs ht
    exact no_reversal (by unfold scan; omega) (by unfold scan; omega) hs ht
  · have hs := (hp _ _ _ _ hx hy).1
    have ht := (hp _ _ _ _ hz hy).1
    have hdiff : rail a true (j+1) - rail a true j = 2 := by simp [rail]; omega
    rw [hdiff] at hs ht
    exact no_reversal (by unfold scan; omega) (by unfold scan; omega) hs ht

theorem hits_dominate {κ : Type} (t : Finset κ) {R : κ → ℤ → ℤ → Prop}
    (hR : ∀ i ∈ t, AffineTrace (R i)) {u v : ℕ → ℤ}
    (ht : ∀ j, j ≤ t.card → ∃ i ∈ t, R i (v j) (u j))
    (hd : ∀ i j, i < j → |u i-u j| < v j - v i) : False := by
  classical
  have h : ∀ j : ℕ, ∃ i, j ≤ t.card → i ∈ t ∧ R i (v j) (u j) := by
    obtain ⟨k,hk,_⟩ := ht 0 (by omega)
    intro j
    by_cases hj : j ≤ t.card
    · obtain ⟨i,hi,hw⟩ := ht j hj
      exact ⟨i,fun _ => ⟨hi,hw⟩⟩
    · exact ⟨k,fun hh => (hj hh).elim⟩
  choose f hf using h
  have hmap : Set.MapsTo f ↑(range (t.card+1)) ↑t := by
    intro j hj
    have := mem_range.mp hj
    exact (hf j (by omega)).1
  obtain ⟨i,hi,j,hj,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=range (t.card+1)) (t:=t) (by simp) hmap
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have wit := hf j (by omega)
  rw [← he] at wit
  have hle := aff_lip (hR (f i) wit.1) (hf i (by omega)).2 wit.2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hh := hd i j hlt
    simp only [abs_eq_max_neg] at hh hle
    omega
  · have hh := hd j i hgt
    simp only [abs_eq_max_neg] at hh hle
    omega


section TwoWings

variable {ι κ : Type} [Nonempty ι] (s : Finset ι) (t : Finset κ)
    {n : ℕ} {L : ι → ℤ → ℤ → Prop} {R : κ → ℤ → ℤ → Prop}

noncomputable def wing (s : Finset ι) (L : ι → ℤ → ℤ → Prop) (a b : ℕ) (neg : Bool) (m : ℕ) :=
  reach s (fun i j => ∃ x, sample a b neg (L i) j x) 0 m

theorem wing_capacity (hL : ∀ i ∈ s, AffineTrace (L i))
    (hR : ∀ i ∈ t, AffineTrace (R i))
    (hc : ∀ u v, Diamond n u v → (∃ i ∈ s, L i u v) ∨ (∃ i ∈ t, R i v u))
    {a m : ℕ} (ha : a + t.card + 1 = n) (hm : 2*m ≤ a+1) (neg : Bool)
    (hn : ∀ i ∈ s, ∀ j k x y, j < m → k < m →
      sample a t.card neg (L i) j x → sample a t.card neg (L i) k y → k ≤ j+1) :
    m ≤ (wing s L a t.card neg m).card := by
  classical
  by_contra! hbad
  let W (i : ι) (j : ℕ) (x : ℤ) := j < m ∧ sample a t.card neg (L i) j x
  have hd : (reach s (fun i j => ∃ x, W i j x) 0 m).card < m := by
    refine lt_of_le_of_lt (card_le_card ?_) hbad
    intro i hi
    obtain ⟨hi,j,hj,hj',x,_,hx⟩ := (mem_reach _ _).mp hi
    exact (mem_reach _ _).mpr ⟨hi,j,hj,hj',x,hx⟩
  obtain ⟨g,hg,hgm,hgap⟩ := gap_valley s W hd
    (fun i hi j k x y w w' => hn i hi j k x y w.1 w'.1 w.2 w'.2)
    (fun i hi j x y z hxy hyz p q r => sample_turn (hL i hi) hxy hyz p.2 q.2 r.2)
  obtain ⟨f,hf,hsep⟩ := steep_selection hg (M:=m) (fun x => (hgm x).le)
  let u (j : ℕ) := rail a neg (g (f j))
  let v (j : ℕ) := scan t.card (f j)
  apply hits_dominate t hR (u:=u) (v:=v)
  · intro j hj
    have hdia : Diamond n (u j) (v j) := by
      have hq := hf (j:ℤ)
      have hm' := hgm (f j)
      unfold Diamond u v rail scan
      simp only [abs_eq_max_neg] at hq ⊢
      split <;> omega
    rcases hc _ _ hdia with ⟨i,hi,hw⟩ | h
    · exact (hgap _ i hi ⟨hgm _,hw⟩).elim
    · exact h
  · intro i j hij
    have hdist := hsep (i:ℤ) (j:ℤ) (by omega)
    unfold u v rail scan
    rw [abs_lt] at hdist ⊢
    split <;> omega

omit [Nonempty ι] in
theorem wing_disjoint {a b p q : ℕ} (hpq : p+q=a) (ht : ∀ i ∈ s, ThinAt a (L i)) :
    Disjoint (wing s L a b false p) (wing s L a b true q) := by
  rw [disjoint_left]
  intro i hi hi'
  obtain ⟨hs,j,_,hj,x,hx⟩ := (mem_reach _ _).mp hi
  obtain ⟨_,k,_,hk,y,hy⟩ := (mem_reach _ _).mp hi'
  unfold sample at hx hy
  have hw := ht i hs _ _ _ _ hx hy
  simp only [rail, Bool.false_eq_true, ↓reduceIte, abs_eq_max_neg] at hw
  omega

theorem one_family_bound (hL : ∀ i ∈ s, AffineTrace (L i))
    (hR : ∀ i ∈ t, AffineTrace (R i))
    (hc : ∀ u v, Diamond n u v → (∃ i ∈ s, L i u v) ∨ (∃ i ∈ t, R i v u))
    (ht : ∀ i ∈ s, ThinAt (n-1-t.card) (L i)) :
    n - 1 ≤ s.card + t.card := by
  classical
  by_contra! bad
  let a := n-1-t.card
  let p := a/2
  let q := a-p
  have ha : a+t.card+1=n := by unfold a; omega
  have hsum : p+q=a := by unfold q p; omega
  have h₁ := wing_capacity s t hL hR hc ha (m:=p) (by unfold p; omega) false
    (fun i hi _ _ _ _ _ _ hx hy => sample_short (ht i hi) hx hy)
  have h₂ := wing_capacity s t hL hR hc ha (m:=q) (by unfold q p; omega) true
    (fun i hi _ _ _ _ _ _ hx hy => sample_short (ht i hi) hx hy)
  have hd := wing_disjoint s (b:=t.card) hsum ht
  have hsub : wing s L a t.card false p ∪ wing s L a t.card true q ⊆ s := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact ((mem_reach _ _).mp h).1
    · exact ((mem_reach _ _).mp h).1
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hd] at hle
  omega

end TwoWings


theorem diamond_flip {n : ℕ} {u v : ℤ} (h : Diamond n u v) : Diamond n v u := by
  unfold Diamond at *
  omega

def VHit (n : ℕ) (S : Finset Cell) (v u : ℤ) := Hit n S u v

def Sublegal (n : ℕ) (s t : Family) :=
  (∀ S ∈ s, AffineTrace (Hit n S)) ∧ (∀ S ∈ t, AffineTrace (VHit n S))

theorem split_legal {n : ℕ} {F : Family} (h : Legal n F) :
    ∃ s t : Family, s ∪ t = F ∧ Disjoint s t ∧ Sublegal n s t := by
  classical
  let r (S : Finset Cell) := AffineTrace (Hit n S)
  refine ⟨F.filter r,F.filter (fun i => ¬ r i),Finset.filter_union_filter_not_eq _ _,?_,?_,?_⟩
  · rw [disjoint_left]
    exact fun _ h₁ h₂ => (mem_filter.mp h₂).2 (mem_filter.mp h₁).2
  · exact fun _ hi => (mem_filter.mp hi).2
  · intro S hi
    obtain ⟨hs,hn⟩ := mem_filter.mp hi
    obtain ⟨A,B,hw⟩ := (h _ hs).2
    rcases norm_cases A B with hA|hB
    · exact (hn (aff_left hw hA)).elim
    · exact aff_right hw hB

theorem mixed_covers {n : ℕ} {F s t : Family} (hc : Covers n F) (he : s ∪ t = F) :
    ∀ u v, Diamond n u v →
      (∃ S ∈ s, Hit n S u v) ∨ (∃ S ∈ t, VHit n S v u) := by
  intro u v hd
  obtain ⟨S,hi,hw⟩ := hc _ _ hd
  rw [← he,mem_union] at hi
  rcases hi with hs|ht
  · exact Or.inl ⟨S,hs,hw⟩
  · exact Or.inr ⟨S,ht,hw⟩

theorem one_sided_width_bound {n : ℕ} {F s t : Family} (hc : Covers n F)
    (he : s ∪ t = F) (hd : Disjoint s t) (hn : Sublegal n s t)
    (hs : (∀ S ∈ s, ThinAt (n-1-t.card) (Hit n S)) ∨
      (∀ S ∈ t, ThinAt (n-1-s.card) (VHit n S))) :
    n - 1 ≤ F.card := by
  have hm := mixed_covers hc he
  rw [← he,card_union_of_disjoint hd]
  rcases hs with hl | hr
  · exact one_family_bound s t hn.1 hn.2 hm hl
  · rw [add_comm]
    exact one_family_bound t s hn.2 hn.1 (n:=n)
      (fun v u h => (hm u v (diamond_flip h)).symm) hr

theorem thin_by_slope {n : ℕ} {L : ℤ → ℤ → Prop} {a b : ℤ}
    (hb : ∀ u v, L u v → Diamond n u v)
    (ha : 0 < |a|) (hsmall : ((n:ℤ)-3) * |b| ≤ |a|)
    (hw : ∀ u v u' v', L u v → L u' v' → |a*(u-u')+b*(v-v')| < 2*|a|)
    (r : ℕ) : ThinAt r L := by
  intro x y x' y' hx hx' he he'
  by_contra! hbig
  have hx1 : 4 ≤ |x-x'| := by
    rw [abs_eq_max_neg] at hbig ⊢
    omega
  have hxy := (hb _ _ hx).1
  have hxy' := (hb _ _ hx').1
  have hy1 : |y-y'| ≤ 2*((n:ℤ)-3) := by
    simp only [abs_eq_max_neg] at hx1 hxy hxy' ⊢
    omega
  have hlo := mul_le_mul_of_nonneg_left hx1 ha.le
  have hhi := mul_le_mul_of_nonneg_left hy1 (abs_nonneg b)
  have hd := hw _ _ _ _ hx hx'
  have htri : |a*(x-x')| ≤ |a*(x-x')+b*(y-y')| + |b*(y-y')| := by
    simpa only [add_sub_cancel_right] using abs_sub (a*(x-x')+b*(y-y')) (b*(y-y'))
  rw [abs_mul, abs_mul] at htri
  linarith

def Regime (n : ℕ) (F : Family) (left : Bool) : Prop :=
  ∀ S ∈ F, S ⊆ Icc 1 n ×ˢ Icc 1 n ∧
    ∃ A B, Width n S A B ∧
      (if left then |A+B| = |A|+|B| → ((n:ℤ)-3)*|A-B| ≤ |A+B|
       else |A-B| = |A|+|B| → ((n:ℤ)-3)*|A+B| ≤ |A-B|)

theorem regime_bound {n : ℕ} {F : Family} {left : Bool}
    (hc : Covers n F) (hb : Regime n F left) :
    n - 1 ≤ F.card := by
  classical
  let good (S : Finset Cell) := AffineTrace (Hit n S) ∧
    (left = true → ∀ r, ThinAt r (Hit n S))
  let s := F.filter good
  let t := F.filter (fun S => ¬ good S)
  have ht (S) (hi : S ∈ t) : AffineTrace (VHit n S) ∧
      (left = false → ∀ r, ThinAt r (VHit n S)) := by
    obtain ⟨hs,hg⟩ := mem_filter.mp hi
    obtain ⟨hsub,A,B,hw,hcond⟩ := hb _ hs
    have onbd : ∀ x y, Hit n S x y → Diamond n x y := by
      rintro x y ⟨p,hp,rfl,rfl⟩
      exact to_diamond (hsub hp)
    rcases norm_cases A B with h₁|h₂
    · exfalso
      apply hg
      refine ⟨aff_left hw h₁,?_⟩
      intro he r
      simp only [he,↓reduceIte] at hcond
      apply thin_by_slope onbd (by rw [h₁]; exact hw.1) (hcond h₁) _ r
      intro x y x' y' w w'
      rw [h₁]
      exact (proj_width hw w w').1
    · refine ⟨aff_right hw h₂,?_⟩
      intro he r
      simp only [he,Bool.false_eq_true,↓reduceIte] at hcond
      apply thin_by_slope (L:=VHit n S) (n:=n)
        (fun v u h => diamond_flip (onbd u v h)) (by rw [h₂]; exact hw.1) (hcond h₂) _ r
      intro v u v' u' w w'
      rw [h₂,add_comm ((A-B)*(v-v'))]
      exact (proj_width hw w w').1
  have hs (S) (hi : S ∈ s) : good S := (mem_filter.mp hi).2
  apply one_sided_width_bound (s:=s) (t:=t) hc
  · exact filter_union_filter_not_eq _ _
  · rw [disjoint_left]
    exact fun _ h₁ h₂ => (mem_filter.mp h₂).2 (mem_filter.mp h₁).2
  · exact ⟨fun S hi => (hs S hi).1,fun S hi => (ht S hi).1⟩
  · rcases Bool.eq_false_or_eq_true left with hh|hh
    · exact Or.inl fun S hi => (hs S hi).2 hh _
    · exact Or.inr fun S hi => (ht S hi).2 hh _

def BothWide (n : ℕ) (s t : Family) : Prop :=
  (∃ S ∈ s, ¬ ThinAt (n-1-t.card) (Hit n S)) ∧
  (∃ S ∈ t, ¬ ThinAt (n-1-s.card) (VHit n S))

theorem residual_scope : H2 ↔
    ∀ n : ℕ, 3 ≤ n → ∀ F : Family, Covers n F → Legal n F →
      ∀ s t : Family, s ∪ t = F → Disjoint s t → Sublegal n s t →
        BothWide n s t → n - 1 ≤ F.card := by
  rw [exact_scope]
  constructor
  · exact fun h n hn F hc hf _ _ _ _ _ _ => h n hn F hc hf
  · intro h n hn F hc hf
    obtain ⟨s,t,he,hd,hs⟩ := split_legal hf
    by_contra! hbad
    have hw : ¬ ((∀ S ∈ s, ThinAt (n-1-t.card) (Hit n S)) ∨
        (∀ S ∈ t, ThinAt (n-1-s.card) (VHit n S))) :=
      fun h' => (not_le_of_gt hbad) (one_sided_width_bound hc he hd hs h')
    push Not at hw
    exact (not_le_of_gt hbad) (h n hn F hc hf s t he hd hs hw)

end Chess
