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

namespace PairCase

abbrev Patch := ℤ → ℤ → Prop

def swap (P : Patch) (x y : ℤ) := P y x

def shift (P : Patch) (x y : ℤ) := P (x+1) (y+1)

structure Steep (P : Patch) : Prop where
  ord : ∀ x y X Y, P x y → P X Y → y < Y → x ≤ X
  ran : ∀ x y X Y, P x y → P X Y → y ≤ Y → X-Y ≤ x-y+1

def Rising (P : Patch) : Prop := Steep P ∨ Steep (swap P)

def Falling (P : Patch) : Prop :=
  ∃ c d : ℤ, 0 ≤ c ∧ 0 ≤ d ∧ 0 < c+d ∧
    ∀ x y X Y, P x y → P X Y → c*(X-x)+d*(Y-y) < c+d

theorem steep_of_width {P : Patch} {a b : ℤ} (hb : 0 ≤ b) (ha : b ≤ a)
    (hw : ∀ x y X Y, P x y → P X Y → a*(X-x)-b*(Y-y) < a+b) : Steep P := by
  constructor
  · intro x y X Y p q h
    by_contra! hbad
    have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ x-X by omega) (hb.trans ha)
    have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ Y-y by omega) hb
    linarith [hw X Y x y q p]
  · intro x y X Y p q h
    by_contra! hbad
    have h₁ := mul_le_mul_of_nonneg_left (show Y-y+2 ≤ X-x by omega) (hb.trans ha)
    have h₂ := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h)
    linarith [hw x y X Y p q]

theorem rising_of_width {P : Patch} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : ∀ x y X Y, P x y → P X Y → a*(X-x)-b*(Y-y) < a+b) : Rising P := by
  rcases le_total b a with h|h
  · exact Or.inl (steep_of_width hb h hw)
  · right
    apply steep_of_width ha h
    intro x y X Y p q
    linarith [hw Y X y x q p]

theorem Rising.swap {P : Patch} (hp : Rising P) : Rising (swap P) := hp.symm

theorem Steep.shift {P : Patch} (hp : Steep P) : Steep (shift P) := by
  constructor
  · intro x y X Y p q h
    have := hp.ord (x+1) (y+1) (X+1) (Y+1) p q (by omega)
    omega
  · intro x y X Y p q h
    have := hp.ran (x+1) (y+1) (X+1) (Y+1) p q (by omega)
    omega

theorem Rising.shift {P : Patch} (hp : Rising P) : Rising (shift P) := by
  rcases hp with h|h
  · exact Or.inl h.shift
  · exact Or.inr h.shift

theorem Falling.swap {P : Patch} (hp : Falling P) : Falling (swap P) := by
  obtain ⟨c,d,hc,hd,hp,h⟩ := hp
  refine ⟨d,c,hd,hc,by omega,?_⟩
  intro x y X Y p q
  linarith [h y x Y X p q]

theorem Falling.shift {P : Patch} (hp : Falling P) : Falling (shift P) := by
  obtain ⟨c,d,hc,hd,hp,h⟩ := hp
  refine ⟨c,d,hc,hd,hp,?_⟩
  intro x y X Y p q
  simpa using h (x+1) (y+1) (X+1) (Y+1) p q

theorem Falling.anti {P : Patch} (h : Falling P) {x y X Y : ℤ}
    (p : P x y) (q : P X Y) (hx : x < X) (hy : y < Y) : False := by
  obtain ⟨c,d,hc,hd,_,hw⟩ := h
  have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ X-x by omega) hc
  have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ Y-y by omega) hd
  linarith [hw _ _ _ _ p q]

theorem Falling.corner {P : Patch} (h : Falling P) (h₁ : P 0 1) (h₂ : P 0 4)
    {x y : ℤ} (hp : P x y) (hx : 2 ≤ x) (hy : 0 ≤ y) : False := by
  obtain ⟨c,d,hc,hd,_,hw⟩ := h
  have h₃ := mul_le_mul_of_nonneg_left hx hc
  have h₄ := mul_nonneg hd hy
  linarith [hw _ _ _ _ h₁ h₂,hw _ _ _ _ h₁ hp]

theorem Steep.skip {P : Patch} (h : Steep P)
    {x y X Y : ℤ} (p : P x y) (q : P X Y) (hy : y ≤ Y) (hd : x-y+2 ≤ X-Y) : False := by
  have := h.ran x y X Y p q hy
  omega

theorem Steep.other_order {P : Patch} (h : Steep (swap P)) {x y X Y : ℤ}
    (p : P x y) (q : P X Y) (hy : y < Y) : x ≤ X := by
  by_contra! hbad
  have := h.ord Y X y x q p hbad
  omega

section Chains

variable {ι : Type} (s : Finset ι) (W : ι → Patch) (P Q : Patch)

def Blanket (N : ℤ) : Prop :=
  ∀ x y : ℤ, 0 ≤ x → x ≤ N → 0 ≤ y → y ≤ N → P x y ∨ Q x y ∨ ∃ i ∈ s, W i x y

def Down : Prop := ∀ i ∈ s, Falling (W i)

def Strand (k : ℕ) (X Y : ℕ → ℤ) : Prop :=
  (∀ i j, i < j → j < k → X i < X j ∧ Y i < Y j) ∧
    ∀ i, i < k → ∃ r ∈ s, W r (X i) (Y i)

theorem strand_bound {k : ℕ} {X Y : ℕ → ℤ}
    (hd : Down s W) (h : Strand s W k X Y) : k ≤ s.card := by
  classical
  by_cases hk : k = 0
  · omega
  obtain ⟨v,_,_⟩ := h.2 0 (by omega)
  have aux (j : ℕ) : ∃ i, j < k → i ∈ s ∧ W i (X j) (Y j) := by
    by_cases hj : j < k
    · obtain ⟨i,hi,hw⟩ := h.2 j hj
      exact ⟨i,fun _ => ⟨hi,hw⟩⟩
    · exact ⟨v,fun hn => (hj hn).elim⟩
  choose e he using aux
  have hmap : Set.MapsTo e ↑(range k) ↑s :=
    fun j hj => (he j (mem_range.mp hj)).1
  have no (i j : ℕ) (hij : i < j) (hj : j < k) (eq : e i = e j) : False := by
    obtain ⟨hi,wi⟩ := he i (by omega)
    have wj := (he j hj).2
    rw [← eq] at wj
    exact (hd _ hi).anti wi wj (h.1 _ _ hij hj).1 (h.1 _ _ hij hj).2
  have hinj : Set.InjOn e ↑(range k) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (no i j hlt (mem_range.mp hj) eq).elim
    · exact heq
    · exact (no j i hgt (mem_range.mp hi) eq.symm).elim
  simpa using card_le_card_of_injOn e hmap hinj

theorem strand_all (hd : Down s W) {X Y : ℕ → ℤ} (h : Strand s W s.card X Y)
    {i : ι} (hi : i ∈ s) : ∃ k, k < s.card ∧ W i (X k) (Y k) := by
  classical
  by_contra hp
  have hs : Strand (s.erase i) W s.card X Y := by
    refine ⟨h.1,?_⟩
    intro j hj
    obtain ⟨r,hr,hw⟩ := h.2 j hj
    refine ⟨r,mem_erase.mpr ⟨?_,hr⟩,hw⟩
    rintro rfl
    exact hp ⟨j,hj,hw⟩
  have hh := strand_bound _ W (fun _ hx => hd _ (mem_of_mem_erase hx)) hs
  exact (not_le_of_gt (card_erase_lt_of_mem hi)) hh


def Ladder (W : ℕ → ℕ → Prop) (n j : ℕ) :=
  ∃ f : ℕ → ℕ, (∀ i k, i ≤ k → k < j → f i ≤ f k) ∧
    ∀ i, i < j → f i < n ∧ W i (f i)

theorem grid_alternative {n m : ℕ} (W : ℕ → ℕ → Prop) :
    Ladder W n (m+1) ∨
      ∃ g : ℕ → ℕ, Monotone g ∧ (∀ x, g x ≤ m) ∧ ∀ x, x < n → ¬ W (g x) x := by
  classical
  by_cases h : Ladder W n (m+1)
  · exact Or.inl h
  right
  let pool (x : ℕ) := (range (m+1)).filter (fun j => Ladder W (x+1) j)
  have non (x : ℕ) : (pool x).Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),fun _ => 0,?_,?_⟩⟩
    · intro i k hi hk
      omega
    · intro i hi
      omega
  let g (x : ℕ) := (pool x).max' (non x)
  have gm (x : ℕ) : g x ≤ m ∧ Ladder W (x+1) (g x) := by
    have hx : g x ∈ pool x := max'_mem _ (non x)
    obtain ⟨hp,hw⟩ := mem_filter.mp hx
    exact ⟨Nat.le_of_lt_succ (mem_range.mp hp),hw⟩
  have up (j x : ℕ) (hj : j ≤ m) (hw : Ladder W (x+1) j) : j ≤ g x :=
    le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hw⟩)
  have mono {a b j : ℕ} (hab : a ≤ b) (hh : Ladder W a j) : Ladder W b j := by
    obtain ⟨f,hf,he⟩ := hh
    exact ⟨f,hf,fun i hi => ⟨lt_of_lt_of_le (he i hi).1 hab,(he i hi).2⟩⟩
  refine ⟨g,?_,fun x => (gm x).1,?_⟩
  · intro i j hij
    exact up _ _ (gm i).1 (mono (by omega) (gm i).2)
  · intro x hx hw
    obtain ⟨hg,f,hf,hr⟩ := gm x
    have hh : Ladder W (x+1) (g x+1) := by
      let v (j : ℕ) := if j = g x then x else f j
      refine ⟨v,?_,?_⟩
      · intro i j hij hj
        unfold v
        by_cases hj' : j = g x
        · rw [if_pos hj']
          split
          · exact le_rfl
          · exact Nat.le_of_lt_succ (hr _ (by omega)).1
        · rw [if_neg hj',if_neg (show i ≠ g x by omega)]
          exact hf _ _ hij (by omega)
      · intro i hi
        unfold v
        split
        · rename_i eq
          rw [eq]
          exact ⟨by omega,hw⟩
        · exact hr _ (by omega)
    by_cases he : g x = m
    · rw [he] at hh
      exact h (mono hx hh)
    · have := up _ x (by omega : g x+1 ≤ m) hh
      omega

def Along (p q : Patch) (u v : ℤ) (j i : ℕ) :=
  p (i+u+2*(j:ℤ)) (i+v) ∨ q (i+u+2*(j:ℤ)) (i+v)

theorem ladder_or_strand {N u v : ℤ} {k m : ℕ}
    (hc : Blanket s W P Q N)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : u+2*m+k ≤ N+1) (hb' : v+k ≤ N+1) :
    Ladder (Along P Q u v) k (m+1) ∨
    ∃ X : ℕ → ℤ, (∀ i, i+u ≤ X i) ∧ Strand s W k X (fun i => i+v) := by
  rcases grid_alternative (n:=k) (m:=m) (Along P Q u v) with h|⟨g,hm,hmax,hfree⟩
  · exact Or.inl h
  right
  refine ⟨fun i => i+u+2*(g i:ℤ), ?_, ?_, ?_⟩
  · intro i
    dsimp only
    omega
  · intro i j hij hj
    have := hm hij.le
    dsimp only
    omega
  · intro i hi
    have := hmax i
    have h := hc (i+u+2*(g i:ℤ)) (i+v) (by omega) (by omega) (by omega) (by omega)
    rcases h with hp|hq|hw
    · exact (hfree i hi (Or.inl hp)).elim
    · exact (hfree i hi (Or.inr hq)).elim
    · exact hw

theorem tower {u v : ℤ} {m : ℕ}
    (hd : Down s W) (hc : Blanket s W P Q (s.card+3))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : u+2*m ≤ 3) (hb' : v ≤ 3) :
    Ladder (Along P Q u v) (s.card+1) (m+1) := by
  rcases ladder_or_strand s W P Q (u:=u) (v:=v) (k:=s.card+1) (m:=m) hc
      hu hv (by omega) (by omega) with h|⟨_,_,h⟩
  · exact h
  · have := strand_bound _ _ hd h
    omega

theorem diagonal_contact {u v : ℤ}
    (hd : Down s W) (hc : Blanket s W P Q (s.card+3))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : u ≤ 3) (hb' : v ≤ 3) :
    ∃ i : ℕ, i ≤ s.card ∧ (P (i+u) (i+v) ∨ Q (i+u) (i+v)) := by
  obtain ⟨f,_,h⟩ := tower s W P Q (u:=u) (v:=v) (m:=0) hd hc hu hv (by omega) hb'
  obtain ⟨hi,he⟩ := h 0 (by omega)
  exact ⟨f 0,by omega,by simpa [Along] using he⟩

theorem two_contacts {u v : ℤ}
    (hd : Down s W) (hc : Blanket s W P Q (s.card+3))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : u ≤ 1) (hb' : v ≤ 3) :
    ∃ i j : ℕ, i ≤ j ∧ j ≤ s.card ∧
      (P (i+u) (i+v) ∨ Q (i+u) (i+v)) ∧
      (P (j+u+2) (j+v) ∨ Q (j+u+2) (j+v)) := by
  obtain ⟨f,hf,h⟩ := tower s W P Q (u:=u) (v:=v) (m:=1) hd hc hu hv (by omega) hb'
  obtain ⟨_,e₁⟩ := h 0 (by omega)
  obtain ⟨hj,e₂⟩ := h 1 (by omega)
  exact ⟨_,_,hf 0 1 (by omega) (by omega),by omega,
    by simpa [Along] using e₁,by simpa [Along] using e₂⟩


theorem opposite_strands
    (hp : Steep P) (hq : Steep Q) (h0 : P 0 0) (hc : Blanket s W P Q (s.card+3)) :
    (∃ X : ℕ → ℤ, (∀ i, i+2 ≤ X i) ∧ Strand s W s.card X (fun i => i+0)) ∧
    (∃ X : ℕ → ℤ, (∀ i, i+0 ≤ X i) ∧ Strand s W s.card X (fun i => i+4)) := by
  constructor
  · rcases ladder_or_strand s W P Q (u:=2) (v:=0) (k:=s.card) (m:=1) hc
        (by omega) (by omega) (by omega) (by omega) with ⟨f,hf,h⟩|ok
    · have he := hf 0 1 (by omega) (by omega)
      have hx := (h 0 (by omega)).2
      have hy := (h 1 (by omega)).2
      unfold Along at hx hy
      exfalso
      rcases hx with px|qx
      · exact hp.skip h0 px (by omega) (by omega)
      rcases hy with py|qy
      · exact hp.skip h0 py (by omega) (by omega)
      · exact hq.skip qx qy (by omega) (by omega)
    · exact ok
  · rcases ladder_or_strand s W P Q (u:=0) (v:=4) (k:=s.card) (m:=2) hc
        (by omega) (by omega) (by omega) (by omega) with ⟨f,hf,h⟩|ok
    · have he := hf 0 1 (by omega) (by omega)
      have he' := hf 1 2 (by omega) (by omega)
      have hx := (h 0 (by omega)).2
      have hy := (h 1 (by omega)).2
      have hz := (h 2 (by omega)).2
      unfold Along at hx hy hz
      exfalso
      rcases hx with px|qx <;> rcases hy with py|qy <;> rcases hz with pz|qz <;>
        first
        | exact hp.skip px py (by omega) (by omega)
        | exact hp.skip px pz (by omega) (by omega)
        | exact hp.skip py pz (by omega) (by omega)
        | exact hq.skip qx qy (by omega) (by omega)
        | exact hq.skip qx qz (by omega) (by omega)
        | exact hq.skip qy qz (by omega) (by omega)
    · exact ok

theorem steep_pair (hp : Steep P) (hq : Steep Q) (h0 : P 0 0)
    (hd : Down s W) (hc : Blanket s W P Q (s.card+3)) : False := by
  obtain ⟨i,_,hi⟩ := diagonal_contact s W P Q (u:=3) (v:=0) hd hc
    (by omega) (by omega) (by omega) (by omega)
  have qi := hi.resolve_left (fun p => hp.skip h0 p (by omega) (by omega))
  have nq : ¬ Q 0 1 := by
    intro h
    have h1 := hq.ord _ _ _ _ qi h
    have h2 := hq.ran _ _ _ _ h qi
    omega
  have np : ¬ P 0 1 := by
    intro h
    obtain ⟨j,k,hjk,_,hl,hr⟩ := two_contacts s W P Q (u:=1) (v:=0) hd hc
      (by omega) (by omega) (by omega) (by omega)
    have noP {a b : ℤ} (hxy : 0 ≤ b) (hx : b+1 ≤ a) : ¬ P a b := by
      intro hp'
      have ht := hp.ord _ _ _ _ hp' h
      have ht' := hp.ran _ _ _ _ h hp'
      omega
    have hqj := hl.resolve_left (noP (by omega) (by omega))
    have hqk := hr.resolve_left (noP (by omega) (by omega))
    exact hq.skip hqj hqk (by omega) (by omega)
  obtain ⟨r,hr,hp₁⟩ := ((hc 0 1 (by omega) (by omega) (by omega) (by omega)).resolve_left np).resolve_left nq
  obtain ⟨⟨f,hf,sf⟩,⟨g,hg,sg⟩⟩ := opposite_strands s W P Q hp hq h0 hc
  obtain ⟨j,_,hj⟩ := strand_all s W hd sf hr
  obtain ⟨k,_,hk⟩ := strand_all s W hd sg hr
  have down := hd r hr
  have hneg := hg k
  have no : ¬ 0 < g k := fun h => down.anti hp₁ hk h (by omega)
  have h₃ : g k = 0 := by omega
  have h₄ : k = 0 := by omega
  rw [h₃,h₄] at hk
  norm_num at hk
  have := hf j
  exact down.corner hp₁ hk hj (by omega) (by omega)


theorem rotate (hd : Down s W) : Down s (fun i => swap (W i)) :=
  fun _ hi => (hd _ hi).swap

theorem transpose {N : ℤ} (h : Blanket s W P Q N) :
    Blanket s (fun i => swap (W i)) (swap P) (swap Q) N :=
  fun x y a b c d => h y x c d a b

theorem interchange {N : ℤ} (h : Blanket s W P Q N) : Blanket s W Q P N := by
  intro x y a b c d
  rcases h x y a b c d with hp|hq|h'
  · exact Or.inr (Or.inl hp)
  · exact Or.inl hq
  · exact Or.inr (Or.inr h')

theorem mixed_diagonal (hp : Steep P) (hq : Steep (swap Q))
    (h0 : Q 0 0) (hN : Q (s.card+3) (s.card+3))
    (hd : Down s W) (hc : Blanket s W P Q (s.card+3)) : False := by
  obtain ⟨i,j,hij,hj,hi,hi'⟩ := two_contacts s W P Q (u:=1) (v:=0) hd hc
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨k,l,hkl,hl,hk,hk'⟩ := two_contacts s W P Q (u:=0) (v:=3) hd hc
    (by omega) (by omega) (by omega) (by omega)
  have pj := hi'.resolve_right (fun h => hq.skip (x:=j+0) (y:=j+1+2)
      (X:=(s.card:ℤ)+3) (Y:=(s.card:ℤ)+3) h hN (by omega) (by omega))
  have pk := hk.resolve_right (fun h => hq.skip (x:=0) (y:=0)
      (X:=k+3) (Y:=k+0) h0 h (by omega) (by omega))
  have qi := hi.resolve_left (fun h => hp.skip h pj (by omega) (by omega))
  have ql := hk'.resolve_left (fun h => hp.skip pk h (by omega) (by omega))
  have hjk : j < k+3 := by
    by_contra! h'
    exact hp.skip pk pj (by omega) (by omega)
  have hle := Steep.other_order hq qi ql (by omega)
  exact hq.skip (x:=i+0) (y:=i+1) (X:=l+3) (Y:=l+0+2) qi ql hle (by omega)

theorem mixed_pair (hp : Steep P) (hq : Steep (swap Q))
    (h0 : P 0 0 ∨ Q 0 0)
    (hN : P (s.card+3) (s.card+3) ∨ Q (s.card+3) (s.card+3))
    (hd : Down s W) (hc : Blanket s W P Q (s.card+3)) : False := by
  rcases h0 with hP|hQ <;> rcases hN with hN₁|hN₂
  · exact mixed_diagonal s (fun i => swap (W i)) (swap Q) (swap P) hq hp hP hN₁
      (rotate _ _ hd) (transpose _ _ _ _ (interchange _ _ _ _ hc))
  · obtain ⟨i,hi,e⟩ := diagonal_contact s W P Q (u:=3) (v:=0) hd hc
      (by omega) (by omega) (by omega) (by omega)
    rcases e with p|q
    · exact hp.skip hP p (by omega) (by omega)
    · exact hq.skip (x:=i+0) (y:=i+3) (X:=(s.card:ℤ)+3) (Y:=(s.card:ℤ)+3)
        q hN₂ (by omega) (by omega)
  · obtain ⟨i,hi,e⟩ := diagonal_contact s W P Q (u:=0) (v:=3) hd hc
      (by omega) (by omega) (by omega) (by omega)
    rcases e with p|q
    · exact hp.skip p hN₁ (by omega) (by omega)
    · exact hq.skip (x:=0) (y:=0) (X:=i+3) (Y:=i+0) hQ q (by omega) (by omega)
  · exact mixed_diagonal s W P Q hp hq hQ hN₂ hd hc

theorem corners_forbid (hp : Rising P) (hq : Rising Q)
    (h0 : P 0 0 ∨ Q 0 0)
    (hN : P (s.card+3) (s.card+3) ∨ Q (s.card+3) (s.card+3))
    (hd : Down s W) (hc : Blanket s W P Q (s.card+3)) : False := by
  rcases hp with hp|hp <;> rcases hq with hq|hq
  · rcases h0 with p|q
    · exact steep_pair s W P Q hp hq p hd hc
    · exact steep_pair s W Q P hq hp q hd (interchange _ _ _ _ hc)
  · exact mixed_pair s W P Q hp hq h0 hN hd hc
  · exact mixed_pair s W Q P hq hp h0.symm hN.symm hd (interchange _ _ _ _ hc)
  · rcases h0 with p|q
    · exact steep_pair s (fun i => swap (W i)) (swap P) (swap Q) hp hq p
        (rotate _ _ hd) (transpose _ _ _ _ hc)
    · exact steep_pair s (fun i => swap (W i)) (swap Q) (swap P) hq hp q
        (rotate _ _ hd) (transpose _ _ _ _ (interchange _ _ _ _ hc))

theorem cannot_cover (hp : Rising P) (hq : Rising Q)
    (hd : Down s W) (hc : Blanket s W P Q (s.card+3)) : False := by
  classical
  induction s using Finset.strongInductionOn generalizing P Q W with
  | _ s ih =>
    apply corners_forbid s W P Q hp hq _ _ hd hc
    · rcases hc 0 0 (by omega) (by omega) (by omega) (by omega) with p | q | ⟨i,hi,wi⟩
      · exact Or.inl p
      · exact Or.inr q
      exfalso
      have hh := Finset.card_erase_add_one hi
      refine ih (s.erase i) (erase_ssubset hi) (fun j => shift (W j)) (shift P) (shift Q)
        hp.shift hq.shift (fun _ he => (hd _ (mem_of_mem_erase he)).shift) ?_
      intro x y hx hx' hy hy'
      rcases hc (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
        with p | q | ⟨j,hj,wj⟩
      · exact Or.inl p
      · exact Or.inr (Or.inl q)
      · have hne : j ≠ i := by
          rintro rfl
          exact (hd _ hi).anti wi wj (by omega) (by omega)
        exact Or.inr (Or.inr ⟨j,mem_erase.mpr ⟨hne,hj⟩,wj⟩)
    · rcases hc (s.card+3) (s.card+3) (by omega) le_rfl (by omega) le_rfl with p | q | ⟨i,hi,wi⟩
      · exact Or.inl p
      · exact Or.inr q
      exfalso
      have hh := Finset.card_erase_add_one hi
      refine ih (s.erase i) (erase_ssubset hi) W P Q hp hq
        (fun _ he => hd _ (mem_of_mem_erase he)) ?_
      intro x y hx hx' hy hy'
      rcases hc x y hx (by omega) hy (by omega) with p | q | ⟨j,hj,wj⟩
      · exact Or.inl p
      · exact Or.inr (Or.inl q)
      · have hne : j ≠ i := by
          rintro rfl
          exact (hd _ hi).anti wj wi (by omega) (by omega)
        exact Or.inr (Or.inr ⟨j,mem_erase.mpr ⟨hne,hj⟩,wj⟩)

end Chains
end PairCase
end Chess
