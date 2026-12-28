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


section Windows

variable {ι : Type} (s : Finset ι) (c : ι → ℤ)

def slot (z : ℤ) (j : ℕ) : ℤ := 2 * (j : ℤ) - s.card + z

def below (t : ℤ) : Finset ι := s.filter fun i => c i ≤ t

theorem below_mono {x y : ℤ} (h : x ≤ y) : below s c x ⊆ below s c y := by
  intro i hi
  rw [below, mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans h⟩

theorem found (z : ℤ) : ∃ j : ℕ, (below s c (slot s z j + 1)).card ≤ j :=
  ⟨s.card, Finset.card_filter_le _ _⟩

noncomputable def cut (z : ℤ) : ℕ := Nat.find (found s c z)

theorem cut_ok (z : ℤ) :
    (below s c (slot s z (cut s c z) + 1)).card ≤ cut s c z :=
  Nat.find_spec (found s c z)

theorem cut_bound (z : ℤ) : cut s c z ≤ s.card :=
  Nat.find_min' (found s c z) (Finset.card_filter_le _ _)

theorem cut_mono : Monotone (cut s c) := by
  intro x y h
  refine Nat.find_min' (found s c x) ?_
  refine le_trans (Finset.card_le_card (below_mono s c ?_)) (cut_ok s c y)
  unfold slot
  omega

theorem cut_lower (z : ℤ) :
    cut s c (z-1) ≤ (below s c (slot s z (cut s c (z-1)) - 2)).card := by
  by_cases hz : cut s c (z-1) = 0
  · rw [hz]; exact Nat.zero_le _
  let j := cut s c (z-1) - 1
  have hj : j < cut s c (z-1) := by unfold j; omega
  have hlt : ¬ (below s c (slot s (z-1) j + 1)).card ≤ j :=
    Nat.find_min (found s c (z-1)) hj
  have he : slot s (z-1) j + 1 = slot s z (cut s c (z-1)) - 2 := by
    unfold slot j
    omega
  rw [he] at hlt
  unfold j at hlt
  omega

noncomputable def window (z : ℤ) : Finset ℕ := Icc (cut s c (z-1)) (cut s c z)

noncomputable def available [DecidableEq ι] (z : ℤ) : Finset ι :=
  below s c (slot s z (cut s c z) + 1) \ below s c (slot s z (cut s c (z-1)) - 2)

theorem available_lt [DecidableEq ι] (z : ℤ) :
    (available s c z).card < (window s c z).card := by
  have hm := cut_mono s c (show z-1 ≤ z by omega)
  have hs : below s c (slot s z (cut s c (z-1)) - 2) ⊆
      below s c (slot s z (cut s c z) + 1) := by
    apply below_mono
    unfold slot
    omega
  have hf := card_sdiff_add_card_eq_card hs
  have h₁ := cut_ok s c z
  have h₂ := cut_lower s c z
  rw [available, window, Nat.card_Icc]
  omega

theorem in_available [DecidableEq ι] {z : ℤ} {j : ℕ} (hj : j ∈ window s c z)
    {i : ι} (hi : i ∈ s) (hw : |slot s z j - c i| ≤ 1) :
    i ∈ available s c z := by
  rw [window, mem_Icc] at hj
  rw [abs_le] at hw
  rw [available, mem_sdiff, below, mem_filter, below, mem_filter]
  unfold slot at *
  exact ⟨⟨hi,by omega⟩,fun h => by omega⟩

theorem missing_when_flat {z : ℤ} (he : cut s c (z-1) = cut s c z) {i : ι}
    (hi : i ∈ s) : ¬ |slot s z (cut s c z) - c i| ≤ 1 := by
  classical
  intro hw
  have hm : cut s c z ∈ window s c z := by
    rw [window, mem_Icc, he]
    exact ⟨le_rfl, le_rfl⟩
  have hpos := card_pos.mpr ⟨i, in_available s c hm hi hw⟩
  have hlt := available_lt s c z
  rw [window, Nat.card_Icc, he] at hlt
  omega

theorem slot_radius {j : ℕ} (hj : j ≤ s.card) (z : ℤ) :
    |slot s z j| ≤ (s.card : ℤ) + |z| := by
  unfold slot
  simp only [abs_eq_max_neg]
  omega

def Tight (t : ℕ) : Prop :=
  t ≤ cut s c (-1) ∧ cut s c 0 + t ≤ s.card

theorem radius_shrinks {t : ℕ} (ht : Tight s c t) {j : ℕ} (hj : j ∈ window s c 0) :
    |slot s 0 j| ≤ (s.card : ℤ) - 2 * t := by
  rw [window, mem_Icc, zero_sub] at hj
  rcases ht with ⟨h₀,h₁⟩
  rw [abs_le]
  unfold slot
  omega

end Windows


section Complement

variable {ι : Type} (s : Finset ι) (c : ι → ℤ)

theorem missing_slot (z : ℤ) (he : cut s c (z-1) = cut s c z) :
    ∃ u : ℤ, |u| ≤ (s.card : ℤ) + |z| ∧ (u + s.card - z) % 2 = 0 ∧
      ∀ i ∈ s, ¬ |u - c i| ≤ 1 := by
  refine ⟨slot s z (cut s c z), slot_radius s (cut_bound s c z) z, ?_, ?_⟩
  · unfold slot
    omega
  · intro i hi
    exact missing_when_flat s c he hi

theorem absent_in_window (R : ι → ℤ → Prop)
    (hs : ∀ i ∈ s, ∀ u, R i u → |u - c i| ≤ 1)
    (hu : ∀ i ∈ s, ∀ u v, R i u → R i v → u = v)
    (z : ℤ) : ∃ j ∈ window s c z, ∀ i ∈ s, ¬ R i (slot s z j) := by
  classical
  by_contra h
  push Not at h
  have h1 : ∀ j : ℕ, ∃ i : ι, j ∈ window s c z → i ∈ s ∧ R i (slot s z j) := by
    have hne : (window s c z).Nonempty := by
      exact nonempty_Icc.mpr (cut_mono s c (by omega))
    obtain ⟨j₀,hj₀⟩ := hne
    obtain ⟨i₀,hi₀,_⟩ := h j₀ hj₀
    intro j
    by_cases hj : j ∈ window s c z
    · obtain ⟨i,hi,hr⟩ := h j hj
      exact ⟨i,fun _ => ⟨hi,hr⟩⟩
    · exact ⟨i₀,fun hx => (hj hx).elim⟩
  let f (j : ℕ) := Classical.choose (h1 j)
  have hf {j : ℕ} (hj : j ∈ window s c z) : f j ∈ s ∧ R (f j) (slot s z j) :=
    Classical.choose_spec (h1 j) hj
  have hmap : Set.MapsTo f ↑(window s c z) ↑(available s c z) := by
    intro j hj
    obtain ⟨hi,hr⟩ := hf hj
    exact in_available s c hj hi (hs _ hi _ hr)
  obtain ⟨j,hj,k,hk,hne,he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (available_lt s c z) hmap
  have ha := hf hj
  have hb := hf hk
  rw [← he] at hb
  have := hu (f j) ha.1 _ _ ha.2 hb.2
  unfold slot at this
  omega

def Centered (s : Finset ι) (c : ι → ℤ) (R : ι → ℤ → ℤ → Prop) : Prop :=
  (∀ i ∈ s, ∀ x y, R i x y → |x - c i| ≤ 1) ∧
  ∀ i ∈ s, ∀ x x' y, R i x y → R i x' y → x = x'

theorem window_force {κ : Type} {n : ℕ} {t : Finset κ} {d : κ → ℤ}
    {L : ι → ℤ → ℤ → Prop} {R : κ → ℤ → ℤ → Prop}
    (hl : Centered s c L) (hr : Centered t d R)
    (h : ∀ u v, Diamond n u v → (∃ i ∈ s, L i u v) ∨ (∃ j ∈ t, R j v u))
    {k : ℕ} (ht : Tight t d k)
    (z : ℤ) (hz : |z| ≤ (n:ℤ) - 1 - s.card - t.card + 2 * k)
    (hp : (z + s.card + t.card + n - 1) % 2 = 0) :
    cut s c (z-1) < cut s c z := by
  have hm := cut_mono s c (show z-1 ≤ z by omega)
  by_contra hbad
  obtain ⟨u,hu,heu,hs⟩ := missing_slot s c z (by omega)
  obtain ⟨j,hj,hj'⟩ := absent_in_window t d (fun i v => R i v u)
    (fun i hi v hv => hr.1 i hi v u hv)
    (fun i hi v v' hv hv' => hr.2 i hi v v' u hv hv') 0
  have hv := radius_shrinks t d ht hj
  have hev : (slot t 0 j + t.card) % 2 = 0 := by unfold slot; omega
  have hg : Diamond n u (slot t 0 j) := by
    unfold Diamond
    constructor <;> omega
  rcases h u _ hg with ⟨i,hi,hp'⟩ | ⟨i,hi,hp'⟩
  · exact hs i hi (hl.1 i hi _ _ hp')
  · exact hj' i hi hp'

theorem count_steps {δ : ℤ} (hδ : 0 < δ) (k : ℕ)
    (h : ∀ (z : ℤ), |z| ≤ δ + 2 * k → (z-δ) % 2 = 0 →
      cut s c (z-1) < cut s c z) :
    Tight s c (k+1) := by
  have haux : ∀ j : ℕ, j ≤ k+1 →
      j ≤ cut s c (-1) - cut s c (-δ-2*j+1) ∧
      cut s c 0 + j ≤ cut s c (δ+2*j-2) ∨ j = 0 := by
    intro j
    induction j with
    | zero => exact fun _ => Or.inr rfl
    | succ j ih =>
      intro hj
      have hneg := h (-δ-2*j) (by rw [abs_le]; omega) (by omega)
      have hpos := h (δ+2*j) (by rw [abs_le]; omega) (by omega)
      have hle := cut_mono s c (show -δ-2*j ≤ -δ-2*j+1 by omega)
      have hre := cut_mono s c (show δ+2*j-2 ≤ δ+2*j-1 by omega)
      have hlast := cut_mono s c (show -δ-2*j ≤ -1 by omega)
      have hfirst := cut_mono s c (show 0 ≤ δ+2*j-1 by omega)
      rw [show -δ-2*((j+1:ℕ):ℤ)+1 = -δ-2*j-1 by omega,
          show δ+2*((j+1:ℕ):ℤ)-2 = δ+2*j by omega]
      left
      rcases ih (by omega) with ⟨hl,hr⟩|he
      · constructor <;> omega
      · constructor <;> omega
  have hm := haux (k+1) le_rfl
  have hb := cut_bound s c (δ+2*((k+1:ℕ):ℤ)-2)
  unfold Tight
  omega

end Complement


theorem diamond_flip {n : ℕ} {u v : ℤ} (h : Diamond n u v) : Diamond n v u := by
  unfold Diamond at *
  omega

theorem centered_bound {ι κ : Type} {s : Finset ι} {t : Finset κ}
    {c : ι → ℤ} {d : κ → ℤ} {n : ℕ}
    {L : ι → ℤ → ℤ → Prop} {R : κ → ℤ → ℤ → Prop}
    (hl : Centered s c L) (hr : Centered t d R)
    (h : ∀ u v, Diamond n u v → (∃ i ∈ s, L i u v) ∨ (∃ j ∈ t, R j v u)) :
    n - 1 ≤ s.card + t.card := by
  by_contra hb
  have hδ : 0 < (n:ℤ) - 1 - s.card - t.card := by omega
  have ht : ∀ k, Tight s c k ∧ Tight t d k := by
    intro k
    induction k with
    | zero =>
      exact ⟨⟨Nat.zero_le _, cut_bound s c 0⟩, ⟨Nat.zero_le _, cut_bound t d 0⟩⟩
    | succ k ih =>
      constructor
      · apply count_steps s c hδ k
        intro z hz hp
        exact window_force s c hl hr h ih.2 z hz (by omega)
      · apply count_steps t d hδ k
        intro z hz hp
        exact window_force t d hr hl (fun v u hd => (h u v (diamond_flip hd)).symm)
          ih.1 z (by omega) (by omega)
  have h₁ := (ht (s.card+1)).1.1
  have h₂ := cut_bound s c (-1)
  omega

def ShortU (n : ℕ) (S : Finset Cell) : Prop :=
  (∃ A B, Width n S A B ∧ |A+B| = |A|+|B|) ∧
  ∃ c : ℤ, ∀ p ∈ S, |U n p - c| ≤ 1

def ShortV (n : ℕ) (S : Finset Cell) : Prop :=
  (∃ A B, Width n S A B ∧ |A-B| = |A|+|B|) ∧
  ∃ c : ℤ, ∀ p ∈ S, |V p - c| ≤ 1

def Short (n : ℕ) (F : Family) : Prop := ∀ S ∈ F, ShortU n S ∨ ShortV n S

theorem choose_centers {ι : Type} (s : Finset ι) (f : ι → ℤ → Prop)
    (hf : ∀ i ∈ s, ∃ z, f i z) : ∃ c : ι → ℤ, ∀ i ∈ s, f i (c i) := by
  classical
  have h : ∀ i, ∃ z, i ∈ s → f i z := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨z,hz⟩ := hf i hi
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun hi' => (hi hi').elim⟩
  exact ⟨fun i => Classical.choose (h i), fun i hi => Classical.choose_spec (h i) hi⟩

theorem short_bound {n : ℕ} {F : Family} (hc : Covers n F) (hs : Short n F) :
    n - 1 ≤ F.card := by
  classical
  let s := F.filter (ShortU n)
  let t := F.filter (fun S => ¬ ShortU n S)
  have h₁ (S) (hi : S ∈ s) : ShortU n S := (mem_filter.mp hi).2
  have h₂ (S) (hi : S ∈ t) : ShortV n S :=
    (hs S (mem_filter.mp hi).1).resolve_left (mem_filter.mp hi).2
  obtain ⟨c,hc'⟩ := choose_centers s (fun S z => ∀ p ∈ S, |U n p - z| ≤ 1)
    (fun S hi => (h₁ S hi).2)
  obtain ⟨d,hd'⟩ := choose_centers t (fun S z => ∀ p ∈ S, |V p - z| ≤ 1)
    (fun S hi => (h₂ S hi).2)
  have hL : Centered s c (Hit n) := by
    constructor
    · rintro S hi u v ⟨p,hp,rfl,rfl⟩
      exact hc' S hi p hp
    · intro S hi u u' v hw hw'
      obtain ⟨A,B,hn,hA⟩ := (h₁ S hi).1
      exact unique_left hn hA hw hw'
  have hR : Centered t d (fun S v u => Hit n S u v) := by
    constructor
    · rintro S hi v u ⟨p,hp,rfl,rfl⟩
      exact hd' S hi p hp
    · intro S hi v v' u hw hw'
      obtain ⟨A,B,hn,hB⟩ := (h₂ S hi).1
      exact unique_right hn hB hw hw'
  have hcard : s.card + t.card = F.card := Finset.card_filter_add_card_filter_not _
  rw [← hcard]
  apply centered_bound hL hR
  intro u v h
  obtain ⟨S,hi,hw⟩ := hc u v h
  by_cases hS : ShortU n S
  · exact Or.inl ⟨S,mem_filter.mpr ⟨hi,hS⟩,hw⟩
  · exact Or.inr ⟨S,mem_filter.mpr ⟨hi,hS⟩,hw⟩

theorem remaining_scope : H2 ↔
    ∀ (n : ℕ), 3 ≤ n → ∀ F : Family, Covers n F → Legal n F →
      (∃ S ∈ F, ¬ ShortU n S ∧ ¬ ShortV n S) → n - 1 ≤ F.card := by
  rw [exact_scope]
  constructor
  · exact fun h n hn F hc hf _ => h n hn F hc hf
  · intro h n hn F hc hf
    by_cases hs : Short n F
    · exact short_bound hc hs
    · unfold Short at hs
      push Not at hs
      exact h n hn F hc hf hs

#print axioms Chess.exact_scope
#print axioms Chess.unique_left
#print axioms Chess.unique_right
#print axioms Chess.centered_bound
#print axioms Chess.short_bound
#print axioms Chess.remaining_scope
end Chess

