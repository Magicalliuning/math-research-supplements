import ShadowBlocks
import Mathlib.Data.Finset.Sort

/-!
# Counting profiles in concentric rectangles

In each rectangle we first use the VC hypothesis to bound the number
of occupied profiles. We then assign them different d-profiles in
the same rectangle, coordinatewise below their respective sources.
-/

namespace VCShadow.Blocks

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {X Y : Finset α}
variable {p q u v d m : ℕ} {K : Finset (ℕ × ℕ)}

def rect (K : Finset (ℕ × ℕ)) (p q u v : ℕ) : Finset (ℕ × ℕ) :=
  K.filter (fun P => u ≤ P.1 ∧ P.1 + u ≤ p ∧ v ≤ P.2 ∧ P.2 + v ≤ q)

theorem rect_iff {P : ℕ × ℕ} : P ∈ rect K p q u v ↔
    P ∈ K ∧ u ≤ P.1 ∧ P.1 + u ≤ p ∧ v ≤ P.2 ∧ P.2 + v ≤ q :=
  mem_filter

theorem ac_first (h : IsAntichain (· ≤ ·) (K : Set (ℕ × ℕ))) :
    Set.InjOn Prod.fst (K : Set (ℕ × ℕ)) := by
  intro P hp Q hq he
  by_contra hn
  rcases le_total P.2 Q.2 with hl | hl
  · exact h hp hq hn ⟨he.le, hl⟩
  · exact h hq hp (Ne.symm hn) ⟨he.ge, hl⟩

theorem ac_second (h : IsAntichain (· ≤ ·) (K : Set (ℕ × ℕ)))
    {P Q : ℕ × ℕ} (hp : P ∈ K) (hq : Q ∈ K) (hl : P.1 < Q.1) : Q.2 < P.2 := by
  by_contra! hn
  exact h hp hq (fun he => hl.ne (congrArg Prod.fst he)) ⟨hl.le, hn⟩

theorem step_bound {f : Fin m → ℕ} (h : StrictMono f) (i j : Fin m) (hl : i ≤ j) :
    f i + j.val ≤ f j + i.val := by
  generalize he : j.val = k
  induction k generalizing j with
  | zero =>
    have hij : i = j := by omega
    subst j
    omega
  | succ k ih =>
    by_cases hij : i = j
    · subst j; omega
    let t : Fin m := ⟨k, by omega⟩
    have ht : t.val = k := rfl
    have h1 := ih t (by omega) ht
    have h2 := h (show t < j by omega)
    omega

theorem enumerate (h : IsAntichain (· ≤ ·) (K : Set (ℕ × ℕ)))
    (hm : (rect K p q u v).card = m) :
    ∃ f : Fin m → ℕ × ℕ, StrictMono (fun i => (f i).1) ∧
      ∀ i, f i ∈ rect K p q u v ∧ u + i.val ≤ (f i).1 ∧
      (f i).1 + u + (m-1-i.val) ≤ p := by
  let R := rect K p q u v
  have hinj : Set.InjOn Prod.fst (R : Set (ℕ × ℕ)) :=
    (ac_first h).mono (show (R : Set (ℕ × ℕ)) ⊆ K from fun _ hp => (rect_iff.mp hp).1)
  have hmr : (R.image Prod.fst).card = m := (card_image_of_injOn hinj).trans hm
  let g := (R.image Prod.fst).orderEmbOfFin hmr
  have hp (i : Fin m) := mem_image.mp ((R.image Prod.fst).orderEmbOfFin_mem hmr i)
  choose f hf hfg using hp
  have hmono : StrictMono (fun i => (f i).1) := by
    intro i j hij
    change (f i).1 < (f j).1
    rw [hfg i, hfg j]
    exact g.strictMono hij
  refine ⟨f, hmono, ?_⟩
  intro i
  have hi := i.isLt
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨m - 1, by omega⟩
  have ha : a.val = 0 := rfl
  have hb : b.val = m - 1 := rfl
  have h1 := (rect_iff.mp (hf a)).2.1
  have h2 := (rect_iff.mp (hf b)).2.2.1
  have h3 := step_bound hmono a i (by omega)
  have h4 := step_bound hmono i b (by omega)
  exact ⟨hf i, by omega, by omega⟩

theorem System.rect_vc (h : System F X Y) (hac : IsAC F) (hvc : F.vcDim ≤ d)
    (hm : (rect (grid F X Y) X.card Y.card u v).card = m) (hm0 : 0 < m) :
    u + (m-1) + v ≤ d := by
  obtain ⟨f, _, hf⟩ := enumerate (h.grid_ac hac) hm
  let i : Fin m := ⟨0, hm0⟩
  obtain ⟨hpi, hlo, hhi⟩ := hf i
  have hi : i.val = 0 := rfl
  have hb := (rect_iff.mp hpi).2.2.2
  refine h.box hvc (by omega : u + (m - 1) ≤ X.card) (by omega : v ≤ Y.card) ?_
  intro s hs t ht
  let j : Fin m := ⟨s-u, by omega⟩
  have hj : j.val = s-u := rfl
  obtain ⟨hpj, hlj, hhj⟩ := hf j
  obtain ⟨hp, _, _, hlow, hupp⟩ := rect_iff.mp hpj
  exact ⟨f j, hp, by omega, by omega, by omega, by omega⟩

theorem System.rect_le (h : System F X Y) (hac : IsAC F) (hvc : F.vcDim ≤ d)
    (hl : Large d F) (u v : ℕ) :
    (rect (grid F X Y) X.card Y.card u v).card ≤
      (rect (grid (shadow d F) X Y) X.card Y.card u v).card := by
  let R := rect (grid F X Y) X.card Y.card u v
  let m := R.card
  change m ≤ _
  by_cases hm : 0 < m
  · have hd := h.rect_vc hac hvc (u := u) (v := v) (m := m) rfl hm
    obtain ⟨f, hmono, hf⟩ := enumerate (h.grid_ac hac) (u := u) (v := v) (m := m)
      (p := X.card) (q := Y.card) rfl
    let k := fun i : Fin m => max (u + i.val) (d - (f i).2)
    have hmem (i : Fin m) :
        (k i,d-k i) ∈ rect (grid (shadow d F) X Y) X.card Y.card u v := by
      obtain ⟨hr, hi, _⟩ := hf i
      obtain ⟨hp, _, hx, hy, hy'⟩ := rect_iff.mp hr
      have htot := h.grid_large hl hp
      have hk : k i = max (u + i.val) (d - (f i).2) := rfl
      exact rect_iff.mpr ⟨h.lower_profile hp (by omega) (by omega) (by omega),
        by omega, by omega, by omega, by omega⟩
    have hmono' : StrictMono k := by
      intro i j hij
      have hi := (rect_iff.mp (hf i).1).1
      have hj := (rect_iff.mp (hf j).1).1
      have hlt := ac_second (h.grid_ac hac) hi hj (hmono hij)
      unfold k
      omega
    have hh := card_le_card_of_injOn (s := univ)
      (t := rect (grid (shadow d F) X Y) X.card Y.card u v)
      (fun i : Fin m => (k i,d-k i))
      (fun i _ => hmem i) (fun _ _ _ _ he => hmono'.injective (congrArg Prod.fst he))
    simpa using hh
  · exact le_trans (Nat.le_of_not_gt hm) (Nat.zero_le _)

end VCShadow.Blocks
