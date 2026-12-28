import Wings
import TwoChords

open Finset
namespace Chess
namespace PairCase

theorem positive_normal {L : ℤ → ℤ → Prop} (h : AffineTrace L) :
    ∃ a b : ℤ, 0 < a ∧ |b| ≤ a ∧
      ∀ x y X Y, L x y → L X Y → a*(X-x)+b*(Y-y)<2*a := by
  obtain ⟨a,b,ha,hb,hw⟩ := h
  rcases le_total a 0 with hneg|hpos
  · rw [abs_of_nonpos hneg] at ha hb
    refine ⟨-a,-b,ha,by rw [abs_neg]; exact hb,?_⟩
    intro x y X Y p q
    have hh := (abs_lt.mp (hw x y X Y p q).1).2
    rw [abs_of_nonpos hneg] at hh
    linarith
  · rw [abs_of_nonneg hpos] at ha hb
    refine ⟨a,b,ha,hb,?_⟩
    intro x y X Y p q
    have hh := (abs_lt.mp (hw X Y x y q p).1).2
    rw [abs_of_nonneg hpos] at hh
    exact hh

def fallMap (n : ℕ) (L : ℤ → ℤ → Prop) : Patch :=
  fun x y => L (x+y+1-n) (x-y)

def riseMap (n : ℕ) (L : ℤ → ℤ → Prop) : Patch :=
  fun x y => L (x-y) (x+y+1-n)

theorem down_of_affine {L : ℤ → ℤ → Prop} (n : ℕ) (h : AffineTrace L) :
    Falling (fallMap n L) := by
  obtain ⟨a,b,ha,hb,hw⟩ := positive_normal h
  rw [abs_le] at hb
  refine ⟨a+b,a-b,by omega,by omega,by omega,?_⟩
  intro x y X Y p q
  have := hw (x+y+1-n) (x-y) (X+Y+1-n) (X-Y) p q
  linarith

theorem up_of_affine {L : ℤ → ℤ → Prop} (n : ℕ) (h : AffineTrace L) :
    Rising (riseMap n L) := by
  obtain ⟨a,b,ha,hb,hw⟩ := positive_normal h
  rw [abs_le] at hb
  apply rising_of_width (a:=a+b) (b:=a-b) (by omega) (by omega)
  intro x y X Y p q
  have := hw (x-y) (x+y+1-n) (X-Y) (X+Y+1-n) p q
  linarith

variable {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (W : ι → Patch) (L : κ → Patch)

theorem one_steep {P : Patch} (hp : Steep P) (hd : Down s W)
    (hc : Blanket s W P P (s.card+2)) : False := by
  rcases ladder_or_strand s W P P (u:=0) (v:=0) (k:=s.card+1) (m:=1) hc
      (by omega) (by omega) (by omega) (by omega) with ⟨f,hf,h⟩|⟨_,_,hs⟩
  · have hle := hf 0 1 (by omega) (by omega)
    have p := (h 0 (by omega)).2
    have q := (h 1 (by omega)).2
    simp only [Along,or_self] at p q
    exact hp.skip p q (by omega) (by omega)
  · have := strand_bound _ _ hd hs
    omega

theorem min_three (n : ℕ) (hsize : s.card+t.card < n-1)
    (hd : Down s W) (hr : ∀ i ∈ t, Rising (L i))
    (hc : ∀ x y : ℤ, 0 ≤ x → x < n → 0 ≤ y → y < n →
      (∃ i ∈ s, W i x y) ∨ ∃ i ∈ t, L i x y) : 3 ≤ t.card := by
  classical
  by_contra! hbad
  have hcase : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 := by omega
  rcases hcase with h0|h1|h2
  · have hs : Strand s W (s.card+1) (fun j => j) (fun j => j) := by
      refine ⟨fun i j hij hj => ?_,?_⟩
      · dsimp only
        omega
      intro j hj
      rcases hc j j (by omega) (by omega) (by omega) (by omega) with hw|⟨i,hi,_⟩
      · exact hw
      · have := card_pos.mpr ⟨i,hi⟩
        omega
    have := strand_bound _ _ hd hs
    omega
  · obtain ⟨i,hi⟩ := card_eq_one.mp h1
    have board : Blanket s W (L i) (L i) (s.card+2) := by
      intro x y hx hx' hy hy'
      rcases hc x y hx (by omega) hy (by omega) with hw|⟨j,hj,h⟩
      · exact Or.inr (Or.inr hw)
      · rw [hi,mem_singleton] at hj
        exact Or.inl (hj ▸ h)
    rcases hr i (by simp [hi]) with hp|hp
    · exact one_steep _ _ hp hd board
    · exact one_steep _ _ hp (rotate s W hd) (transpose _ _ _ _ board)
  · obtain ⟨i,j,_,hij⟩ := card_eq_two.mp h2
    refine cannot_cover s W (L i) (L j) (hr i (by simp [hij])) (hr j (by simp [hij])) hd ?_
    intro x y hx hx' hy hy'
    rcases hc x y hx (by omega) hy (by omega) with hw|⟨k,hk,h⟩
    · exact Or.inr (Or.inr hw)
    rw [hij,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem min_three_of_cover {n : ℕ} {A : ι → ℤ → ℤ → Prop} {B : κ → ℤ → ℤ → Prop}
    (hsize : s.card+t.card < n-1) (hd : ∀ i ∈ s, AffineTrace (A i))
    (hr : ∀ i ∈ t, AffineTrace (B i))
    (hc : ∀ u v, Diamond n u v → (∃ i ∈ s, A i u v) ∨ (∃ i ∈ t, B i v u)) :
    3 ≤ t.card := by
  apply min_three s t (fun i => fallMap n (A i)) (fun i => riseMap n (B i)) n hsize
    (fun i hi => down_of_affine n (hd i hi)) (fun i hi => up_of_affine n (hr i hi))
  intro x y hx hx' hy hy'
  apply hc (x+y+1-n) (x-y)
  unfold Diamond
  simp only [abs_eq_max_neg]
  omega

end PairCase

theorem force_three_each {n : ℕ} {s t F : Family}
    (hc : Covers n F) (he : s ∪ t = F) (hd : Disjoint s t) (h : Sublegal n s t)
    (hb : F.card < n-1) : 3 ≤ s.card ∧ 3 ≤ t.card := by
  have heq := card_union_of_disjoint hd
  rw [he] at heq
  have hm := mixed_covers hc he
  exact ⟨PairCase.min_three_of_cover t s (n:=n) (by omega) h.2 h.1
    (fun v u h => (hm u v (diamond_flip h)).symm),
    PairCase.min_three_of_cover s t (n:=n) (by omega) h.1 h.2 hm⟩

theorem minority_two_bound {n : ℕ} {s t F : Family}
    (hc : Covers n F) (he : s ∪ t = F) (hd : Disjoint s t) (h : Sublegal n s t)
    (hm : s.card ≤ 2 ∨ t.card ≤ 2) : n-1 ≤ F.card := by
  by_contra! hb
  have := force_three_each hc he hd h hb
  omega

end Chess
