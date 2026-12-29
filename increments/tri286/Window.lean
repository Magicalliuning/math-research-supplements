import Trace

/-! Exact covering cannot persist over the first sixty labels starting with
the earliest lower value. Fourteen steps are examined. Future collisions
are checked out to the largest label a successful bounded scan can propose. -/
namespace Tri286.Search
open OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

def RowAt (r : ℕ → ℕ) (j x : ℕ) := ∃ i, i+j < r i ∧ r i=x+j
def FarAt (r : ℕ → ℕ) (j x : ℕ) := ∃ i, i+j < r i ∧ 2*r i=x+2*j+i

def ExactAt (r : ℕ → ℕ) (j x : ℕ) : Prop :=
  (if x+j < r x then (1:ℕ) else 0) = (if RowAt r j x then 1 else 0) +
    (if FarAt r j x then 1 else 0) + (if entry j x 0 < 2 then 1 else 0)

variable {s : History} {j z t x : ℕ} {r : ℕ → ℕ} {lo : List ℕ}

lemma disjoint (h : ExactAt r j x) (hr : RowAt r j x) (hf : FarAt r j x) : False := by
  unfold ExactAt at h
  rw [if_pos hr,if_pos hf] at h
  split_ifs at h <;> omega

lemma exact_demand (h : Tracks s r j z t) (l : Listed lo 2 j (z+t))
    (e : ExactAt r j (z+t)) :
    demand s t lo = if z+t+j < r (z+t) then 1 else 0 := by
  have a₁ : t ∈ s.rows ↔ RowAt r j (z+t) := by
    rw [h.rows]
    constructor
    · rintro ⟨i,hi,hm,he⟩
      exact ⟨i,by omega,by omega⟩
    rintro ⟨i,hi,he⟩
    exact ⟨i,by omega,by omega,by omega⟩
  have a₂ : t ∈ s.ends ↔ FarAt r j (z+t) := by
    rw [h.ends]
    constructor
    · rintro ⟨i,hi,hm,he⟩
      exact ⟨i,by omega,by omega⟩
    rintro ⟨i,hi,he⟩
    exact ⟨i,by omega,by omega,by omega⟩
  unfold ExactAt at e
  rw [e]
  have b (u : Bool) : u.toNat = if u then 1 else 0 := by cases u <;> rfl
  simp only [demand,b]
  simp [a₁,a₂,l 0]

lemma scan_le (ok : ℕ → Bool) (f b : ℕ) : scan ok f b ≤ b+f := by
  induction f generalizing b with
  | zero => simp [scan]
  | succ f ih =>
    rw [scan]
    split
    · omega
    have := ih (b+1)
    omega

lemma high_sound (hr : rays 2 r) (h : Tracks s r j z t) (l : Listed lo 2 j (z+t))
    (start : entry j z 0 < 2) (ht : t < 14)
    (miss : r (z+t) ≠ z+t+j)
    (perfect : ∀ x, z ≤ x → x < z+60 → ExactAt r j x)
    (f : History → Bool) (hf : ∀ s', Tracks s' r j z (t+1) → f s'=true) :
    high s t lo f=true := by
  have initial_ok : (t == 0 && !(lo.contains 0)) = false := by
    by_cases ht' : t=0
    · subst t
      have : 0 ∈ lo := (l 0).mpr (by simpa using start)
      simp [this]
    simp [ht']
  have dem := exact_demand h l (perfect (z+t) (by omega) (by omega))
  unfold high
  rw [initial_ok,dem]
  rcases lt_or_gt_of_ne miss with neg|pos
  · simpa [not_lt.mpr neg.le] using hf s (h.skip neg)
  simp only [if_pos pos,Bool.false_eq_true,if_false,beq_iff_eq,one_ne_zero,if_true]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le pos.le
  have hp : 0<d := by omega
  by_cases hcap : d < 24
  swap
  · obtain ⟨a,b⟩ := picked hr h l hd
    have := scan_le (free s t lo) 24 0
    have eq : scan (free s t lo) 24 0=24 := by
      rcases scan_first a b 24 0 (Nat.zero_le _) with u|u <;> omega
    simp [chooseAt,eq]
  have e₁ : t+d ∉ s.ends := by
    intro he
    obtain ⟨i,hi,_,eq⟩ := (h.ends _).mp he
    exact disjoint (perfect (z+t+d) (by omega) (by omega))
      ⟨z+t,pos,by omega⟩ ⟨i,by omega,by omega⟩
  have e₂ : t+2*d ∉ s.rows := by
    intro he
    obtain ⟨i,hi,_,eq⟩ := (h.rows _).mp he
    exact disjoint (perfect (z+t+2*d) (by omega) (by omega))
      ⟨i,by omega,by omega⟩ ⟨z+t,pos,by omega⟩
  apply choose_sound hr h l hd
  simp [e₁,e₂,hp.ne',hf _ (h.add hd)]

lemma before {v : ℕ} (hv : v ≤ 2) (hr : rays v r)
    (first : ∀ i < z, 2 ≤ entry j i 0)
    (miss : ∀ i < z, r i ≠ i+j) (i : ℕ) (hi : i < z) : r i < i+j := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_contra! hn
    have hp := miss i hi
    have ht : v ≤ a ((i+j)*(i+j)+i) := by simpa [entry] using hv.trans (first i hi)
    obtain ⟨u,hu,he⟩ := earlier_Y r hr (i+j) i (by omega) (by omega) ht
    have := ih u (by omega) (by omega)
    omega

lemma window_loss (hr : rays 2 r) (start : entry j z 0 < 2)
    (first : ∀ i < z, 2 ≤ entry j i 0)
    (miss : ∀ i < z+14, r i ≠ i+j) :
    ∃ x, z ≤ x ∧ x < z+60 ∧ ¬ ExactAt r j x := by
  by_contra! perfect
  choose r₀ h₀ using fun i => actual_left_rays i 0
  choose r₁ h₁ using fun i => actual_left_rays i 1
  have run (n t : ℕ) (ht : t+n=14) (a b c : History)
      (ha : Tracks a r₀ j z t) (hb : Tracks b r₁ j z t) (hc : Tracks c r j z t) :
      survives n t a b c=true := by
    induction n generalizing t a b c with
    | zero => rfl
    | succ n ih =>
      rw [survives]
      apply lower_sound (v:=0) h₀ ha (by intro d; simp)
      intro a' lo ha' hla
      apply lower_sound (v:=1) h₁ hb hla
      intro b' lo' hb' hlb
      apply high_sound hr hc hlb start (by omega) (miss _ (by omega)) perfect
      intro c' hc'
      exact ih _ (by omega) _ _ _ ha' hb' hc'
  have low {v : ℕ} {g : ℕ → ℕ} (hv : v<2) (hg : rays v g) : ∀ i < z, g i ≠ i+j := by
    intro i hi eq
    have := (at_entry hg i j 0).mpr (by omega)
    have := first i hi
    omega
  have a₀ := initial (before (by decide : 0 ≤ 2) h₀ first (low (by decide : 0 < 2) h₀))
  have a₁ := initial (before (by decide : 1 ≤ 2) h₁ first (low (by decide : 1 < 2) h₁))
  have a₂ := initial (before le_rfl hr first (fun i hi => miss i (by omega)))
  have he := run 14 0 rfl empty empty empty a₀ a₁ a₂
  rw [no_survivor] at he
  contradiction

end Tri286.Search
