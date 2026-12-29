import OMAReductions.R_oeis_a286297_R1_H2_R1
import Search

/-! Relating the search state to actual greedy marks on the rays i = row + column.
The columns of interest are -(j+d), d ≥ 0. Offset t is measured from ray z. -/
namespace Tri286.Search
open OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

def rays (v : ℕ) (r : ℕ → ℕ) : Prop := ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v

noncomputable def entry (j i d : ℕ) : ℕ := a ((i+j+d)*(i+j+d)+i)

structure Tracks (s : History) (r : ℕ → ℕ) (j z t : ℕ) : Prop where
  cols : ∀ d, d ∈ s.cols ↔ ∃ i < z+t, r i=i+j+d
  rows : ∀ u, u ∈ s.rows ↔ ∃ i < z+t, i+j ≤ r i ∧ r i=z+j+u
  ends : ∀ u, u ∈ s.ends ↔ ∃ i < z+t, i+j ≤ r i ∧ 2*r i=z+2*j+u+i

def Listed (lo : List ℕ) (v j x : ℕ) := ∀ d, d ∈ lo ↔ entry j x d < v

variable {s : History} {j z t d v x : ℕ} {r : ℕ → ℕ} {lo : List ℕ}

lemma initial (h : ∀ i < z, r i < i+j) : Tracks empty r j z 0 := by
  constructor <;> intro p <;> simp only [empty,List.not_mem_nil,add_zero,false_iff] <;>
    rintro ⟨i,hi,he⟩ <;> have := h i hi <;> omega

lemma Tracks.skip (h : Tracks s r j z t) (hn : r (z+t) < z+t+j) :
    Tracks s r j z (t+1) := by
  constructor
  · intro p
    rw [h.cols]
    constructor <;> rintro ⟨i,hi,he⟩
    · exact ⟨i,by omega,he⟩
    have : i ≠ z+t := by rintro rfl; omega
    exact ⟨i,by omega,he⟩
  · intro p
    rw [h.rows]
    constructor <;> rintro ⟨i,hi,hm,he⟩
    · exact ⟨i,by omega,hm,he⟩
    have : i ≠ z+t := by rintro rfl; omega
    exact ⟨i,by omega,hm,he⟩
  · intro p
    rw [h.ends]
    constructor <;> rintro ⟨i,hi,hm,he⟩
    · exact ⟨i,by omega,hm,he⟩
    have : i ≠ z+t := by rintro rfl; omega
    exact ⟨i,by omega,hm,he⟩

lemma Tracks.add (h : Tracks s r j z t) (hn : r (z+t) = z+t+j+d) :
    Tracks (put s t d) r j z (t+1) := by
  constructor
  · intro p
    simp only [put,List.mem_cons,h.cols]
    constructor
    · rintro (rfl|⟨i,hi,he⟩)
      · exact ⟨z+t,by omega,hn⟩
      exact ⟨i,by omega,he⟩
    rintro ⟨i,hi,he⟩
    by_cases e : i=z+t
    · subst i
      left; omega
    exact Or.inr ⟨i,by omega,he⟩
  · intro p
    simp only [put,List.mem_cons,h.rows]
    constructor
    · rintro (rfl|⟨i,hi,hm,he⟩)
      · exact ⟨z+t,by omega,by omega,by omega⟩
      exact ⟨i,by omega,hm,he⟩
    rintro ⟨i,hi,hm,he⟩
    by_cases e : i=z+t
    · subst i
      left; omega
    exact Or.inr ⟨i,by omega,hm,he⟩
  · intro p
    simp only [put,List.mem_cons,h.ends]
    constructor
    · rintro (rfl|⟨i,hi,hm,he⟩)
      · exact ⟨z+t,by omega,by omega,by omega⟩
      exact ⟨i,by omega,hm,he⟩
    rintro ⟨i,hi,hm,he⟩
    by_cases e : i=z+t
    · subst i
      left; omega
    exact Or.inr ⟨i,by omega,hm,he⟩

lemma at_entry (hr : rays v r) (x j d : ℕ) : entry j x d = v ↔ r x=x+j+d := by
  constructor
  · intro he
    exact actual_left_injective (hr x).1 (by omega) ((hr x).2.trans he.symm)
  intro h
  unfold entry
  rw [← h]
  exact (hr x).2

lemma picked (hr : rays v r) (h : Tracks s r j z t) (l : Listed lo v j (z+t))
    (e : r (z+t)=z+t+j+d) :
    free s t lo d = true ∧ ∀ b < d, free s t lo b = false := by
  constructor
  · have e₁ : d ∉ s.cols := by
      intro hd
      obtain ⟨i,hi,he⟩ := (h.cols d).mp hd
      exact hi.ne (projection_inj_Y r hr _ _ (Or.inl (by omega)))
    have e₂ : t+d ∉ s.rows := by
      intro hd
      obtain ⟨i,hi,_,he⟩ := (h.rows _).mp hd
      exact hi.ne (row_inj_Y r hr (by omega))
    have e₃ : t+2*d ∉ s.ends := by
      intro hd
      obtain ⟨i,hi,_,he⟩ := (h.ends _).mp hd
      exact hi.ne (projection_inj_Y r hr _ _ (Or.inr (by omega)))
    have e₄ : d ∉ lo := fun hd => (l d).mp hd |>.ne ((at_entry hr _ _ _).mpr e)
    simp [free,e₁,e₂,e₃,e₄]
  intro b hb
  by_cases hlow : b ∈ lo
  · simp [free,hlow]
  have hl := le_of_not_gt (mt (l b).mpr hlow)
  obtain ⟨i,hi,he⟩ := earlier_Y r hr (z+t+j+b) (z+t) (by omega) (by omega) hl
  have hi' : i < z+t := by omega
  rcases he with he|he|he
  · have hm := (h.rows (t+b)).mpr ⟨i,hi',by omega,by omega⟩
    simp [free,hm]
  · have hm := (h.cols b).mpr ⟨i,hi',by omega⟩
    simp [free,hm]
  have hm := (h.ends (t+2*b)).mpr ⟨i,hi',by omega,by omega⟩
  simp [free,hm]

lemma scan_first {ok : ℕ → Bool} (hd : ok d = true) (h : ∀ b < d, ok b = false)
    (f b : ℕ) (hb : b ≤ d) : scan ok f b = d ∨ scan ok f b = b+f := by
  induction f generalizing b with
  | zero => right; simp [scan]
  | succ f ih =>
    by_cases he : b=d
    · subst b
      simp [scan,hd]
    rw [scan,if_neg (by rw [h b (by omega)]; decide)]
    rcases ih (b+1) (by omega) with e|e <;> omega

lemma choose_sound (hr : rays v r) (h : Tracks s r j z t) (l : Listed lo v j (z+t))
    (e : r (z+t)=z+t+j+d) (f : ℕ → Bool) (hf : f d=true) :
    chooseAt s t lo f=true := by
  obtain ⟨ha,hb⟩ := picked hr h l e
  rcases scan_first ha hb 24 0 (Nat.zero_le _) with u|u
  · simp [chooseAt,u,hf]
  simp [chooseAt,u]

lemma lower_sound (hr : rays v r) (h : Tracks s r j z t) (l : Listed lo v j (z+t))
    (f : History → List ℕ → Bool)
    (hf : ∀ s' lo', Tracks s' r j z (t+1) → Listed lo' (v+1) j (z+t) → f s' lo'=true) :
    lower s t lo f=true := by
  rw [lower,Bool.or_eq_true]
  rcases lt_or_ge (r (z+t)) (z+t+j) with hn|hn
  · left
    apply hf _ _ (h.skip hn)
    intro b
    rw [l]
    have he : entry j (z+t) b ≠ v := fun he => by
      have := (at_entry hr _ _ _).mp he
      omega
    omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hn
  right
  apply choose_sound hr h l hd
  apply hf _ _ (h.add hd)
  intro b
  rw [List.mem_cons,l]
  have he := at_entry hr (z+t) j b
  omega

end Tri286.Search
