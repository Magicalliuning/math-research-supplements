import Blocks
import Mathlib.Data.Fintype.Card

/-!
Repetition gaps and finite continuation tests for ternary square shifts.
Liuning Peng (@Magicalliuning), with OpenAI Codex.
-/

namespace Squares
open DenseGap
abbrev Word := List ℕ

def copies (b : Word) : ℕ → Word
  | 0 => []
  | i+1 => copies b i ++ b

theorem copies_len (b : Word) (i : ℕ) : (copies b i).length=i*b.length := by
  induction i with
  | zero => simp [copies]
  | succ i ih => simp [copies,ih,add_mul]

theorem copies_add (b : Word) (i j : ℕ) :
    copies b (i+j)=copies b i++copies b j := by
  induction j with
  | zero => simp [copies]
  | succ j ih => rw [←Nat.add_assoc,copies,ih,copies,List.append_assoc]

def pump (p b q : Word) (m : ℕ) := p++copies b m++q

theorem spacing {p b q : Word} {m t : ℕ} (hb : 0<b.length) (ht : 0<t)
    (h : Good (pump p b q (m+2*t))) (g : Good (pump p b q m)) :
    m≤t ∧ (m=t → p.length=q.length+1) := by
  have hh := h
  unfold pump at h hh g
  rw [copies_add,←List.append_assoc] at h
  rw [add_comm m,copies_add,←List.append_assoc,List.append_assoc (p++_)] at hh
  have he : (copies b (2*t)).length=2*(t*b.length) := by rw [copies_len,mul_assoc]
  have hs : 0<t*b.length := Nat.mul_pos ht hb
  have ha := deletion hs he h g
  have hg : Good (p++(copies b m++q)) := by rwa [←List.append_assoc]
  have hc := deletion hs he hh hg
  simp only [List.length_append,copies_len] at ha hc
  constructor
  · by_contra! hn
    have := Nat.mul_lt_mul_of_pos_right hn hb
    omega
  · intro hm
    subst t
    omega

theorem gap {p b q : Word} {m n : ℕ} (hb : 0<b.length)
    (h : Good (pump p b q n)) (g : Good (pump p b q m))
    (hle : m<n) (hs : m%2=n%2) :
    3*m≤n ∧ (3*m=n → p.length=q.length+1) := by
  obtain ⟨t,ht,hmt⟩ : ∃ t, 0<t ∧ n=m+2*t := ⟨(n-m)/2,by omega,by omega⟩
  rw [hmt] at h
  have hh := spacing hb ht h g
  exact ⟨by omega, fun he => hh.2 (by omega)⟩

end Squares

namespace Squares
open DenseGap

variable {A : Word → Prop} {p b q w : Word}
variable {σ : Type} {read : Word → σ}

def Sound (A : Word → Prop) := ∀ w, A w → Good w

/-- Equality of summaries preserves acceptance under every continuation. -/
def Exact (A : Word → Prop) {σ : Type} (read : Word → σ) :=
  ∀ p v, read p=read v → ∀ q, A (p++q) ↔ A (v++q)

theorem witness (hs : Sound A) (hw : A (p++q)) (hb : 0<b.length) :
    ∃ i : ℕ, i≤3 ∧ A (pump p b q i) ∧ ¬A (pump p b q (i+1)) := by
  by_contra hn
  have step (i : ℕ) (hi : i≤3) (he : A (pump p b q i)) : A (pump p b q (i+1)) := by
    by_contra h
    exact hn ⟨i,hi,he,h⟩
  have h0 : A (pump p b q 0) := by simpa [pump,copies] using hw
  have h2 := step 1 (by decide) (step 0 (by decide) h0)
  have h4 := step 3 (by decide) (step 2 (by decide) h2)
  have := gap hb (hs _ h4) (hs _ h2) (by decide) (by decide)
  omega

theorem strict (hs : Sound A) (hw : A (p++q)) (hb : 0<b.length) :
    ∃ r : Word, r.length≤q.length+3*b.length ∧ A (p++r) ∧ ¬A (p++b++r) := by
  obtain ⟨i,hi,ha,hc⟩ := witness hs hw hb
  refine ⟨copies b i++q,?_,?_,?_⟩
  · rw [List.length_append,copies_len]
    have := Nat.mul_le_mul_right b.length hi
    omega
  · rwa [←List.append_assoc]
  · unfold pump at hc
    rw [add_comm i,copies_add,show copies b 1=b by simp [copies]] at hc
    simpa only [List.append_assoc] using hc

theorem distinct (hs : Sound A) (he : Exact A read)
    (hw : A (p++q)) (hb : 0<b.length) : read p≠read (p++b) := by
  intro hh
  obtain ⟨r,_,hr,hn⟩ := strict hs hw hb
  exact hn ((he _ _ hh r).mp hr)

theorem unequal (hs : Sound A) (he : Exact A read)
    (hw : A w) {i j : ℕ} (hi : i<j) (hj : j≤w.length) :
    read (w.take i)≠read (w.take j) := by
  let b := (w.take j).drop i
  have hb : 0<b.length := by unfold b;rw [List.length_drop,List.length_take];omega
  have hu : A (w.take i++w.drop i) := by rwa [List.take_append_drop]
  have ht : w.take i++b=w.take j := by
    have hh := List.take_append_drop i (w.take j)
    rwa [List.take_take,min_eq_left hi.le] at hh
  rw [←ht]
  exact distinct hs he hu hb

theorem injective (hs : Sound A) (he : Exact A read) (hw : A w) :
    Function.Injective (fun i : Fin (w.length+1) => read (w.take i.val)) := by
  intro i j hij
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (unequal hs he hw h (by omega) hij).elim
  · exact Fin.ext h
  · exact (unequal hs he hw h (by omega) hij.symm).elim

theorem finite_bound [Fintype σ] (hs : Sound A) (he : Exact A read)
    (hw : A w) : w.length+2≤Fintype.card σ := by
  have hn : ¬Function.Surjective (fun i : Fin (w.length+1) => read (w.take i.val)) := by
    intro h
    obtain ⟨i,hi⟩ := h (read [2])
    have hp : A (w.take i.val++w.drop i.val) := by rwa [List.take_append_drop]
    have hh := hs _ ((he _ _ hi (w.drop i.val)).mp hp)
    have := hh.2.2.1 2 (by simp)
    omega
  have ht := Fintype.card_lt_of_injective_not_surjective _ (injective hs he hw) hn
  rw [Fintype.card_fin] at ht
  omega

theorem bounded_check [Fintype σ] (hs : Sound A) (he : Exact A read) :
    (∀ w, ¬A w) ↔ (∀ w, w.length+2≤Fintype.card σ → ¬A w) := by
  constructor
  · exact fun h w _ => h w
  · exact fun h w hw => h w (finite_bound hs he hw) hw

theorem no_survivors [Fintype σ] (hs : Sound A) (he : Exact A read)
    (frontier : ℕ → Word) (hg : ∀ i, (frontier i).length<(frontier (i+1)).length) :
    ¬∀ i, ∃ q, A (frontier i++q) := by
  intro h
  have h1 (i : ℕ) : i≤(frontier i).length := by
    induction i with
    | zero => omega
    | succ i ih => have := hg i;omega
  obtain ⟨q,hq⟩ := h (Fintype.card σ)
  have ht := finite_bound hs he hq
  rw [List.length_append] at ht
  have := h1 (Fintype.card σ)
  omega

def Candidate (w : Word) : Prop :=
  10<w.length ∧ w.getLast?=some 1 ∧ (∀ d∈w, d≤1) ∧
    (∀ (p : ℕ) (v : Word), p.Prime → w≠(List.replicate p v).flatten) ∧
    IsSquare (Nat.ofDigits 3 w) ∧ IsSquare (Nat.ofDigits 3 (w.map (·+1)))

theorem candidate_sound : Sound Candidate := by
  rintro v ⟨hl,ht,hd,_,_,hy⟩
  exact ⟨by omega,ht,hd,hy⟩

/-- The covering language may keep false positives for the original square
provided it never errs on the shifted square and the digit and size restrictions. -/
theorem finite_reduction [Fintype σ] (hs : Sound A) (he : Exact A read)
    (cover : ∀ w, Candidate w → A w) :
    (∀ w : Word, 10<w.length → w.getLast?=some 1 → (∀ d∈w,d≤1) →
      (∀ (p : ℕ) (v : Word), p.Prime → w≠(List.replicate p v).flatten) →
      IsSquare (Nat.ofDigits 3 w) → ¬ IsSquare (Nat.ofDigits 3 (w.map (·+1)))) ↔
    ∀ w, w.length+2≤Fintype.card σ → ¬Candidate w := by
  constructor
  · rintro h v _ ⟨hl,ht,hd,hp,hx,hy⟩
    exact h v hl ht hd hp hx hy
  · intro h v hl ht hd hp hx hy
    have hv : Candidate v := ⟨hl,ht,hd,hp,hx,hy⟩
    exact h v (finite_bound hs he (cover v hv)) hv

end Squares

#print axioms Squares.Word
#print axioms Squares.copies
#print axioms Squares.copies_len
#print axioms Squares.copies_add
#print axioms Squares.pump
#print axioms Squares.spacing
#print axioms Squares.gap
#print axioms Squares.Sound
#print axioms Squares.Exact
#print axioms Squares.witness
#print axioms Squares.strict
#print axioms Squares.distinct
#print axioms Squares.unequal
#print axioms Squares.injective
#print axioms Squares.finite_bound
#print axioms Squares.bounded_check
#print axioms Squares.no_survivors
#print axioms Squares.Candidate
#print axioms Squares.candidate_sound
#print axioms Squares.finite_reduction
