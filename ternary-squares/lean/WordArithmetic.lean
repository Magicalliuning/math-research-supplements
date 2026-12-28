import FoldedOrbit

namespace HalfRuns
namespace Words

def Binary (w : List ℕ) : Prop := ∀ d ∈ w, d ≤ 1

def PrimitiveCode (L X : ℕ) : Prop :=
  ∀ p n : ℕ, p.Prime → L = p*n → 0 < n →
    3^n * X + X%3^n ≠ X + 3^L*(X%3^n)

def Primitive (w : List ℕ) : Prop :=
  ∀ (p : ℕ) (v : List ℕ), p.Prime → w ≠ (List.replicate p v).flatten

theorem row_of_word {w : List ℕ} (hw : Binary w) :
    Row w.length (Nat.ofDigits 3 w) := by
  induction w with
  | nil =>
    refine ⟨by simp [Nat.ofDigits],?_⟩
    intro t ht
    simp [Nat.ofDigits]
  | cons d w ih =>
    have hb := hw d (by simp)
    have ha := ih (fun e he => hw e (by simp [he]))
    rw [List.length_cons,Nat.ofDigits_cons]
    convert ha.push hb using 1
    ring

theorem shifted_word (w : List ℕ) :
    2*Nat.ofDigits 3 (w.map (· + 1))+1 = 2*Nat.ofDigits 3 w+3^w.length := by
  induction w with
  | nil => simp [Nat.ofDigits]
  | cons d w ih =>
    rw [List.map_cons,List.length_cons,Nat.ofDigits_cons,Nat.ofDigits_cons,pow_succ]
    omega

theorem leading_word {w : List ℕ} (hw : w.getLast? = some 1) :
    3^w.length ≤ 3*Nat.ofDigits 3 w := by
  induction w with
  | nil => simp at hw
  | cons d w ih =>
    cases w with
    | nil =>
      simp at hw
      simp [hw,Nat.ofDigits]
    | cons a w =>
      have ha := ih (by simpa using hw)
      rw [List.length_cons,Nat.ofDigits_cons,pow_succ]
      omega

theorem exists_word {n X : ℕ} (hr : Row n X) :
    ∃ w : List ℕ, w.length = n ∧ Binary w ∧ Nat.ofDigits 3 w = X := by
  induction n generalizing X with
  | zero =>
    have h := hr.1
    rw [pow_zero] at h
    exact ⟨[],rfl,by simp [Binary],by simp [Nat.ofDigits,show X=0 by omega]⟩
  | succ n ih =>
    obtain ⟨a,d,ha,hd,hx⟩ := hr.last
    obtain ⟨w,hl,hb,he⟩ := ih ha
    refine ⟨w++[d],by simp [hl],?_,?_⟩
    · intro c hc
      simp only [List.mem_append,List.mem_singleton] at hc
      rcases hc with hc|rfl
      · exact hb c hc
      · exact hd
    · rw [Nat.ofDigits_append,hl,he,hx]
      simp [Nat.ofDigits]

theorem canonical_word {L X : ℕ} (hr : Row L X) (hh : 3^L ≤ 3*X) :
    ∃ w : List ℕ, w.length = L ∧ Binary w ∧ w.getLast? = some 1 ∧
      Nat.ofDigits 3 w = X := by
  cases L with
  | zero =>
    have := hr.1
    rw [pow_zero] at this hh
    omega
  | succ n =>
    obtain ⟨a,d,ha,hd,hx⟩ := hr.last
    have hd1 : d=1 := by
      have hh' := ha.1
      rw [pow_succ] at hh
      by_contra! hh0
      rw [show d=0 by omega,mul_zero,add_zero] at hx
      omega
    subst d
    obtain ⟨w,hl,hb,he⟩ := exists_word ha
    refine ⟨w++[1],by simp [hl],?_,by simp,?_⟩
    · intro c hc
      simp only [List.mem_append,List.mem_singleton] at hc
      rcases hc with hc|rfl
      · exact hb c hc
      · exact le_rfl
    · rw [Nat.ofDigits_append,hl,he,hx]
      simp [Nat.ofDigits]

theorem word_inj {w v : List ℕ} (hw : Binary w) (hv : Binary v) (hl : w.length=v.length)
    (he : Nat.ofDigits 3 w=Nat.ofDigits 3 v) : w=v := by
  induction w generalizing v with
  | nil => cases v <;> simp_all
  | cons d w ih =>
    cases v with
    | nil => simp at hl
    | cons e v =>
      have hd := hw d (by simp)
      have he' := hv e (by simp)
      rw [Nat.ofDigits_cons,Nat.ofDigits_cons] at he
      have hde : d=e := by omega
      have huv := ih (v:=v) (fun c hc => hw c (by simp [hc]))
        (fun c hc => hv c (by simp [hc])) (by simpa using hl) (by omega)
      rw [hde,huv]

theorem take_code {w : List ℕ} (hw : Binary w) {n : ℕ} (hn : n ≤ w.length) :
    Nat.ofDigits 3 (w.take n) = Nat.ofDigits 3 w % 3^n := by
  have hb : Binary (w.take n) := fun c hc => hw c (List.mem_of_mem_take hc)
  have ha := (row_of_word hb).1
  have hl : (w.take n).length=n := by simp [min_eq_left hn]
  rw [hl] at ha
  have he : Nat.ofDigits 3 w = Nat.ofDigits 3 (w.take n) + 3^n*Nat.ofDigits 3 (w.drop n) := by
    conv => lhs; rw [← List.take_append_drop n w,Nat.ofDigits_append,hl]
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : Nat.ofDigits 3 (w.take n) < 3^n)]

theorem repeated_code (v : List ℕ) (p : ℕ) :
    (List.replicate p v).flatten.length = p*v.length ∧
    3^v.length * Nat.ofDigits 3 (List.replicate p v).flatten + Nat.ofDigits 3 v =
    Nat.ofDigits 3 (List.replicate p v).flatten + 3^(p*v.length) * Nat.ofDigits 3 v := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.replicate_succ,List.flatten_cons,List.length_append,ih.1,Nat.ofDigits_append,
      Nat.succ_mul,pow_add]
    constructor
    · omega
    · linear_combination 3^v.length * ih.2

theorem binary_repeat {v : List ℕ} (hv : Binary v) (p : ℕ) :
    Binary (List.replicate p v).flatten := by
  induction p with
  | zero => simp [Binary]
  | succ p ih =>
    rw [List.replicate_succ,List.flatten_cons]
    intro d hd
    rcases List.mem_append.mp hd with hd|hd
    · exact hv d hd
    · exact ih d hd

theorem primitive_code {w : List ℕ} (hw : Binary w) (hpos : 0<w.length) :
    Primitive w ↔ PrimitiveCode w.length (Nat.ofDigits 3 w) := by
  constructor
  · intro hpr p n hp hl hn he
    have hle : n ≤ w.length := by
      rw [hl]
      exact Nat.le_mul_of_pos_left n hp.pos
    let v := w.take n
    have hv : Binary v := fun c hc => hw c (List.mem_of_mem_take hc)
    have hn' : v.length=n := by simp [v,min_eq_left hle]
    have hcode := take_code hw hle
    have hrep := repeated_code v p
    rw [hn',← hl] at hrep
    rw [← hcode] at he
    have hsize : 1 < (3:ℕ)^n := Nat.one_lt_pow hn.ne' (by decide)
    apply hpr p v hp
    refine word_inj hw (binary_repeat hv p) hrep.1.symm ?_
    have hh := hrep.2
    change 3^n*Nat.ofDigits 3 w+Nat.ofDigits 3 v =
      Nat.ofDigits 3 w+3^w.length*Nat.ofDigits 3 v at he
    rcases lt_trichotomy (Nat.ofDigits 3 w) (Nat.ofDigits 3 (List.replicate p v).flatten) with h|h|h
    · nlinarith only [he,hh,h,hsize]
    · exact h
    · nlinarith only [he,hh,h,hsize]
  · intro hpr p v hp he
    obtain ⟨hl,heq⟩ := repeated_code v p
    have hl' : w.length=p*v.length := he.symm ▸ hl
    have hn : 0 < v.length := by
      by_contra! hh
      rw [show v.length=0 by omega,mul_zero] at hl'
      omega
    have htake : w.take v.length=v := by
      rw [he]
      cases p with
      | zero => have := hp.pos; omega
      | succ p => simp [List.replicate_succ]
    have hle : v.length ≤ w.length := by rw [hl']; exact Nat.le_mul_of_pos_left _ hp.pos
    have hc := take_code hw hle
    rw [htake] at hc
    apply hpr p v.length hp hl' hn
    rw [← hc,hl',he]
    exact heq

theorem window_of_word {w : List ℕ} (hb : Binary w) (hh : w.getLast?=some 1)
    {x y : ℕ} (hx : Nat.ofDigits 3 w=x^2) (hy : Nat.ofDigits 3 (w.map (· + 1))=y^2) :
    SFAWindow w.length x y ∧ MirrorDigits w.length (x^2) := by
  have hs := shifted_word w
  have hr := row_of_word hb
  have hl := leading_word hh
  rw [hx,hy] at hs
  rw [hx] at hr hl
  exact ⟨⟨hs,hr.1,hl⟩,hr.2⟩

theorem window_length {L x y : ℕ} (hw : SFAWindow L x y) : 2 ≤ L := by
  have h1 := hw.2.1
  have h2 := hw.2.2
  by_contra! hn
  interval_cases L
  · rw [pow_zero] at h1 h2
    omega
  · have := window_bottom (by decide) hw
    rw [pow_one] at h1 h2
    omega

def OrbitSafe (L X : ℕ) : Prop :=
  ∀ t < L/2, 0 ≤ discrepancy (L/2) (core (L/2) X) t ∧
    3*discrepancy (L/2) (core (L/2) X) t < 3^(L/2)

theorem orbit_safe {L x y : ℕ} (hw : SFAWindow L x y) :
    OrbitSafe L (x^2) ↔ MirrorDigits L (x^2) := by
  have := window_length hw
  obtain ⟨h1,h2⟩ := window_core (h:=L/2) (by omega) hw
  exact ((mirror_discrepancy (by omega) h1).symm.trans h2.symm)

end Words
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Words.row_of_word
#print axioms HalfRuns.Words.shifted_word
#print axioms HalfRuns.Words.leading_word
#print axioms HalfRuns.Words.exists_word
#print axioms HalfRuns.Words.canonical_word
#print axioms HalfRuns.Words.word_inj
#print axioms HalfRuns.Words.take_code
#print axioms HalfRuns.Words.repeated_code
#print axioms HalfRuns.Words.binary_repeat
#print axioms HalfRuns.Words.primitive_code
#print axioms HalfRuns.Words.window_of_word
#print axioms HalfRuns.Words.window_length
#print axioms HalfRuns.Words.orbit_safe
