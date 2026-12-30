import Unpack
namespace Block

def layer {R : Type} [Mul R] (f : List R → List R) : List R → List R
  | [] => []
  | a::l => (f (a::l)).map (a*·) ++ layer f l

def basis {R : Type} [Mul R] (one : R) : ℕ → List R → List R
  | 0 => fun _ => [one]
  | n+1 => layer (basis one n)

def form {R : Type} [Mul R] [Add R] (c : ℤ → R) : List ℤ → List R → R
  | i::l, a::r => c i*a + form c l r
  | _, _ => c 0

def squares (l : List (List ℤ)) (m : List Pack) : Pack :=
  l.foldr (fun a v => (form C a m)*(form C a m) + v) (C 0)

def message (s : List ℤ) (a b t : Pack) :=
  form C s (basis (C 1) 4 [C 1000,C 1000*a,C 1000*b,t-C 1000])

noncomputable section

def value (s : List ℤ) (a b t : ℝ) :=
  form (fun i : ℤ => (i:ℝ)) s (basis (1:ℝ) 4 [1000,1000*a,1000*b,t-1000])

variable {x : Input} {d : ℕ} {l : List Pack} {r : List ℝ}

theorem Valid.weak {s : Pack} {u : ℝ} (a : Valid x 0 s u) (n : ℕ) :
    Valid x n s u := a.up (Nat.zero_le _)

theorem appendOk {s : List Pack} {t : List ℝ} (h : List.Forall₂ (Valid x d) l r)
    (k : List.Forall₂ (Valid x d) s t) :
    List.Forall₂ (Valid x d) (l++s) (r++t) := by
  induction h with
  | nil => exact k
  | cons w _ ih => exact .cons w ih

theorem bases (d : ℕ) (h : List.Forall₂ (Valid x 1) l r) :
    List.Forall₂ (Valid x d) (basis (C 1) d l) (basis (1:ℝ) d r) := by
  induction d generalizing l r with
  | zero => simpa [basis] using List.Forall₂.cons ((con (x:=x) 1).weak 0) List.Forall₂.nil
  | succ n ih =>
    induction h with
    | nil => simp [basis,layer]
    | @cons a b l r ha hl ir =>
      rw [basis,basis,layer,layer]
      apply appendOk _ ir
      have w := ih (List.Forall₂.cons ha hl)
      clear ir ih hl
      generalize basis (C 1) n (a::l) = m at *
      generalize basis (1:ℝ) n (b::r) = v at *
      induction w with
      | nil => exact .nil
      | cons hg _ io =>
        rw [List.map_cons,List.map_cons]
        exact .cons (by simpa only [Nat.one_add] using ha.times hg) io

theorem linearForm (s : List ℤ) (h : List.Forall₂ (Valid x d) l r) :
    Valid x d (form C s l) (form (fun i : ℤ => (i:ℝ)) s r) := by
  induction h generalizing s with
  | nil => cases s <;> exact (con 0).weak _
  | cons g _ ih =>
    cases s with
    | nil => exact (con 0).weak _
    | cons a s =>
      simp only [form]
      exact (show Valid x d _ _ from (Nat.zero_add d) ▸ ((con a).times g)).plus (ih s)

theorem square_sum (s : List (List ℤ)) (h : List.Forall₂ (Valid x d) l r) :
    ∃ v : ℝ, Valid x (d+d) (squares s l) v ∧ 0 ≤ v := by
  induction s with
  | nil => exact ⟨_,(con 0).weak _,by simp⟩
  | cons a s ih =>
    obtain ⟨v,w,hv⟩ := ih
    have f := linearForm a h
    exact ⟨_,(f.times f).plus w,add_nonneg (mul_self_nonneg _) hv⟩

theorem scale (i : ℤ) {a : Pack} {u : ℝ} (h : Valid x d a u) :
    Valid x d (C i*a) (i*u) := by
  simpa only [Nat.zero_add] using (con i).times h

theorem potential (s : List ℤ) {a b t : Pack} {u v w : ℝ}
    (ha : Valid x 1 a u) (hb : Valid x 1 b v) (ht : Valid x 1 t w) :
    Valid x 4 (message s a b t) (value s u v w) := by
  unfold message value
  apply linearForm
  apply bases
  have g := (con (x:=x) 1000).weak 1
  norm_num at g
  exact .cons g (.cons (by simpa using scale 1000 ha)
    (.cons (by simpa using scale 1000 hb) (.cons (ht.minus g) .nil)))

end
end Block
