import Mathlib

/-!
# Collecting phase monomials with exact integer coefficients
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Only equal keys are combined. The sort order cannot affect soundness.
-/
namespace QuquintSOS
abbrev Key := List ℕ × List ℕ
abbrev Term := Key × ℤ

def sortByKey {α : Type} (tag : α → ℕ) : ℕ → List α → List α
  | 0, l => l
  | _+1, [] => []
  | n+1, a::l =>
    let f := fun b => decide (tag b < tag a)
    sortByKey tag n (l.filter f) ++ a :: sortByKey tag n (l.filter fun b => !f b)

lemma sort_perm {α : Type} (tag : α → ℕ) (n : ℕ) (l : List α) :
    (sortByKey tag n l).Perm l := by
  induction n generalizing l with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases l with
    | nil => exact List.Perm.refl _
    | cons a l =>
      let f := fun b => decide (tag b < tag a)
      rw [sortByKey]
      exact ((ih (l.filter f)).append (List.Perm.cons a (ih (l.filter fun b => !f b)))).trans
        (List.perm_middle.trans (List.Perm.cons a (List.filter_append_perm f l)))

def code (l : List ℕ) : ℕ := l.foldl (fun s i => s*32+i) 0
def key (p n : List ℕ) : Key :=
  let a := sortByKey id 4 p
  let b := sortByKey id 4 n
  if code a ≤ code b then (a,b) else (b,a)

def index (k : Key) := code k.1 * 1048576 + code k.2

def attach (x : Term) (l : List Term) : List Term :=
  match l with
  | [] => [x]
  | y::ys => if x.1 = y.1 then (x.1,x.2+y.2)::ys else x::y::ys

def collect (t : List Term) :=
  (sortByKey (fun x => index x.1) 80 t).foldr attach []

def charge (t : Term) : ℤ := if t.1.1 = t.1.2 then t.2 else -|t.2|
def lower (t : List Term) : ℤ := ((collect t).map charge).sum

noncomputable section
variable (p : ℕ → ℂ)

def prod (l : List ℕ) := (l.map p).prod
def eval (k : Key) := prod p k.1 * star (prod p k.2)
def value (t : Term) := (t.2:ℝ) * (eval p t.1).re
def cost (l : List Term) := (l.map (value p)).sum

lemma prod_sorted (l : List ℕ) : prod p (sortByKey id 4 l) = prod p l :=
  ((sort_perm _ _ l).map p).prod_eq

lemma prod_append (a b : List ℕ) : prod p (a++b) = prod p a * prod p b := by
  simp [prod]

lemma norm_prod (hp : ∀ x, ‖p x‖=1) (l : List ℕ) : ‖prod p l‖=1 := by
  induction l with
  | nil => simp [prod]
  | cons x l ih =>
    change ‖p x * prod p l‖ = 1
    rw [norm_mul,hp,ih,one_mul]

lemma mul_re (a b : ℂ) : (a * star b).re = (b * star a).re := by
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

lemma key_eval (k m : Key) :
    (eval p (key (k.1++m.2) (k.2++m.1))).re = (eval p k * star (eval p m)).re := by
  unfold key
  dsimp only
  split
  · simp only [eval,prod_sorted,prod_append,star_mul,star_star]
    congr 1
    ring
  · simp only [eval,prod_sorted]
    rw [mul_re]
    simp only [prod_append,star_mul,star_star]
    congr 1
    ring

lemma attach_eval (x : Term) (l : List Term) : cost p (attach x l) = value p x + cost p l := by
  cases l with
  | nil => simp [cost,attach]
  | cons y ys =>
    rw [attach]
    split
    next h =>
      simp only [cost,value,List.map_cons,List.sum_cons,Int.cast_add,h]
      ring
    next => rfl

lemma collect_eval (l : List Term) : cost p (collect l) = cost p l := by
  have e (a : List Term) : cost p (a.foldr attach []) = cost p a := by
    induction a with
    | nil => rfl
    | cons x xs ih => rw [List.foldr_cons,attach_eval,ih]; rfl
  unfold collect
  rw [e]
  exact ((sort_perm _ _ l).map _).sum_eq

lemma safe (hp : ∀ x, ‖p x‖=1) (t : Term) : (charge t : ℝ) ≤ value p t := by
  unfold charge value
  split
  next h =>
    rw [eval,h,Complex.star_def,Complex.mul_conj',norm_prod p hp]
    simp
  next =>
    have e : ‖eval p t.1‖=1 := by
      rw [eval,norm_mul,norm_star,norm_prod p hp,norm_prod p hp,one_mul]
    have f : |(t.2:ℝ)*(eval p t.1).re| ≤ |(t.2:ℝ)| := by
      rw [abs_mul]
      have hb := Complex.abs_re_le_norm (eval p t.1)
      rw [e] at hb
      exact mul_le_of_le_one_right (abs_nonneg _) hb
    push_cast
    exact (abs_le.mp f).1

theorem valid (hp : ∀ x, ‖p x‖=1) (l : List Term) :
    (lower l : ℝ) ≤ cost p l := by
  rw [← collect_eval p l]
  unfold lower
  generalize collect l = a
  induction a with
  | nil => simp [cost]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,Int.cast_add]
    exact add_le_add (safe p hp x) ih
end
end QuquintSOS
