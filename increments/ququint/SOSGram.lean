import SOSWords

/-!
# An integer Gram bound for any list of blocks
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace QuquintSOS
open Finset
structure Atom where
  x : ℕ
  tag : Key
  a : ℤ
  L : Fin 6 → ℤ

structure Block where
  u : ℕ
  w : ℕ
  items : List Atom

def multiplicity (r : Block) : ℤ := if r.u = r.w then 4 else 8

def pairTerm (g : ℤ) (x y : Atom) : Term :=
  (key (x.tag.1 ++ y.tag.2) (x.tag.2 ++ y.tag.1),
   g*x.a*y.a - ∑ k, x.L k*y.L k)

def blockTerms (r : Block) :=
  r.items.flatMap fun x => r.items.map (pairTerm (1000000*multiplicity r) x)

def allTerms (rows : List Block) := rows.flatMap blockTerms

noncomputable section
variable (p : ℕ → ℂ)

def lin (l : List Atom) (b : Atom → ℤ) :=
  (l.map fun x => (b x : ℂ) * eval p x.tag).sum

def density (x y : Atom) := (eval p x.tag * star (eval p y.tag)).re

lemma linearSquare (l : List Atom) (b : Atom → ℤ) :
    ‖lin p l b‖^2 =
      (l.map fun x => (l.map fun y => (b x:ℝ) * (b y:ℝ) * density p x y).sum).sum := by
  have starSum (t : List ℂ) : star t.sum = (t.map star).sum := by
    induction t with
    | nil => simp
    | cons h t ih => simp [ih]
  have realSum (t : List ℂ) : t.sum.re = (t.map Complex.re).sum := by
    induction t with
    | nil => simp
    | cons h t ih => simp [ih]
  let f := fun x => (b x:ℂ)*eval p x.tag
  have inner (x y : Atom) :
      (f x * star (f y)).re = (b x:ℝ)*(b y:ℝ)*density p x y := by
    have h : f x * star (f y) = ((b x:ℝ)*(b y:ℝ) : ℝ) *
        (eval p x.tag * star (eval p y.tag)) := by
      unfold f
      rw [star_mul,star_intCast]
      push_cast
      ring
    rw [h,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rfl
  rw [show ‖lin p l b‖^2 = ((l.map f).sum * star (l.map f).sum).re by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]; rfl,
    ← List.sum_map_mul_right,realSum,List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  change (f x * star (l.map f).sum).re = _
  rw [starSum,List.map_map,← List.sum_map_mul_left,realSum,List.map_map]
  congr 1
  exact List.map_congr_left fun y _ => inner x y

lemma distribute {α : Type} (s : List α) (f g : α → ℝ) (c : ℝ) (b : Fin 6 → α → ℝ)
    (e : ∀ x, f x = c*g x - ∑ k, b k x) :
    (s.map f).sum = c*(s.map g).sum - ∑ k, (s.map (b k)).sum := by
  induction s with
  | nil => simp
  | cons x s ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,e x,ih]
    ring

lemma chargeEntry (g : ℤ) (x y : Atom) :
    value p (pairTerm g x y) = (g:ℝ)*((x.a:ℝ)*(y.a:ℝ)*density p x y) -
      ∑ k, ((x.L k:ℝ)*(y.L k:ℝ)*density p x y) := by
  simp only [value,pairTerm,key_eval,density]
  push_cast
  rw [← Finset.sum_mul]
  ring

lemma blockBound (r : Block) :
    cost p (blockTerms r) ≤ 1000000 * (multiplicity r:ℝ) * ‖lin p r.items Atom.a‖^2 := by
  let l := r.items
  let g := 1000000 * multiplicity r
  have hflat (s : List Atom) :
      cost p (s.flatMap fun x => l.map (pairTerm g x)) =
      (s.map fun x => (l.map fun y => value p (pairTerm g x y)).sum).sum := by
    induction s with
    | nil => simp [cost]
    | cons x s ih =>
      unfold cost at *
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_map]
      rfl
  have he : cost p (blockTerms r) =
      (g:ℝ) * ‖lin p l Atom.a‖^2 - ∑ k, ‖lin p l (fun x => x.L k)‖^2 := by
    change cost p (l.flatMap fun x => l.map (pairTerm g x)) = _
    rw [hflat]
    simp_rw [linearSquare]
    exact distribute l _ _ (g:ℝ)
      (fun k x => (l.map fun y => (x.L k:ℝ)*(y.L k:ℝ)*density p x y).sum)
      (fun x => distribute l _ _ (g:ℝ)
        (fun k y => (x.L k:ℝ)*(y.L k:ℝ)*density p x y) (chargeEntry p g x))
  rw [he]
  have hc : (g : ℝ) = 1000000 * (multiplicity r:ℝ) := by unfold g; push_cast; rfl
  rw [hc]
  exact sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)

def collectedPower (r : Block) := (multiplicity r:ℝ) * ‖lin p r.items Atom.a‖^2

theorem certificate (hp : ∀ i, ‖p i‖ = 1) (rs : List Block) :
    (lower (allTerms rs) : ℝ) ≤ 1000000 * (rs.map (collectedPower p)).sum := by
  apply (valid p hp _).trans
  unfold allTerms
  induction rs with
  | nil => simp [cost]
  | cons r rs ih =>
    unfold cost at *
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,mul_add]
    apply add_le_add _ ih
    rw [collectedPower,← mul_assoc]
    exact blockBound p r
end
end QuquintSOS
