import WorkCheck
import GreenInf

/-!
From the completed south-first orbit to the signed Green sum, with the
floor term separated. Liuning Peng (@Magicalliuning) with OpenAI Codex.
Apache-2.0. Based on Ferudun §§2.8, 3.3, Holroyd--Propp Proposition 13
and the walk/stack identities credited in Readout.lean.
-/
noncomputable section
namespace RotorMode
open Finset RotorDual Compass OMA.S_oeis_a402155
open RotorLog (Ginf Ginf_lap Ginf_zero Ginf_row1 lap)

def vect : Compass → Pt
  | south => (0,-1)
  | east => (1,0)
  | north => (0,1)
  | west => (-1,0)

def sent (n : ℕ) (d : Compass) (p : Pt) : ℝ := paid (U n p) d

def site (n : ℕ) (f : Pt → ℝ) (p : Pt) : ℝ :=
  sent n south p * (f p - f (p + vect south)) +
  sent n east p * (f p - f (p + vect east)) +
  sent n north p * (f p - f (p + vect north)) +
  sent n west p * (f p - f (p + vect west))

lemma translation (A : Finset Pt) (d : Pt) (g f : Pt → ℝ)
    (h : ∀ p, g p ≠ 0 → p ∈ A ∧ p+d ∈ A) :
    ∑ p ∈ A, g (p-d) * f p = ∑ p ∈ A, g p * f (p+d) := by
  let T := A.image (fun p => p+d)
  have inj : Set.InjOn (fun p => p+d) (A : Set Pt) :=
    fun _ _ _ _ eq => add_right_cancel eq
  let F (p : Pt) := g (p-d) * f p
  have a : ∑ p ∈ A, F p = ∑ p ∈ A ∪ T, F p := by
    apply sum_subset subset_union_left
    intro p _ no
    have e : g (p-d) = 0 := by
      by_contra z
      exact no (by simpa using (h _ z).2)
    simp [F,e]
  have b : ∑ p ∈ T, F p = ∑ p ∈ A ∪ T, F p := by
    apply sum_subset subset_union_right
    intro p _ no
    have e : g (p-d) = 0 := by
      by_contra z
      exact no (mem_image.mpr ⟨p-d,(h _ z).1,sub_add_cancel p d⟩)
    simp [F,e]
  change ∑ p ∈ A, F p = _
  rw [a,← b]
  unfold T
  rw [sum_image inj]
  simp [F]

variable {R : ℤ} {n : ℕ}

lemma shifted (b : Fits R n) (d : Compass) (f : Pt → ℝ) :
    ∑ p ∈ faces R, sent n d (p-vect d) * f p =
    ∑ p ∈ faces R, sent n d p * f (p+vect d) := by
  apply translation
  intro p h
  have ne : U n p ≠ 0 := by
    intro t
    cases d <;> norm_num [sent,paid,t] at h
  have a := b.2 p ne
  cases d <;> simp only [vect,faces,mem_product,mem_Icc,Prod.fst_add,Prod.snd_add] <;> omega

lemma local_balance (n : ℕ) (p : Pt) (hy : 1 ≤ p.2) :
    sent n south p + sent n east p + sent n north p + sent n west p =
    (if p=(0,1) then (n:ℝ) else 0) +
      (sent n south (p-vect south) + sent n east (p-vect east) +
       sent n north (p-vect north) + sent n west (p-vect west)) := by
  rcases p with ⟨x,y⟩
  have e := (RotorCycles.actual n).2.2 x y hy
  have sum : paid (U n (x,y)) south + paid (U n (x,y)) east +
      paid (U n (x,y)) north + paid (U n (x,y)) west = (U n (x,y):ℤ) := by
    simp only [paid]
    omega
  have bal : (U n (x,y):ℤ) = (if (x,y)=(0,1) then (n:ℤ) else 0) +
      (paid (U n (x,y+1)) south + paid (U n (x-1,y)) east +
       paid (U n (x,y-1)) north + paid (U n (x+1,y)) west) := e
  simp only [sent,vect,Prod.mk_sub_mk,sub_zero,sub_neg_eq_add]
  have z := congrArg (fun a : ℤ => (a:ℝ)) (sum.trans bal)
  push_cast at z
  split <;> rename_i h <;> simpa [h] using z

lemma test (b : Fits R n) (f : Pt → ℝ) (hf : ∀ x : ℤ, f (x,0) = 0) :
    ∑ p ∈ faces R, site n f p = n * f (0,1) := by
  have localEq (p : Pt) (hp : p ∈ faces R) :
      sent n south p * f p + sent n east p * f p +
      sent n north p * f p + sent n west p * f p =
      (if p=(0,1) then (n:ℝ)*f (0,1) else 0) +
      (sent n south (p-vect south)*f p + sent n east (p-vect east)*f p +
       sent n north (p-vect north)*f p + sent n west (p-vect west)*f p) := by
    simp only [← add_mul]
    by_cases h : 1 ≤ p.2
    · rw [local_balance n p h,add_mul]
      split
      · rename_i e; rw [e]
      · rw [zero_mul]
    · rcases p with ⟨x,y⟩
      have hy : 0 ≤ y := (mem_Icc.mp (mem_product.mp hp).2).1
      have t : y=0 := by change ¬1 ≤ y at h; omega
      simp [t,hf]
  have source : ((0,1):Pt) ∈ faces R := by have := b.1; simp [faces]; omega
  have eq := sum_congr (show faces R = faces R from rfl) localEq
  simp only [sum_add_distrib,shifted b,sum_ite_eq',if_pos source] at eq
  simp only [site,mul_sub,sum_sub_distrib,sum_add_distrib]
  linarith only [eq]

def kernel (m : ℤ) (p : Pt) := Ginf (p.1 - m,p.2)
lemma kernel_floor (m x : ℤ) : kernel m (x,0) = 0 := Ginf_zero le_rfl
lemma kernel_source (m : ℤ) : kernel m (0,1) = q m := by
  simp [kernel,Ginf_row1,q,RotorLog.lam,neg_mul]

lemma kernel_lap (m : ℤ) (p : Pt) (h : 1 ≤ p.2) :
    lap (kernel m) p = if p=(m,1) then 1 else 0 := by
  rcases p with ⟨x,y⟩
  have e : lap (kernel m) (x,y) = lap Ginf (x-m,y) := by
    dsimp [lap,kernel]
    rw [show x+1-m = x-m+1 by omega,show x-1-m = x-m-1 by omega]
  rw [e,Ginf_lap (p:=(x-m,y)) h]
  simp [sub_eq_zero]

def tag (k r : ℕ) : ℝ := if k ≤ r%4 then 1 else 0

def part (m : ℤ) (r : ℕ) (p : Pt) : ℝ :=
  tag 1 r * (kernel m p - kernel m (p + vect south)) +
  tag 2 r * (kernel m p - kernel m (p + vect east)) +
  tag 3 r * (kernel m p - kernel m (p + vect north))

lemma full (n : ℕ) (m : ℤ) (p : Pt) :
    site n (kernel m) p =
      (if p=(m,1) then (((U n (m,1))/4:ℕ):ℝ) else 0) + part m (U n p) p := by
  have s (r : ℕ) : (paid r south:ℝ) = ((r/4:ℕ):ℝ) + tag 1 r := by
    have z : paid r south = ((r/4:ℕ):ℤ) + if 1 ≤ r%4 then 1 else 0 := by
      rw [paid];split <;> omega
    rw [z,Int.cast_add,Int.cast_natCast]
    unfold tag
    split <;> simp
  have e (r : ℕ) : (paid r east:ℝ) = ((r/4:ℕ):ℝ) + tag 2 r := by
    have z : paid r east = ((r/4:ℕ):ℤ) + if 2 ≤ r%4 then 1 else 0 := by
      rw [paid];split <;> omega
    rw [z,Int.cast_add,Int.cast_natCast]
    unfold tag
    split <;> simp
  have a (r : ℕ) : (paid r north:ℝ) = ((r/4:ℕ):ℝ) + tag 3 r := by
    have z : paid r north = ((r/4:ℕ):ℤ) + if 3 ≤ r%4 then 1 else 0 := by
      rw [paid];split <;> omega
    rw [z,Int.cast_add,Int.cast_natCast]
    unfold tag
    split <;> simp
  have w (r : ℕ) : (paid r west:ℝ) = ((r/4:ℕ):ℝ) := by
    rw [paid]; norm_cast
  have lapEq :
      (kernel m p - kernel m (p + vect south)) + (kernel m p - kernel m (p + vect east)) +
      (kernel m p - kernel m (p + vect north)) + (kernel m p - kernel m (p + vect west)) =
        lap (kernel m) p := by
    rcases p with ⟨x,y⟩
    simp [lap,vect,Prod.mk_add_mk,sub_eq_add_neg]
    ring
  have d : ((U n p / 4 : ℕ):ℝ) * lap (kernel m) p =
      (if p=(m,1) then ((U n (m,1) / 4:ℕ):ℝ) else 0) := by
    by_cases hp : 1 ≤ p.2
    · rw [kernel_lap m p hp]
      split
      · rename_i t; rw [t,mul_one]
      · rw [mul_zero]
    · have t : p ≠ (m,1) := by intro h; rw [h] at hp; exact hp le_rfl
      have z : U n p = 0 := if_neg hp
      simp [z,t]
  rw [← d,← lapEq]
  simp only [site,sent,s,e,a,w,part]
  ring

lemma floor_term (n : ℕ) (m : ℤ) :
    (c n m:ℝ) = ((U n (m,1) / 4:ℕ):ℝ) + tag 1 (U n (m,1)) := by
  have b := RotorCycles.boundary_count (RotorCycles.actual n) m
  change ((U n (m,1):ℤ)+3)/4 = (c n m:ℤ) at b
  unfold tag
  split <;> norm_cast <;> omega

theorem discrepancy (b : Fits R n) (m : ℤ) :
    (c n m:ℝ) - (n:ℝ)*q m = tag 1 (U n (m,1)) -
      ∑ p ∈ faces R, part m (U n p) p := by
  have eq := test b _ (kernel_floor m)
  simp only [full,kernel_source,sum_add_distrib,sum_ite_eq'] at eq
  have g : (if (m,1) ∈ faces R then ((U n (m,1) / 4:ℕ):ℝ) else 0) =
      ((U n (m,1)/4:ℕ):ℝ) := by
    split
    · rfl
    · rename_i no
      have z : U n (m,1) = 0 := by
        by_contra ne
        have := b.2 _ ne
        exact no (by simp only [faces,mem_product,mem_Icc]; omega)
      simp [z]
  rw [g] at eq
  linarith only [eq,floor_term n m]

end RotorMode
end
#print axioms RotorMode.test
#print axioms RotorMode.discrepancy
