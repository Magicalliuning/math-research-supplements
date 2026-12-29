import Single

/-!
Moving the start of two equal tails changes their weighted counts by
an integer linear term, a correction involving one ordinary prefix, and
a bounded error. The sign of the prefix correction is important.
-/
namespace Tri286.Offset
open Finset

def count (f : ℕ → ℕ) (n : ℕ) : ℤ := ∑ i ∈ range n, (f i:ℤ)

def cone (f : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ i ∈ range n, (f i:ℤ)*((n-i:ℕ):ℤ)

lemma count_succ (f : ℕ → ℕ) (n : ℕ) : count f (n+1)=count f n+f n := by
  simp [count,sum_range_succ]

lemma cone_succ (f : ℕ → ℕ) (n : ℕ) : cone f (n+1)=cone f n+count f (n+1) := by
  rw [count_succ]
  unfold cone count
  rw [sum_range_succ,show n+1-n=1 by omega,Nat.cast_one,mul_one,← add_assoc]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show n+1-i=n-i+1 by omega,Nat.cast_add,Nat.cast_one,mul_add,mul_one]

lemma short_window (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (a n : ℕ) :
    0 ≤ count f (n+a)-count f n ∧ count f (n+a)-count f n ≤ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← Nat.add_assoc,count_succ]
    have := hf (n+a)
    omega

lemma short_area (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (a n : ℕ) :
    0 ≤ cone f (n+a)-cone f n-a*count f n ∧
    cone f (n+a)-cone f n-a*count f n ≤ (a:ℤ)^2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have b := short_window f hf (a+1) n
    rw [← Nat.add_assoc] at b
    rw [← Nat.add_assoc,cone_succ]
    push_cast at *
    constructor <;> linarith [Int.natCast_nonneg a]

lemma shared_tail (f g : ℕ → ℕ) (a b : ℕ) (he : ∀ i, f (i+a)=g (i+b)) (n : ℕ) :
    count f (n+a)-count g (n+b)=count f a-count g b ∧
    cone f (n+a)-cone g (n+b)=(count f a-count g b)*n+(cone f a-cone g b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,Nat.succ_add]
    have ec : count f (n+a+1)-count g (n+b+1)=count f a-count g b := by
      rw [count_succ,count_succ,he n]
      linarith [ih.1]
    refine ⟨ec,?_⟩
    rw [cone_succ,cone_succ]
    push_cast
    linarith [ih.2]

lemma move (f g : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (hg : ∀ i, g i ≤ 1)
    (a b : ℕ) (he : ∀ i, f (i+a)=g (i+b)) :
    ∃ m B : ℤ, ∀ n : ℕ, |count f n-count g n| ≤ B ∧
      |cone f n-cone g n+((a:ℤ)-b)*count g n-m*n| ≤ B := by
  let m := count f a-count g b
  let K := |m|+(a:ℤ)+b
  let R := |cone f a-cone g b|+(a:ℤ)^2+(b:ℤ)^2
  have hk : 0≤K := by dsimp [K];positivity
  have hr : 0≤R := by dsimp [R];positivity
  refine ⟨m,K+R+a*K,fun n => ?_⟩
  obtain ⟨hc,hw⟩ := shared_tail f g a b he n
  have ec : |count f n-count g n| ≤ K := by
    dsimp [K,m]
    have := short_window f hf a n
    have := short_window g hg b n
    rw [abs_le]
    have ha := abs_le.mp (le_refl |count f a-count g b|); omega
  have hz := mul_nonneg (Int.natCast_nonneg a) hk
  refine ⟨by linarith,?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp ec).1 (Int.natCast_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp ec).2 (Int.natCast_nonneg a)
  have wa := short_area f hf a n
  have wb := short_area g hg b n
  have hx := abs_le.mp (le_refl |cone f a-cone g b|)
  dsimp only [m,R]
  rw [abs_le]
  constructor <;> linarith only [hw,h₁,h₂,wa.1,wa.2,wb.1,wb.2,hx.1,hx.2,hk,
    sq_nonneg (a:ℤ),sq_nonneg (b:ℤ)]

lemma move_eventual (f g : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (hg : ∀ i, g i ≤ 1)
    (a b H : ℕ) (he : ∀ i ≥ H, f (i+a)=g (i+b)) :
    ∃ m B : ℤ, ∀ n : ℕ, |count f n-count g n| ≤ B ∧
      |cone f n-cone g n+((a:ℤ)-b)*count g n-m*n| ≤ B := by
  obtain ⟨m,B,h⟩ := move f g hf hg (H+a) (H+b)
    (by intro i;rw [← Nat.add_assoc,← Nat.add_assoc];exact he _ (by omega))
  have e : ((H+a:ℕ):ℤ)-((H+b:ℕ):ℤ)=(a:ℤ)-b := by omega
  simp only [e] at h
  exact ⟨m,B,h⟩

end Tri286.Offset
