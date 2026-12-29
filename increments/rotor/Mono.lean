import Mathlib

/-!
# A four-equal-colors test for bounded partial sums
Liuning Peng (Magicalliuning) with OpenAI Codex (GPT-6).

For an integer walk with unit-bounded steps and uniformly sublinear
increments it is enough to bound differences of equal-length increments
whose four endpoints carry one color, for any fixed finite coloring.
The proof does not require periodicity or recurrence of the coloring.
-/
noncomputable section
namespace MonoBlocks
open Finset
variable {ι : Type} (f : ℕ → ℤ) (c : ℕ → ι)

def Bounded := ∃ b : ℕ, ∀ i, |f i| ≤ b
def Slow := ∀ i, |f (i+1)-f i| ≤ 1
def Drift := ∀ h : ℕ, ∃ k : ℕ, 0 < k ∧ ∀ i : ℕ, |f (i+k*h)-f i| ≤ k

def FourEqual (B : ℕ) :=
  ∀ (v : ι) (i j k l : ℕ), c i = v → c j = v → c k = v → c l = v →
    i+l = j+k → |(f j - f i)-(f l - f k)| ≤ B

def win (h i : ℕ) := f (i+h)-f i

lemma moved (s : Slow f) (p k : ℕ) : |f (p+k)-f p| ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have t := s (p+k)
    rw [show p+k.succ=p+k+1 by omega]
    rw [abs_le] at *
    omega

lemma window_step (s : Slow f) (h t : ℕ) : |win f h (t+1) - win f h t| ≤ 2 := by
  have a := s (t+h)
  have b := s t
  unfold win
  rw [show t+1+h=t+h+1 by omega]
  rw [abs_le] at *
  omega

/-- On a finite interval, bounded oscillations within each color add up.
Split after the last occurrence of the current initial color. -/
lemma oscillation (step : ∀ t, |f (t+1)-f t| ≤ 2) (B : ℕ)
    (S : Finset ι) (p q : ℕ) (hp : p ≤ q)
    (seen : ∀ i, p ≤ i → i ≤ q → c i ∈ S)
    (same : ∀ i j, p ≤ i → i ≤ q → p ≤ j → j ≤ q → c i = c j → |f i-f j| ≤ B) :
    |f q - f p| ≤ (S.card:ℤ) * (B+2) := by
  classical
  induction S using Finset.strongInductionOn generalizing p with
  | _ S ih =>
    have h0 := seen p le_rfl hp
    let A := (Icc p q).filter (fun i => c i = c p)
    have ha : A.Nonempty := ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hp⟩,rfl⟩⟩
    let t := A.max' ha
    have ht : t ∈ A := max'_mem _ _
    obtain ⟨htb,htc⟩ := mem_filter.mp ht
    obtain ⟨l,r⟩ := mem_Icc.mp htb
    have base := same t p l r le_rfl hp htc
    have dec : (S.card:ℤ) = (S.erase (c p)).card + (1:ℤ) := by
      exact_mod_cast (card_erase_add_one h0).symm
    rcases r.eq_or_lt with e|e
    · rw [← e]
      apply base.trans
      rw [dec,add_mul,one_mul]
      have z : (0:ℤ) ≤ ((S.erase (c p)).card:ℤ) * (B+2) := by positivity
      linarith
    have sub : S.erase (c p) ⊂ S := erase_ssubset h0
    have cover (j : ℕ) (a : t+1 ≤ j) (b : j ≤ q) : c j ∈ S.erase (c p) := by
      refine mem_erase.mpr ⟨?_,seen j (by omega) b⟩
      intro h
      have hu : j ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,b⟩,h⟩
      have : j ≤ t := le_max' A j hu
      omega
    have tail := ih _ sub (t+1) e cover (fun i j a b g d =>
      same i j (by omega) b (by omega) d)
    have mid := step t
    rw [abs_le] at *
    rw [dec,add_mul,one_mul]
    constructor <;> linarith

/-- Arbitrarily long high intervals using only colors in S. -/
def High (S : Finset ι) :=
  ∀ L : ℕ, ∃ a : ℕ, ∀ t, a ≤ t → t ≤ a+L → c t ∈ S ∧ L ≤ |f t|

def Dense (v : ι) (K : ℕ) :=
  ∀ L : ℕ, ∃ a : ℕ, ∀ t, a ≤ t → t ≤ a+L →
    (L:ℤ) ≤ |f t| ∧ ∃ j : Fin (K+1), c (t+j.val) = v

lemma all_high [Fintype ι] (s : Slow f) (u : ¬ Bounded f) : High f c univ := by
  intro L
  unfold Bounded at u
  push Not at u
  obtain ⟨a,ha⟩ := u (2*L)
  refine ⟨a,fun t ht top => ⟨mem_univ _,?_⟩⟩
  have g := moved f s a (t-a)
  rw [Nat.add_sub_cancel' ht] at g
  have e := abs_sub_abs_le_abs_sub (f a) (f t)
  rw [abs_sub_comm (f a) (f t)] at e
  omega

lemma dense_color (S : Finset ι) (h : High f c S) :
    ∃ v K, Dense f c v K := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨x,hx⟩ := h 0
    have h0 := (hx x le_rfl le_rfl).1
    let v := c x
    by_cases g : High f c (S.erase v)
    · exact ih _ (erase_ssubset h0) g
    unfold High at g
    push Not at g
    obtain ⟨K,hK⟩ := g
    refine ⟨v,K,fun L => ?_⟩
    obtain ⟨a,ha⟩ := h (L+K)
    refine ⟨a,fun t ht tt => ?_⟩
    have high := (ha t ht (by omega)).2
    obtain ⟨b,hb,bt,out⟩ := hK t
    have u := ha b (by omega) (by omega)
    have eq : c b=v := by
      by_contra ne
      have := out (mem_erase.mpr ⟨ne,u.1⟩)
      omega
    refine ⟨by omega, ⟨b-t,by omega⟩,?_⟩
    simpa only [Nat.add_sub_cancel' hb] using eq

lemma dense_unbounded {v : ι} {K : ℕ} (d : Dense f c v K) (L : ℕ) :
    ∃ t, c t = v ∧ (L:ℤ) ≤ |f t| := by
  obtain ⟨a,h⟩ := d (L+K)
  obtain ⟨j,hj⟩ := (h a le_rfl (by omega)).2
  have := (h (a+j.val) (by omega) (by omega)).1
  exact ⟨_,hj,by omega⟩

abbrev Pair (K : ℕ) := Fin (K+1) × Fin (K+1)
def diameter (K B : ℕ) : ℕ := Fintype.card (Pair K) * (B+4*K+2)

/-- In a stretch with a dense color, mark how far each endpoint must
shift to the right to reach that color. The pair of offsets is finite. -/
lemma within {v : ι} {K B : ℕ} (s : Slow f) (good : FourEqual f c B)
    {a L h : ℕ} (pick : ℕ → Fin (K+1))
    (hit : ∀ t, a ≤ t → t ≤ a+L → c (t+(pick t).val) = v)
    {p q : ℕ} (p0 : a ≤ p) (_p1 : p+h ≤ a+L) (_q0 : a ≤ q) (q1 : q+h ≤ a+L)
    (le : p ≤ q) :
    |win f h q - win f h p| ≤ diameter K B := by
  let col : ℕ → Pair K := fun t => (pick t,pick (t+h))
  have equal (i j : ℕ) (l : p ≤ i) (r : i ≤ q) (u : p ≤ j) (w : j ≤ q) (e : col i=col j) :
      |win f h i-win f h j| ≤ (↑(B+4*K:ℕ):ℤ) := by
    have e0 : (pick i).val = (pick j).val := congrArg (fun x : Pair K => x.1.val) e
    have e1 : (pick (i+h)).val = (pick (j+h)).val := congrArg (fun x : Pair K => x.2.val) e
    have g := good v _ _ _ _
      (hit i (by omega) (by omega)) (hit (i+h) (by omega) (by omega))
      (hit j (by omega) (by omega)) (hit (j+h) (by omega) (by omega)) (by omega)
    have b (t : ℕ) : |f (t+(pick t).val)-f t| ≤ K :=
      (moved f s _ _).trans (by exact_mod_cast (show (pick t).val ≤ K by omega))
    have e2 := b i
    have e3 := b j
    have e4 := b (i+h)
    have e5 := b (j+h)
    unfold win
    rw [abs_le] at *
    omega
  have o := oscillation (win f h) col (window_step f s h) (B+4*K) univ p q le
    (fun _ _ _ => mem_univ _) equal
  rw [card_univ] at o
  unfold diameter
  push_cast at o ⊢
  exact o

end MonoBlocks
end
