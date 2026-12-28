import Matching

/-!
Explicit arithmetic segments in the displacement construction.
The complementary extension for long intervals is from @lania980, Lifts.md.
Written with OpenAI Codex.
-/
open Finset
namespace DenewadePair

theorem join (a b c d e : ℕ) (hb : b = a+c) (hd : e = c+d) :
    stretch a c + stretch b d = stretch a e := by
  rw [hb,hd,cat]

theorem interleaveOdd (a k : ℕ) :
    alt a (k+1) + alt (a+1) k = stretch a (2*k+1) := by
  have h : alt a (k+1) = alt a k + {a+2*k} := by simp only [alt,seq,sum_range_succ]
  rw [h,add_right_comm,interleave,← single,cat]

theorem reverseAlt (a b n : ℕ) :
    Both (stretch a n) (alt (b+1) n) (stretch (a+b+n) n) := by
  have h := Both.of_seq n (fun i => a+(n-1-i)) (fun i => b+1+2*i)
    (fun i => a+b+n+i) (fun i hi => by omega)
  rw [seq_flip (f := fun i => a+i)] at h
  exact h

theorem oddMix (a b h : ℕ) :
    Both (stretch a (2*h+1)) (stretch b (2*h+1)) (stretch (a+b+h) (2*h+1)) := by
  have h1 : Both (stretch a (h+1)) (stretch (b+h) (h+1)) (alt (a+b+h) (h+1)) :=
    Both.of_seq (h+1) (fun i => a+i) (fun i => b+h+i)
      (fun i => a+b+h+2*i) (fun _ _ => by omega)
  have h2 : Both (stretch (a+(h+1)) h) (stretch b h) (alt (a+b+h+1) h) :=
    Both.of_seq h (fun i => a+(h+1)+i) (fun i => b+i)
      (fun i => a+b+h+1+2*i) (fun _ _ => by omega)
  have h3 := h1.add h2
  rw [cat,add_comm (stretch (b+h) _),cat,interleaveOdd,
    show h+1+h=2*h+1 by omega,show h+(h+1)=2*h+1 by omega] at h3
  exact h3

theorem insertFixed {R b : ℕ} {W : Bag} (hb : b ≤ R)
    (h : Both (stretch 0 b) W (stretch R b)) : Path R b W := by
  have h1 := h.add (fill b (R-b))
  rw [join 0 b b (R-b) R (by omega) (by omega),
      add_comm (stretch R b),join b R (R-b) b R (by omega) (by omega)] at h1
  exact ⟨_,h1⟩

theorem symmetricAlt {R b a : ℕ} (h : a+b=R) :
    Path R b (alt (a+1) b) := by
  apply insertFixed (by omega)
  have h' := reverseAlt 0 a b
  rw [Nat.zero_add,h] at h'
  exact h'

theorem symmetricRun {R h : ℕ} (hR : 2*h+1 ≤ R) :
    Path R (2*h+1) (stretch (R-h) (2*h+1)) := by
  apply insertFixed hR
  have h' := oddMix 0 (R-h) h
  rw [show 0+(R-h)+h=R by omega] at h'
  exact h'

theorem smallOdd (h : ℕ) : Path (2*h+1) (h+1) (stretch 1 (2*h+1)) := by
  have h1 : Both (stretch 0 (h+1)) (alt 1 (h+1)) (stretch (h+1) (h+1)) :=
    by simpa using reverseAlt 0 0 (h+1)
  have h2 := reverseAlt (h+1) 1 h
  rw [show h+1+1+h=h+1+(h+1) by omega] at h2
  have h3 := h1.add h2
  rw [join 0 (h+1) (h+1) h (2*h+1) (by omega) (by omega),
      interleaveOdd 1,cat,show h+1+h=2*h+1 by omega] at h3
  exact ⟨0,by rw [pad_zero,add_zero];exact h3⟩

theorem smallEven (h : ℕ) : Path (2*h+1) h (stretch 1 (2*h)) := by
  have h1 := reverseAlt 0 1 h
  rw [show 0+1+h=h+1 by omega] at h1
  have h2 := reverseAlt (h+1) 0 h
  rw [show h+1+0+h=h+1+h by omega] at h2
  have h3 := (h1.add h2).add (fill h 1)
  rw [add_right_comm (stretch 0 h),join 0 h h 1 (h+1) (by omega) rfl,
    join 0 (h+1) (h+1) h (2*h+1) (by omega) (by omega),
    add_comm (alt 2 h),interleave 1,cat,add_comm (stretch (h+1) _),
    join h (h+1) 1 (h+h) (2*h+1) rfl (by omega)] at h3
  exact ⟨1,h3⟩

theorem smallRun (u : ℕ) :
    Path (2*(u/2)+1) ((u+1)/2) (stretch 1 u) := by
  rcases Nat.even_or_odd u with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · convert smallEven h using 1 <;> congr 1 <;> omega
  · convert smallOdd h using 1 <;> congr 1 <;> omega

theorem longRun {A : ℕ} (hA : 1 ≤ A) (R : ℕ) :
    Path (2*A+2*R-1) R (stretch A (2*R)) := by
  have h1 := reverseAlt 0 A R
  rw [Nat.zero_add] at h1
  have h2 := reverseAlt (A+R) (A-1) R
  rw [show A-1+1=A by omega,show A+R+(A-1)+R=2*A+2*R-1 by omega] at h2
  have h := ((h1.add (fill R A)).add h2).add (fill (A+2*R) (A-1))
  rw [join 0 R R A (A+R) (by omega) (by omega),
    join 0 (A+R) (A+R) R (A+2*R) (by omega) (by omega),
    join 0 (A+2*R) (A+2*R) (A-1) (2*A+2*R-1) (by omega) (by omega),
    add_comm (stretch (A+R) R),join R (A+R) A R (A+R) (by omega) rfl,
    add_right_comm (stretch R (A+R)), join R (A+2*R) (A+R) (A-1) (2*A+R-1) (by omega) (by omega),
    join R (2*A+2*R-1) (2*A+R-1) R (2*A+2*R-1) (by omega) (by omega)] at h
  refine ⟨A+(A-1),?_⟩
  rw [← interleave,← pad_add]
  convert h using 1
  ac_rfl

end DenewadePair
