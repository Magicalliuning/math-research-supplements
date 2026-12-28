import Segments
import TwoBand

/-!
Two interval columns give the two sides of the path matching.
Written with OpenAI Codex.
-/
namespace DenewadePair

def before (n L b : ℕ) := stretch 0 (n-b) + stretch (n-b+L) b
def after (M n L b : ℕ) := stretch (M-L) b + stretch (M+b) (n-b)

theorem permSeq {n : ℕ} {p : ℕ → ℕ} (h : Perm n p) (f : ℕ → ℕ) :
    seq (fun i => f (p i)) n = seq f n := seq_bij h.bound h.one _

theorem flipSeq (a b n : ℕ) (h : a+n=b+1) :
    seq (fun i => b-i) n = stretch a n := by
  rw [stretch,← seq_flip]
  exact seq_eq fun i hi => by omega

theorem jumpSeq {n L b : ℕ} (hb : b ≤ n) :
    seq (jump n L b) n = before n L b := by
  let g := jump n L b
  have e := seq_cat g (n-b) b
  rw [Nat.sub_add_cancel hb] at e
  rw [show jump n L b = g from rfl,e]
  unfold before stretch
  congr 1
  · apply seq_eq
    intro i hi
    simp [g,jump,Nat.not_le.mpr hi]
  · apply seq_eq
    intro i _
    simp [g,jump,add_right_comm]

theorem jumpBack {M n L b : ℕ} (hb : b ≤ n) (hL : L ≤ M) (hn : 0 < M) :
    seq (fun i => M+n-1-jump n L b i) n = after M n L b := by
  let g := fun i => M+n-1-jump n L b i
  have e := seq_cat g (n-b) b
  rw [Nat.sub_add_cancel hb] at e
  change seq g n = _
  rw [e, add_comm]
  unfold after
  congr 1
  · by_cases h : b=0
    · simp [h,seq,nil]
    refine (seq_eq (g := fun i => M-L+b-1-i) ?_).trans (flipSeq _ _ _ (by omega))
    intro i hi
    dsimp only [g,jump]
    split_ifs <;> omega
  · refine (seq_eq (g := fun i => M+n-1-i) ?_).trans (flipSeq _ _ _ (by omega))
    intro i hi
    dsimp only [g,jump]
    split_ifs <;> omega

theorem leftMatch {R r L b t : ℕ} (hr : 0 < R) (hL : L ≤ R) (hb : b ≤ R)
    (ht : b*L=R*t) :
    Both (before R L b) (alt (r+2) R) (stretch (R+r+1+t) R) := by
  obtain ⟨p,q,hp,hq,h⟩ := twoBand R L b t hr hL hb ht
  have e := Both.of_seq R (fun i => jump R L b (q i))
    (fun i => r+2+2*(R-1-i)) (fun i => 2*R+r+t-p i)
    (fun i hi => by have := hp.bound i hi; have := h i hi; omega)
  rw [permSeq hq (jump R L b), jumpSeq hb,
    seq_flip (f := fun i => r+2+2*i),
    permSeq hp (fun i => 2*R+r+t-i),flipSeq (R+r+1+t) _ R (by omega)] at e
  exact e

theorem rightMatch {R r L b t A M : ℕ} (hr : 0 < R) (hL : L ≤ R)
    (hb : b ≤ R) (ht : b*L=R*t) (hM : M=A+R+r+t) :
    Both (stretch A R) (alt (r+1) R) (after M R L b) := by
  obtain ⟨p,q,hp,hq,h⟩ := twoBand R L b t hr hL hb ht
  have e := Both.of_seq R (fun i => A+p i) (fun i => r+1+2*(R-1-i))
    (fun i => M+R-1-jump R L b (q i))
    (fun i hi => by have := hp.bound i hi; have := h i hi; omega)
  rw [permSeq hp (fun i => A+i), seq_flip (f := fun i => r+1+2*i),
    permSeq hq (fun i => M+R-1-jump R L b i),jumpBack hb (by omega) (by omega)] at e
  exact e

theorem lastMatch {R D N h a u e : ℕ} (hD : D=2*h+1) (hR : N+D=R)
    (hd : D ≤ N) (ha : a ≤ N) (hu : u ≤ D) (he : a+u=e+h)
    (ht : (N-a)*D=N*(D-u)) :
    Both (stretch 0 R) (alt (D+1) N + stretch e D) (stretch (N+u) R) := by
  obtain ⟨p,q,hp,hq,hp'⟩ := twoBand N D (N-a) (D-u) (by omega) hd (by omega) ht
  have hm := Both.of_seq N (fun i => N-1-p i) (fun i => D+1+2*i)
    (fun i => (N+u)+jump N D (N-a) (q i))
    (fun i hi => by have := hp.bound i hi; have := hp' i hi; omega)
  rw [permSeq hp (fun i => N-1-i), flipSeq 0 _ _ (by omega),
    permSeq hq (fun i => N+u+jump N D (N-a) i)] at hm
  have eh : seq (fun i => N+u+jump N D (N-a) i) N =
      stretch (N+u) a + stretch (N+u+a+D) (N-a) := by
    let f := fun i => N+u+jump N D (N-a) i
    have hh := seq_cat f a (N-a)
    rw [Nat.add_sub_of_le ha] at hh
    change seq f _ = _
    rw [hh]
    unfold stretch
    congr 1
    · apply seq_eq
      intro i hi
      dsimp only [f,jump]
      split_ifs <;> omega
    · apply seq_eq
      intro i hi
      dsimp only [f,jump]
      split_ifs <;> omega
  rw [eh] at hm
  have h2 := oddMix N e ((D-1)/2)
  rw [show 2*((D-1)/2)+1=D by omega,show N+e+(D-1)/2=N+u+a by omega] at h2
  have h3 := hm.add h2
  rw [join 0 N N D R (by omega) hR.symm, add_right_comm (stretch (N+u) a),
    cat (N+u) a D,join (N+u) (N+u+a+D) (a+D) (N-a) R (by omega) (by omega)] at h3
  exact h3

end DenewadePair
