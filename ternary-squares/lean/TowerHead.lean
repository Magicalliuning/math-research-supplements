import Repunit105

namespace HalfRuns
namespace Grow

theorem eval_one_more (t a : ℤ) (l : List ℤ) :
    eval t (l++[a]) = a*t^l.length+eval t l := by
  induction l with
  | nil => simp [eval]
  | cons b l ih =>
    rw [List.cons_append,eval,eval,ih,List.length_cons,pow_succ]
    ring

theorem eval_proximity {t : ℤ} (ht : 1000≤t) {l : List ℤ} (hl : bounded l=true)
    (hn : l.length=51) :
    -(t^51) < 100*eval t l ∧ 100*eval t l < t^51 := by
  obtain ⟨h1,h2⟩ := eval_small (by omega : 7 ≤ t) hl
  rw [hn] at h1 h2
  have h3 := mul_nonneg (show 0≤t-601 by omega) (show 0≤t^51 from pow_nonneg (by omega) _)
  constructor <;> apply lt_of_mul_lt_mul_left _ (show 0≤t-1 by omega) <;>
    linarith only [h1,h2,h3]

theorem head_P {T : ℤ} (ht : 1000≤T) :
    199*T^51 ≤ 100*(P T-T^52) ∧ 100*(P T-T^52) ≤ 201*T^51 := by
  let l := pc.take 51
  have hp : pc=l++[2] := by decide
  have hl : l.length=51 := by decide
  obtain ⟨h1,h2⟩ := eval_proximity ht (l:=l) (by decide) hl
  unfold P p
  rw [eval_monic,show pc.length=52 by decide,hp,eval_one_more,hl]
  constructor <;> linarith only [h1,h2]

theorem head_Q {T : ℤ} (ht : 1000≤T) :
    99*T^51 ≤ 100*(T^52-Q T) ∧ 100*(T^52-Q T) ≤ 101*T^51 := by
  let l := qc.take 51
  have hp : qc=l++[-1] := by decide
  have hl : l.length=51 := by decide
  obtain ⟨h1,h2⟩ := eval_proximity ht (l:=l) (by decide) hl
  unfold Q q
  rw [eval_monic,show qc.length=52 by decide,hp,eval_one_more,hl]
  constructor <;> linarith only [h1,h2]

theorem deficit {D E T x z : ℤ} (ht : 1000≤T) (hd : 0≤D) (he : 0≤E)
    (hx : E-D=2*x) (hz : E*Q T-D*P T=2*z) :
    99*(E+2*D)*T^51 ≤ 100*(2*x*T^52-2*z) ∧
    100*(2*x*T^52-2*z) ≤ 101*(E+2*D)*T^51 := by
  obtain ⟨h1,h2⟩ := head_P ht
  obtain ⟨h3,h4⟩ := head_Q ht
  have h5 := mul_le_mul_of_nonneg_left h1 hd
  have h6 := mul_le_mul_of_nonneg_left h2 hd
  have h7 := mul_le_mul_of_nonneg_left h3 he
  have h8 := mul_le_mul_of_nonneg_left h4 he
  have h9 := mul_nonneg hd (show 0≤T^51 from pow_nonneg (by omega) _)
  rw [← hx,← hz]
  constructor <;> linarith only [h5,h6,h7,h8,h9]

theorem scaled_size {D E T x : ℤ} (ht : T=2*D*E+1) (hd : 100≤D)
    (he : 4*D<E) (hf : E≤6*D) (hx : E-D=2*x) :
    20*T < 19*x*(E+2*D) ∧ 5*x*(E+2*D) < 9*T ∧
    101*(E+2*D) ≤ 4*x*T ∧ 1000≤T := by
  have h1 := mul_nonneg (show 0≤D by omega) (show 0≤E-4*D by omega)
  have h2 := mul_nonneg (show 0≤E by omega) (show 0≤E-4*D by omega)
  have h3 := mul_nonneg (show 0≤E by omega) (show 0≤6*D-E by omega)
  have h4 : 10000≤D^2 := by nlinarith only [hd]
  have h5 := congrArg (fun u => u*(E+2*D)) hx
  have ht0 : 1000≤T := by linarith only [h1,h4,ht]
  have h6 := mul_le_mul_of_nonneg_left ht0 (show 0≤x by omega)
  exact ⟨by linarith only [ht,h1,h2,h4,h5],by linarith only [ht,h1,h3,h4,h5],
    by linarith only [h6,hd,hx,he,hf],ht0⟩

theorem gap_bound {x z G T M : ℤ} (ht : 1000≤T) (hm : 0<M)
    (hx : 0≤x) (hg : 0≤G)
    (hlo : 20*T<19*x*G) (hhi : 5*x*G<9*T) (hco : 101*G ≤ 4*x*T)
    (hd : 99*G*M ≤ 100*(2*x*(T*M)-2*z)) (hu : 100*(2*x*(T*M)-2*z) ≤ 101*G*M) :
    (x^2-2)*(T*M)^2 ≤ z^2 ∧ z^2 < (x^2-1)*(T*M)^2 := by
  let d := 2*x*(T*M)-2*z
  have h0 : 0<T := by omega
  have hg0 : 0≤99*G*M := by positivity
  have hd0 : 0≤100*d := le_trans hg0 hd
  have hd1 : 100*d ≤ 4*x*T*M := hu.trans (mul_le_mul_of_nonneg_right hco hm.le)
  have hr : 396*x*T*M ≤ 100*(4*x*T*M-d) := by linarith only [hd1]
  have hr0 : 0≤396*x*T*M := by positivity
  have hr1 : 100*(4*x*T*M-d) ≤ 400*x*T*M := by linarith only [hd0]
  have h1 := mul_le_mul hd hr hr0 hd0
  have h2 := mul_le_mul hu hr1 (hr0.trans hr) (hd0.trans hu)
  have h3 := mul_lt_mul_of_pos_right hlo (show 0<T*M^2 by positivity)
  have h4 := mul_lt_mul_of_pos_right hhi (show 0<T*M^2 by positivity)
  have h5 : 0<T^2*M^2 := by positivity
  dsimp [d] at h1 h2
  constructor <;> linarith only [h1,h2,h3,h4,h5]

theorem top_exact {D E T x z : ℤ} (ht : T=2*D*E+1) (hd : 100≤D)
    (he : 4*D<E) (hf : E≤6*D) (hx : E-D=2*x) (hz : E*Q T-D*P T=2*z) :
    (x^2-2)*T^104 ≤ z^2 ∧ z^2 < (x^2-1)*T^104 := by
  obtain ⟨hl,hu,hc,ht0⟩ := scaled_size ht hd he hf hx
  obtain ⟨h1,h2⟩ := deficit ht0 (by omega) (by omega) hx hz
  rw [pow_succ' T 51] at h1 h2
  have h := gap_bound ht0 (show 0<T^51 from pow_pos (by omega) _) (by omega)
    (by omega) hl hu hc h1 h2
  rwa [← pow_succ',← pow_mul] at h

end Grow
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Grow.eval_one_more
#print axioms HalfRuns.Grow.eval_proximity
#print axioms HalfRuns.Grow.head_P
#print axioms HalfRuns.Grow.head_Q
#print axioms HalfRuns.Grow.deficit
#print axioms HalfRuns.Grow.scaled_size
#print axioms HalfRuns.Grow.gap_bound
#print axioms HalfRuns.Grow.top_exact
