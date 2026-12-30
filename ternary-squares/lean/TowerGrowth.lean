import TowerHead
import TowerSites

namespace HalfRuns
namespace Grow

theorem low_exact {n D E A B x z : ℕ} (sp : Split (3^n) A B)
    (hx : E=D+2*x) (hz : E*B=D*A+2*z) :
    z^2%3^n=x^2%3^n := by
  let T := (3:ℤ)^n
  have h1 : (A:ℤ) ≡ 1 [ZMOD T] := by
    rw [sp.pval,Nat.cast_pow,Nat.cast_ofNat]
    refine ((p_jet T).of_dvd (dvd_pow_self T (by decide : 3≠0))).trans ?_
    exact Int.modEq_iff_dvd.mpr ⟨-2-3*T,by ring⟩
  have h2 : (B:ℤ) ≡ 1 [ZMOD T] := by
    rw [sp.qval,Nat.cast_pow,Nat.cast_ofNat]
    refine ((q_jet T).of_dvd (dvd_pow_self T (by decide : 3≠0))).trans ?_
    exact Int.modEq_iff_dvd.mpr ⟨1,by ring⟩
  have h3 := (h2.mul_left E).sub (h1.mul_left D)
  have h4 : (E:ℤ)*B=D*A+2*(z:ℤ) := by exact_mod_cast hz
  have h5 : (E:ℤ)*1-(D:ℤ)*1=2*x := by omega
  rw [h4,add_sub_cancel_left,h5] at h3
  have hp : Nat.Coprime (3^n) 2 := (by decide : Nat.Coprime 3 2).pow_left n
  have h6 : z ≡ x [MOD 3^n] := by
    apply Nat.modEq_iff_dvd.mpr
    apply cast_coprime_cancel hp
    push_cast
    rw [mul_sub]
    exact h3.dvd
  exact h6.pow 2

theorem high_exact {n D E A B x z : ℕ} (hs : Seed n D E) (sp : Split (3^n) A B)
    (hx : E=D+2*x) (hz : E*B=D*A+2*z) (hx9 : x^2%27=9) :
    z^2/3^(104*n)=x^2-2 := by
  have h1 := hs.big
  have h2 := hs.lo
  have h3 := hs.hi
  have ht : (3:ℤ)^n=2*(D:ℤ)*E+1 := by exact_mod_cast hs.de
  have h4 : (E:ℤ)*Q (3^n)-(D:ℤ)*P (3^n)=2*z := by
    have h : (E:ℤ)*B=D*A+2*(z:ℤ) := by exact_mod_cast hz
    rw [sp.pval,sp.qval] at h
    push_cast at h
    linear_combination h
  obtain ⟨hl,hu⟩ := top_exact ht (by omega) (by omega) (by omega)
    (show (E:ℤ)-D=2*x by omega) h4
  rw [← pow_mul,mul_comm n 104] at hl hu
  have hx2 : 2≤x^2 := by omega
  have hlo : (x^2-2)*3^(104*n) ≤ z^2 := by
    have hh : ((x^2-2:ℕ):ℤ)=(x:ℤ)^2-2 := by rw [Nat.cast_sub hx2]; push_cast; rfl
    rw [← hh] at hl
    exact_mod_cast hl
  have hhi : z^2 < (x^2-2+1)*3^(104*n) := by
    have hh : ((x^2-2+1:ℕ):ℤ)=(x:ℤ)^2-1 := by
      rw [Nat.cast_add,Nat.cast_sub hx2]
      push_cast
      ring
    rw [← hh] at hu
    exact_mod_cast hu
  have hp : 0 < (3:ℕ)^(104*n) := by positivity
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr hhi))
    ((Nat.le_div_iff_mul_le hp).mpr hlo)

def Stage (n k : ℕ) : Prop :=
  ∃ D E x y : ℕ, Seed n D E ∧ D+x=y ∧ y+x=E ∧ Sites (x^2) 3 n k

theorem Stage.next {n k : ℕ} (h : Stage n k) (hn : 5≤n) : Stage (105*n) (2*k+2) := by
  obtain ⟨D,E,x,y,hs,hx,hy,hk⟩ := h
  obtain ⟨A,B,sp⟩ := make_split hs.n2
  have hs' := hs.next sp
  obtain ⟨z,w,hz,hw,hwin,_⟩ := hs'.roots
  have hx' : E=D+2*x := by omega
  have hz' : E*B=D*A+2*z := by omega
  have h9 : x^2%27=9 := by
    have hj := hs.short
    exact short_tail_square (by omega) (by omega)
  have hv : ((w:ℤ)+z)^2 ≡ (E:ℤ)^2*(1-3^n)^2 [ZMOD 3^(3*n)] := by
    have he' : (w:ℤ)+z=(E:ℤ)*B := by exact_mod_cast hw
    rw [he',sp.qval,Nat.cast_pow,Nat.cast_ofNat,mul_pow,mul_comm 3 n,pow_mul]
    exact ((q_jet (3^n)).pow 2).mul_left _
  have hj := hs.big
  have hl := hs.lo
  have hu := hs.hi
  have hsite := window_embedded (by omega) hs.de (by omega) (by omega) (by omega)
    ⟨x,hx'⟩ (by omega) hwin hv
  exact ⟨D*A,E*B,z,w,hs',hz,hw,sites_grow hn hk h9 (low_exact sp hx' hz')
    (high_exact hs sp hx' hz' h9) hsite.2.1⟩

theorem many_stages {n : ℕ} (hn : 5≤n) (h : Stage n 1) (i : ℕ) :
    Stage (105^i*n) (3*2^i-2) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have hp : 0<(105:ℕ)^i := by positivity
    have hh : 5 ≤ 105^i*n := hn.trans (Nat.le_mul_of_pos_left _ hp)
    have ht := ih.next hh
    have ht2 : 0<(2:ℕ)^i := by positivity
    rw [pow_succ',mul_assoc,pow_succ,show 3*(2^i*2)-2=2*(3*2^i-2)+2 by omega]
    exact ht

def ManyAt (n k : ℕ) : Prop :=
  ∃ x y : ℕ, SFAWindow n x y ∧ x.Coprime y ∧ 3 ∣ x ∧ ¬9 ∣ x ∧
    ExactOrder n (y-x) ∧ ExactOrder n (y+x) ∧ UniqueSums n (x^2) ∧
    SFAFirst n (x^2) ∧ Sites (x^2) 3 n k

theorem Stage.many {n k : ℕ} (h : Stage n k) (hk : 0<k) : ManyAt n k := by
  obtain ⟨D,E,x,y,hs,hx,hy,hk'⟩ := h
  obtain ⟨z,w,hz,hw,hwin,hc,h3,h9⟩ := hs.roots
  have hxz : x=z := by omega
  have hyw : y=w := by omega
  subst x y
  have hf : SFAFirst n (z^2) := by
    apply window_first hwin
    intro hm
    obtain ⟨f,hf,_⟩ := hk'
    obtain ⟨_,hb,he⟩ := hf 0 hk
    have := mirror_iff.mp hm _ hb
    omega
  exact ⟨z,w,hwin,hc,h3,h9,by rw [show w-z=D by omega]; exact hs.od,
    by rw [hw]; exact hs.oe,no_collision hs.n2 hwin hc,hf,hk'⟩

theorem many_both (i : ℕ) :
    ManyAt (105^i*16) (3*2^i-2) ∧ ManyAt (105^i*27) (3*2^i-2) := by
  have h16 : Stage 16 1 :=
    ⟨1930,11152,4611,6541,start16,rfl,rfl,Sites.one (i:=6) (by decide) (by decide) (by decide)⟩
  have h27 : Stage 27 1 :=
    ⟨894781,4261153,1683186,2577967,start27,rfl,rfl,Sites.one (i:=5) (by decide) (by decide) (by decide)⟩
  have hk : 0<3*2^i-2 := by
    have : 0<(2:ℕ)^i := by positivity
    omega
  exact ⟨(many_stages (by decide) h16 i).many hk,(many_stages (by decide) h27 i).many hk⟩

end Grow
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Grow.low_exact
#print axioms HalfRuns.Grow.high_exact
#print axioms HalfRuns.Grow.Stage.next
#print axioms HalfRuns.Grow.many_stages
#print axioms HalfRuns.Grow.Stage.many
#print axioms HalfRuns.Grow.many_both
