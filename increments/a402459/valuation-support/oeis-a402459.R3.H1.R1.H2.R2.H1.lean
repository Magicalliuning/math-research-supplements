import OMAReductions.R_oeis_a402459_R3_H1_R1_H2_R2

/-!
High-valuation estimate for OEIS A402459.
Liuning Peng (@Magicalliuning) with OpenAI Codex. The proof is adapted
from the author's earlier work on the ternary square shift. See
https://github.com/Magicalliuning/math-research-supplements/tree/ec1ed5f26d7f19e5933edffcba2bc4b93255de15/increments/a402459/valuation-frontier
-/

/- Padé approximation, extracted from the earlier A402459 development by Liuning Peng. -/
namespace A402459.TailWindow
private theorem qs_unit {z : ℤ} (hn : ¬3 ∣ z) : IsCoprime 3 z := by
  have hh : z%3=1 ∨ z%3=2 := by omega
  rcases hh with ht|ht
  · exact ⟨-(z/3),1,by linarith only [show z=3*(z/3)+1 by omega]⟩
  exact ⟨z/3+1,-1,by linarith only [show z=3*(z/3)+2 by omega]⟩

open Finset

theorem jb_vand (a b : ℚ) (k : ℕ) :
    ∑ i ∈ range (k+1), Ring.choose a i * Ring.choose b (k-i) = Ring.choose (a+b) k := by
  rw [Ring.add_choose_eq k (Commute.all a b)]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => Ring.choose a i * Ring.choose b j) k).symm

theorem jb_cross (x : ℚ) (i k : ℕ) :
    Ring.choose x i * Ring.choose (x-i) k =
    Ring.choose x k * Ring.choose (x-k) i := by
  have hi := Ring.choose_smul_choose x (Nat.le_add_right i k)
  have hk := Ring.choose_smul_choose x (Nat.le_add_left k i)
  rw [Nat.add_sub_cancel_left] at hi
  rw [Nat.add_sub_cancel] at hk
  rw [← hi,← hk,show (i+k).choose i=(i+k).choose k by
    simpa using (Nat.choose_symm (Nat.le_add_left k i))]

theorem jb_extract (a b : ℚ) (n k : ℕ) (hk : k≤n) :
    ∑ l ∈ range (n+1), Ring.choose a l * Ring.choose b (n-l) * l.choose k =
      Ring.choose a k * Ring.choose (a-k+b) (n-k) := by
  let f (l : ℕ) := Ring.choose a l * Ring.choose b (n-l) * l.choose k
  have hz : ∑ l ∈ range k, f l=0 := by
    refine sum_eq_zero (fun l hl => ?_)
    simp [f,Nat.choose_eq_zero_of_lt (mem_range.mp hl)]
  change (∑ l ∈ range (n+1), f l) = _
  rw [show n+1=k+(n-k+1) by omega,sum_range_add,hz,zero_add,← jb_vand,mul_sum]
  apply sum_congr rfl
  intro i _
  have he := Ring.choose_smul_choose a (Nat.le_add_right k i)
  rw [nsmul_eq_mul,Nat.add_sub_cancel_left] at he
  unfold f
  rw [show n-(k+i)=n-k-i by omega, mul_right_comm, mul_comm (Ring.choose a (k+i)), he, mul_assoc]

/-- Coefficient identity over the rationals, with no power series limit. -/
theorem jb_pade (m n k : ℕ) (hk : k≤ m+n) :
    ∑ i ∈ range (k+1), Ring.choose ((n:ℚ)-1/2) i * ((m+n-i).choose n:ℚ) *
      Ring.choose (1/2:ℚ) (k-i) =
      Ring.choose ((m:ℚ)+1/2) k * ((m+n-k).choose m:ℚ) := by
  let a := (m:ℚ)+1/2
  let b := (n:ℚ)-1/2
  have he : ∀ i ∈ range (k+1),
      ((m+n-i).choose n:ℚ) =
      ∑ l ∈ range (n+1), Ring.choose a l * Ring.choose (b-i) (n-l) := by
    intro i hi
    have h := mem_range.mp hi
    rw [jb_vand,← Ring.choose_natCast,Nat.cast_sub (by omega),Nat.cast_add]
    congr 1
    unfold a b
    ring
  calc
    _ = ∑ i ∈ range (k+1), ∑ l ∈ range (n+1),
        Ring.choose a l * Ring.choose b (n-l) *
        (Ring.choose (b-↑(n-l)) i * Ring.choose (1/2:ℚ) (k-i)) := by
      apply sum_congr rfl
      intro i hi
      rw [he i hi,mul_sum,sum_mul]
      refine sum_congr rfl (fun l _ => ?_)
      change Ring.choose b i * (_ * _) * _ = _
      rw [← mul_assoc, mul_right_comm (Ring.choose b i),jb_cross b i (n-l)]
      ring
    _ = ∑ l ∈ range (n+1), Ring.choose a l * Ring.choose b (n-l) * l.choose k := by
      rw [sum_comm]
      apply sum_congr rfl
      intro l hl
      have h := mem_range.mp hl
      rw [← mul_sum,jb_vand,show b-↑(n-l)+(1/2:ℚ)=l by
        unfold b
        rw [Nat.cast_sub (by omega)]
        ring,Ring.choose_natCast]
    _ = _ := by
      by_cases h : k≤n
      · rw [jb_extract a b n k h,show a-k+b=↑(m+n-k) by
          unfold a b
          rw [Nat.cast_sub hk,Nat.cast_add]
          ring,Ring.choose_natCast]
        have he' := Nat.choose_symm (show m≤ m+n-k by omega)
        rw [show m+n-k-m=n-k by omega] at he'
        rw [he']
      rw [Nat.choose_eq_zero_of_lt (show m+n-k< m by omega)]
      simp only [Nat.cast_zero,mul_zero]
      refine sum_eq_zero (fun l hl => ?_)
      have := mem_range.mp hl
      rw [Nat.choose_eq_zero_of_lt (by omega : l<k),Nat.cast_zero,mul_zero]

theorem jb_rec (x : ℚ) (i : ℕ) :
    (i+1:ℚ)*Ring.choose x (i+1)=Ring.choose x i * (x-i) := by
  have h := Ring.choose_smul_choose x (Nat.le_succ i)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      show i.succ-i=1 by omega, Ring.choose_one_right] at h
  exact h

/-- Signed integral coefficients for (1+4X)^(n-1/2). -/
def JBZ : ℕ → ℕ → ℤ
  | 0, i => (-1)^i * (i.centralBinom:ℤ)
  | _+1, 0 => 1
  | n+1, i+1 => 4*JBZ n i+JBZ n (i+1)

theorem jb_zero (i : ℕ) : (JBZ 0 i:ℚ)=4^i * Ring.choose (-1/2:ℚ) i := by
  induction i with
  | zero => norm_num [JBZ,Nat.centralBinom,Ring.choose_zero_right]
  | succ i ih =>
    have h : (i+1:ℚ)*↑(i+1).centralBinom = 2*(2*i+1)*(i.centralBinom:ℚ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ i
    rw [JBZ] at ih ⊢
    push_cast at ih ⊢
    apply mul_left_cancel₀ (by positivity : (i+1:ℚ)≠0)
    rw [pow_succ,pow_succ]
    linear_combination -((-1:ℚ)^i)*h - 2*(2*(i:ℚ)+1)*ih - 4*4^i*(jb_rec (-1/2:ℚ) i)

theorem jb_cast (n i : ℕ) : (JBZ n i:ℚ)=4^i * Ring.choose ((n:ℚ)-1/2) i := by
  induction n generalizing i with
  | zero => simpa only [Nat.cast_zero,zero_sub,neg_div] using jb_zero i
  | succ n ih =>
    cases i with
    | zero => simp [JBZ]
    | succ i =>
      rw [JBZ]
      push_cast
      rw [ih,ih,show (n:ℚ)+1-1/2=n-1/2+1 by ring,Ring.choose_succ_succ,pow_succ]
      ring

theorem jb_ne (n i : ℕ) : JBZ n i≠0 := by
  have h : Ring.choose ((n:ℚ)-1/2) i≠0 := by
    induction i with
    | zero => rw [Ring.choose_zero_right];norm_num
    | succ i ih =>
      intro he
      have ht := jb_rec ((n:ℚ)-1/2) i
      rw [he,mul_zero] at ht
      have hu := (mul_eq_zero.mp ht.symm).resolve_left ih
      have hv : (2:ℚ)*n=2*i+1 := by linarith
      have hw : 2*n=2*i+1 := by exact_mod_cast hv
      omega
  intro he
  have hh := jb_cast n i
  rw [he,Int.cast_zero] at hh
  exact (mul_ne_zero (by positivity) h) hh.symm

theorem jb_conv (a b k : ℕ) :
    (↑(∑ i ∈ range (k+1), JBZ a i * JBZ b (k-i)) : ℚ) =
      4^k * Ring.choose ((a:ℚ)-1/2+(b-1/2)) k := by
  rw [← jb_vand,mul_sum,Int.cast_sum]
  refine sum_congr rfl (fun i hi => ?_)
  have hh := mem_range.mp hi
  rw [Int.cast_mul,jb_cast,jb_cast,mul_mul_mul_comm,← pow_add,
    show i+(k-i)=k by omega]

theorem jb_inverse (k : ℕ) :
    ∑ i ∈ range (k+1), JBZ 1 i * JBZ 0 (k-i) = if k=0 then 1 else 0 := by
  have h := jb_conv 1 0 k
  rw [show ((1:ℕ):ℚ)-1/2+(((0:ℕ):ℚ)-1/2)=0 by norm_num] at h
  by_cases hk : k=0
  · subst k
    decide
  rw [if_neg hk]
  rw [Ring.choose_zero_pos ℚ (by omega : 0<k),mul_zero] at h
  exact_mod_cast h

theorem jb_square (k : ℕ) :
    ∑ i ∈ range (k+1), JBZ 1 i * JBZ 1 (k-i) =
      if k=0 then 1 else if k=1 then 4 else 0 := by
  have h := jb_conv 1 1 k
  rw [show ((1:ℕ):ℚ)-1/2+(((1:ℕ):ℚ)-1/2)=↑(1:ℕ) by norm_num,
    Ring.choose_natCast] at h
  split_ifs with h0 h1
  · subst k;decide
  · subst k;decide
  rw [Nat.choose_eq_zero_of_lt (by omega : 1<k),Nat.cast_zero,mul_zero] at h
  exact_mod_cast h

theorem jb_series (m n k : ℕ) (hk : k≤ m+n) :
    ∑ i ∈ range (k+1), JBZ n i * ((m+n-i).choose n:ℤ) * JBZ 1 (k-i) =
      JBZ (m+1) k * ((m+n-k).choose m:ℤ) := by
  apply Int.cast_injective (α:=ℚ)
  rw [Int.cast_sum,Int.cast_mul,jb_cast,Int.cast_natCast,Nat.cast_add,Nat.cast_one,
    show (m:ℚ)+1-1/2=m+1/2 by ring,mul_assoc,← jb_pade m n k hk,mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  have hh := mem_range.mp hi
  rw [Int.cast_mul,Int.cast_mul,jb_cast,jb_cast,Int.cast_natCast,Nat.cast_one,
    show (1:ℚ)-1/2=1/2 by norm_num]
  have hm : (4:ℚ)^i*4^(k-i)=4^k := by rw [← pow_add,show i+(k-i)=k by omega]
  rw [← hm]
  ring

open Polynomial

noncomputable def JBSeries (d a : ℕ) : ℤ[X] := ∑ i ∈ range (d+1), monomial i (JBZ a i)

noncomputable def JBPoly (m l b a : ℕ) : ℤ[X] :=
  ∑ i ∈ range (l+1), monomial i (4^(m-i)*JBZ a i*((l+b-i).choose b:ℤ))

noncomputable def JBP (m n : ℕ) := JBPoly m m n n
noncomputable def JBQ (m n : ℕ) := JBPoly m n m (m+1)

theorem jb_part {k d : ℕ} (a : ℕ) (hk : k≤d) : (JBSeries d a).coeff k=JBZ a k := by
  unfold JBSeries
  rw [finsetSum_coeff]
  simp only [coeff_monomial,sum_ite_eq',mem_range,if_pos (show k<d+1 by omega)]

theorem jb_coeff (m l b a k : ℕ) : (JBPoly m l b a).coeff k=
    if k≤l then 4^(m-k)*JBZ a k*((l+b-k).choose b:ℤ) else 0 := by
  unfold JBPoly
  rw [finsetSum_coeff]
  simp only [coeff_monomial,sum_ite_eq',mem_range,Nat.lt_succ_iff]

theorem jb_degree (m l b a : ℕ) : (JBPoly m l b a).natDegree=l := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [jb_coeff,if_neg (by omega)]
  rw [jb_coeff,if_pos le_rfl,Nat.add_sub_cancel_left,Nat.choose_self,Nat.cast_one,mul_one]
  exact mul_ne_zero (by positivity) (jb_ne a l)

theorem jb_scale {m l b a k : ℕ} (hl : l≤ m) (hk : k≤l+b) :
    ((JBPoly m l b a).comp (C 4*X)).coeff k =
      4^m*JBZ a k*((l+b-k).choose b:ℤ) := by
  rw [comp_C_mul_X_coeff,jb_coeff]
  split_ifs with h
  · rw [mul_right_comm,mul_right_comm (4 ^ (m-k)),← pow_add,Nat.sub_add_cancel (by omega)]
  rw [Nat.choose_eq_zero_of_lt (by omega : l+b-k<b),Nat.cast_zero,zero_mul,mul_zero]

theorem jb_product (p q : ℤ[X]) (k : ℕ) :
    (p*q).coeff k=∑ i ∈ range (k+1), p.coeff i*q.coeff (k-i) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i*q.coeff j) k

theorem jb_series_inv (d : ℕ) :
    X^(d+1) ∣ JBSeries d 1 * JBSeries d 0-1 := by
  rw [X_pow_dvd_iff]
  intro k hk
  rw [coeff_sub,sub_eq_zero,jb_product,coeff_one,← jb_inverse]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [jb_part _ (by omega),jb_part _ (by omega)]

theorem jb_series_sq (d : ℕ) :
    X^(d+1) ∣ JBSeries d 1 * JBSeries d 1-(1+C 4*X) := by
  rw [X_pow_dvd_iff]
  intro k hk
  rw [coeff_sub,sub_eq_zero,jb_product,coeff_add,coeff_one,coeff_C_mul,coeff_X]
  convert (jb_square k) using 1
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [jb_part _ (by omega),jb_part _ (by omega)]
  split_ifs <;> omega

theorem jb_pade_dvd {m n d : ℕ} (hn : n≤ m) (hd : d≤ m+n) :
    X^(d+1) ∣ (JBP m n).comp (C 4*X)*JBSeries d 1-(JBQ m n).comp (C 4*X) := by
  rw [X_pow_dvd_iff]
  intro k hk
  unfold JBP JBQ
  rw [coeff_sub,sub_eq_zero,jb_product,jb_scale hn (by omega : k≤n+m),add_comm n m,
    mul_assoc,← jb_series m n k (by omega),mul_sum]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [jb_scale le_rfl (by omega),jb_part _ (by omega)]
  ring

theorem jb_det_dvd {m n : ℕ} (hn : n≤ m) :
    X^(m+n+1) ∣ JBP (m+1) n*JBQ m n-JBP m n*JBQ (m+1) n := by
  have ha := jb_pade_dvd hn (le_refl (m+n))
  have hb := jb_pade_dvd (show n≤ m+1 by omega) (show m+n≤ m+1+n by omega)
  have hh := dvd_sub (dvd_mul_of_dvd_right hb ((JBP m n).comp (C 4*X)))
    (dvd_mul_of_dvd_right ha ((JBP (m+1) n).comp (C 4*X)))
  have hd : X^(m+n+1) ∣ (JBP (m+1) n*JBQ m n-JBP m n*JBQ (m+1) n).comp (C 4*X) := by
    rw [sub_comp,mul_comp,mul_comp]
    convert hh using 1
    ring
  rw [X_pow_dvd_iff] at hd ⊢
  intro k hk
  have he := hd k hk
  rw [comp_C_mul_X_coeff] at he
  exact (mul_eq_zero.mp he).resolve_right (by positivity)

theorem jb_single {D : ℤ[X]} {k : ℕ} (hd : X^k ∣ D) (hu : D.natDegree≤k) :
    D=monomial k (D.coeff k) := by
  rw [X_pow_dvd_iff] at hd
  ext i
  rw [coeff_monomial]
  split_ifs with he
  · rw [he]
  rcases lt_or_gt_of_ne he with h|h
  · exact coeff_eq_zero_of_natDegree_lt (hu.trans_lt h)
  exact hd i h

theorem jb_det {m n : ℕ} (hn : n≤ m) {x : ℤ} (hx : x≠0) :
    (JBP m n).eval x * (JBQ (m+1) n).eval x ≠
      (JBP (m+1) n).eval x * (JBQ m n).eval x := by
  let a := JBP (m+1) n*JBQ m n
  let b := JBP m n*JBQ (m+1) n
  have hdeg (k : ℕ) : (JBP k n).natDegree=k := jb_degree _ _ _ _
  have hq (k : ℕ) : (JBQ k n).natDegree=n := jb_degree _ _ _ _
  have hp (k : ℕ) (hk : 0<k) : JBP k n≠0 := by
    intro h
    have := hdeg k
    rw [h,natDegree_zero] at this
    omega
  have hb0 : JBQ m n≠0 := by
    intro h
    have hh : (JBQ m n).coeff n=0 := by rw [h,coeff_zero]
    unfold JBQ at hh
    rw [jb_coeff,if_pos le_rfl,Nat.add_sub_cancel_left,Nat.choose_self,
      Nat.cast_one,mul_one] at hh
    exact (mul_ne_zero (by positivity) (jb_ne (m+1) n)) hh
  have ha : a.natDegree=m+n+1 := by
    unfold a
    rw [natDegree_mul (hp _ (by omega)) hb0,hdeg,hq]
    omega
  have hb : b.natDegree≤ m+n := by
    unfold b
    exact natDegree_mul_le.trans (by rw [hdeg,hq])
  have hu : (a-b).natDegree≤ m+n+1 := by
    apply (natDegree_sub_le a b).trans
    rw [ha]
    omega
  have hc : (a-b).coeff (m+n+1)≠0 := by
    rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (hb.trans_lt (by omega)),sub_zero,← ha]
    exact leadingCoeff_ne_zero.mpr (by intro h;rw [h,natDegree_zero] at ha;omega)
  have he : a-b=monomial (m+n+1) ((a-b).coeff (m+n+1)) := jb_single (jb_det_dvd hn) hu
  intro hh
  have hz : (a-b).eval x=0 := by
    unfold a b
    rw [eval_sub,eval_mul,eval_mul,hh,sub_self]
  rw [he,eval_monomial] at hz
  exact mul_ne_zero hc (pow_ne_zero _ hx) hz

theorem jb_map {M u v : ℤ} (p : ℤ[X]) (h : u≡v [ZMOD M]) :
    p.eval u≡p.eval v [ZMOD M] := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval_add,eval_add]; exact hp.add hq
  | monomial k a => rw [eval_monomial,eval_monomial]; exact (h.pow k).mul_left a

theorem jb_eval {M u : ℤ} {d : ℕ} (hd : M ∣ u^(d+1)) {p q : ℤ[X]}
    (hp : X^(d+1) ∣ p-q) : p.eval u≡q.eval u [ZMOD M] := by
  have h := Polynomial.eval_dvd (x:=u) hp
  rw [eval_pow,eval_X,eval_sub] at h
  exact (Int.modEq_iff_dvd.mpr (hd.trans h)).symm

/-- The scaled evaluation point stays divisible by 3^5. -/
theorem jb_point (v : ℕ) :
    ∃ u : ℤ, 4*u ≡ -243 [ZMOD 3^(2*v)] ∧ 3^(2*v) ∣ u^(2*v/5+1) := by
  have h4 : (3:ℤ)^(2*v)≡1 [ZMOD 4] := by
    rw [pow_mul]
    simpa using (show (3:ℤ)^2≡1 [ZMOD 4] by decide).pow v
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp h4.symm
  refine ⟨3^5*w,?_,?_⟩
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-243,?_⟩
    linear_combination 243*hw
  rw [mul_pow,← pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _

theorem jb_common {M u : ℤ} {d : ℕ} (hu : 4*u≡ -243 [ZMOD M]) (hd : M ∣ u^(d+1)) :
    let f := (JBSeries d 0).eval u
    M ∣ 242*f^2+1 ∧ ∀ m n : ℕ, n≤ m → d≤ m+n →
      M ∣ (JBP m n).eval (-243)-(JBQ m n).eval (-243)*f := by
  let s := (JBSeries d 1).eval u
  let f := (JBSeries d 0).eval u
  have hi : s*f≡1 [ZMOD M] := by
    have := jb_eval hd (jb_series_inv d)
    rw [eval_mul,eval_one] at this
    exact this
  have hs : s*s≡ -242 [ZMOD M] := by
    have h := jb_eval hd (jb_series_sq d)
    rw [eval_mul,eval_add,eval_one,eval_mul,eval_C,eval_X] at h
    exact h.trans ((show (1:ℤ)≡1 [ZMOD M] from .refl _).add hu)
  constructor
  · have h := (hs.mul_right (f^2)).symm
    rw [show s*s*f^2=(s*f)^2 by ring] at h
    have he := Int.modEq_iff_dvd.mp (h.trans (hi.pow 2))
    convert he using 1
    dsimp only [f]
    ring
  intro m n hn hmn
  have hp := jb_eval hd (jb_pade_dvd hn hmn)
  rw [eval_mul,eval_comp,eval_comp,eval_mul,eval_C,eval_X] at hp
  have ha : (JBP m n).eval (-243)*s≡(JBQ m n).eval (-243) [ZMOD M] :=
    ((jb_map _ hu.symm).mul_right s).trans (hp.trans (jb_map _ hu))
  have hh := ha.mul_right f
  rw [mul_assoc] at hh
  have ha' := hh.symm.trans (hi.mul_left _)
  rw [mul_one] at ha'
  exact Int.modEq_iff_dvd.mp ha'

theorem jh_head {i n : ℕ} (hi : i≤n) :
    |Ring.choose ((n:ℚ)-1/2) i| ≤ (n.choose i:ℚ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : (i+1:ℚ)≤n := by exact_mod_cast hi
    have h1 : 0<(i+1:ℚ) := by positivity
    have h2 : 0≤(n:ℚ)-1/2-i := by linarith
    apply le_of_mul_le_mul_left _ h1
    rw [← abs_of_pos h1,← abs_mul,jb_rec,abs_mul,abs_of_nonneg h2,abs_of_pos h1]
    have ht : (n.choose (i+1):ℚ)*(i+1)=n.choose i*((n:ℚ)-i) := by
      have he := congrArg (fun z : ℕ => (z:ℚ)) (Nat.choose_succ_right_eq n i)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at he
      push_cast at he
      exact he
    rw [mul_comm (i+1:ℚ),ht]
    exact mul_le_mul (ih (by omega)) (by linarith) h2 (by positivity)

theorem jh_central (k : ℕ) : |Ring.choose (-1/2:ℚ) k| ≤ 1 := by
  have hz := congrArg abs (jb_zero k)
  rw [JBZ,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,abs_mul,
    abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by positivity : 0≤(k.centralBinom:ℚ)),
    abs_mul,abs_of_pos (by positivity : (0:ℚ)<4^k)] at hz
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ)<4^k)
  rw [← hz,mul_one]
  exact_mod_cast Nat.centralBinom_le_four_pow k

theorem jh_tail {i n : ℕ} (hi : n≤ i) :
    (i.choose n:ℚ)*|Ring.choose ((n:ℚ)-1/2) i| ≤ 1 := by
  have he := Ring.choose_smul_choose ((n:ℚ)-1/2) hi
  rw [nsmul_eq_mul,show (n:ℚ)-1/2-n= -1/2 by ring] at he
  have ht := jh_head (le_refl n)
  rw [Nat.choose_self,Nat.cast_one] at ht
  rw [← abs_of_nonneg (by positivity : 0≤(i.choose n:ℚ)),← abs_mul,he,abs_mul]
  exact mul_le_one₀ ht (abs_nonneg _) (jh_central _)

theorem jh_term {x y : ℚ} (hx : 0≤x) (hy : 0≤y) {n i : ℕ} (hi : i≤n) :
    x^i * y^(n-i) * n.choose i ≤ (x+y)^n := by
  rw [add_pow]
  exact single_le_sum (f:=fun k => x^k*y^(n-k)*(n.choose k:ℚ))
    (fun k _ => by positivity) (mem_range.mpr (by omega))

theorem jh_binom_small {i n : ℕ} (hi : n≤ i) (hi2 : i≤2*n) :
    (2:ℚ)^(i-n)≤ i.choose n := by
  induction i,hi using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have he : (i.choose n:ℚ)*(i+1)=( (i+1).choose n:ℚ)*(i+1-n) := by
      have hh := congrArg (fun z : ℕ => (z:ℚ)) (Nat.choose_mul_succ_eq i n)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at hh
      push_cast at hh
      exact hh
    rw [show i+1-n=i-n+1 by omega,pow_succ]
    have h1 : (i:ℚ)+1≤2*n := by exact_mod_cast hi2
    have h2 : (n:ℚ)≤ i := by exact_mod_cast hi
    have h3 : 0<(i:ℚ)+1-n := by linarith
    apply le_of_mul_le_mul_right _ h3
    rw [← he,mul_assoc]
    exact mul_le_mul (ih (by omega)) (by linarith) (by positivity) (by positivity)

theorem jh_binom_large {m i n : ℕ} (hi : 2*n≤ i) (hm : i≤ m) :
    (m.choose n:ℚ)≤2^(m-i)*i.choose n := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hh := congrArg (fun z : ℕ => (z:ℚ)) (Nat.choose_mul_succ_eq m n)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at hh
    push_cast at hh
    have ht : (2:ℚ)*n≤ m := by exact_mod_cast (hi.trans hm)
    have hp : 0<(m:ℚ)+1-n := by linarith
    rw [show m+1-i=m-i+1 by omega,pow_succ,mul_right_comm _ 2]
    apply le_of_mul_le_mul_right _ hp
    rw [← hh,mul_assoc _ 2]
    exact mul_le_mul ih (by linarith) (by positivity) (by positivity)

def JHS (b L : ℕ) (x : ℚ) : ℚ :=
  ∑ k ∈ range (L+1), ((b+k).choose b:ℚ)*x^k

theorem jh_succ (b L : ℕ) (x : ℚ) :
    JHS (b+1) (L+1) x=JHS b (L+1) x+x*JHS (b+1) L x := by
  unfold JHS
  rw [sum_range_succ',sum_range_succ' (fun k => ((b+k).choose b:ℚ)*x^k),mul_sum]
  simp only [add_zero,Nat.choose_self,Nat.cast_one,pow_zero,mul_one]
  rw [add_right_comm _ 1,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [← Nat.add_assoc (b+1) k 1,Nat.choose_succ_succ',Nat.cast_add,
      show b+1+k=b+(k+1) by omega,pow_succ]
  ring

theorem jh_series (b L : ℕ) {x : ℚ} (hx : 0≤x) (hu : x<1) :
    JHS b L x ≤ (1/(1-x))^(b+1) := by
  have hr : (0:ℚ)<1-x := by linarith
  have hq : 1≤(1:ℚ)/(1-x) := (one_le_div hr).mpr (by linarith)
  have hrec (b : ℕ) :
      (1/(1-x))^b+x*(1/(1-x))^(b+1)=(1/(1-x))^(b+1) := by
    rw [pow_succ]
    field_simp
    ring
  induction b generalizing L with
  | zero =>
    induction L with
    | zero => simpa [JHS] using hq
    | succ L ih =>
      have he : JHS 0 (L+1) x=1+x*JHS 0 L x := by
        unfold JHS
        rw [sum_range_succ',mul_sum]
        simp only [Nat.zero_add,Nat.choose_zero_right,Nat.cast_one,one_mul,pow_zero,
          pow_succ',add_comm]
      rw [he]
      apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hx)).trans
      exact le_of_eq (by simpa using hrec 0)
  | succ b ih =>
    induction L with
    | zero =>
      have hl := one_le_pow₀ hq (n:=b+1+1)
      simpa [JHS] using hl
    | succ L ihL =>
      rw [jh_succ]
      exact (add_le_add (ih (L+1)) (mul_le_mul_of_nonneg_left ihL hx)).trans_eq (hrec (b+1))

theorem jh_eval (m l b a : ℕ) (hl : l≤ m) {R S d : ℚ} (hr : 0≤R)
    (hs : 0≤S) (hd : 0≤d) (hd' : d<243)
    (hc : ∀ i≤l, R*|Ring.choose ((a:ℚ)-1/2) i|≤S*d^(l-i)) :
    R*|(((JBPoly m l b a).eval (-243):ℤ):ℚ)| ≤
      4^m*243^l*S*(1/(1-d/243))^(b+1) := by
  unfold JBPoly
  rw [eval_finsetSum,Int.cast_sum]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hr).trans
  have ht := jh_series b l (x:=d/243) (by positivity) (by linarith)
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity))
  unfold JHS
  rw [← sum_range_reflect _ (l+1),mul_sum,mul_sum]
  apply sum_le_sum
  intro k hk
  have hkl : k≤l := Nat.le_of_lt_succ (mem_range.mp hk)
  let i := l-k
  have hi : i≤l := by unfold i;omega
  rw [Nat.add_sub_cancel,eval_monomial]
  change R * |(((4^(m-i)*JBZ a i*((l+b-i).choose b:ℤ)) * (-243)^i:ℤ):ℚ)| ≤ _
  rw [show l+b-i=b+k by unfold i;omega]
  push_cast
  rw [jb_cast,abs_mul,abs_mul,abs_mul,abs_mul,
    abs_of_pos (show (0:ℚ)<4^(m-i) by positivity),abs_of_pos (show (0:ℚ)<4^i by positivity),
    abs_of_nonneg (show (0:ℚ)≤(b+k).choose b by positivity),abs_pow,abs_neg,
    abs_of_pos (by norm_num : (0:ℚ)<243)]
  let K := ((b+k).choose b:ℚ)
  calc
    _ = (R*|Ring.choose ((a:ℚ)-1/2) i|) * (4^m*K*243^i) := by
      rw [show (4:ℚ)^m=4^(m-i)*4^i by rw [← pow_add,Nat.sub_add_cancel (hi.trans hl)]]
      unfold K
      ring
    _ ≤ (S*d^(l-i))*(4^m*K*243^i) :=
      mul_le_mul_of_nonneg_right (hc i hi) (by unfold K;positivity)
    _ = _ := by
      rw [show l-i=k by unfold i;omega,div_pow,show (243:ℚ)^l=243^i*243^k by
        rw [← pow_add,show i+k=l by unfold i;omega]]
      unfold K
      field_simp

/-- A central coefficient estimate shared by the two factors in the tail. -/
theorem ixa_central (f : ℕ → ℚ) (h0 : f 0=1)
    (hs : ∀ i : ℕ, ((i:ℚ)+1)^2 * f (i+1)^2 = (i+1/2:ℚ)^2 * f i^2)
    (n : ℕ) : (3*(n:ℚ)+1) * f n^2 ≤ 1 := by
  induction n with
  | zero => norm_num [h0]
  | succ i ih =>
    push_cast
    apply le_of_mul_le_mul_left _ (show (0:ℚ)< (i+1:ℚ)^2 by positivity)
    rw [mul_left_comm,hs, mul_one]
    calc
      _ ≤ ((i:ℚ)+1)^2 * ((3*(i:ℚ)+1) * f i^2) := by
        nlinarith only [show (0:ℚ)≤ (i:ℚ)*f i^2 by positivity]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ih

theorem ixa_tail {i n : ℕ} (hi : 2*n≤ i) :
    3*(n:ℚ)*i.choose n*|Ring.choose ((n:ℚ)-1/2) i| ≤ 1 := by
  have hh := ixa_central (fun j => Ring.choose ((j:ℚ)-1/2) j) (by simp) (by
    intro j
    have e := jb_rec ((j:ℚ)-1/2) j
    have h : ((j:ℚ)+1) * Ring.choose (((j+1:ℕ):ℚ)-1/2) (j+1) =
        ((j:ℚ)+1/2) * Ring.choose ((j:ℚ)-1/2) j := by
      rw [Nat.cast_add,Nat.cast_one,show (j:ℚ)+1-1/2=j-1/2+1 by ring,
        Ring.choose_succ_succ]
      linear_combination e
    rw [← mul_pow,← mul_pow,h]) n
  have ht := ixa_central (fun j => Ring.choose (-1/2:ℚ) j) (by simp) (by
    intro j
    rw [← mul_pow,jb_rec,mul_pow,show (-1/2-(j:ℚ))^2=((j:ℚ)+1/2)^2 by ring,mul_comm]) (i-n)
  have he := Ring.choose_smul_choose ((n:ℚ)-1/2) (show n≤ i by omega)
  rw [nsmul_eq_mul,show (n:ℚ)-1/2-n= -1/2 by ring] at he
  rw [mul_assoc,← abs_of_nonneg (by positivity : 0≤ (i.choose n:ℚ)),← abs_mul,he,abs_mul]
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by norm_num)
  rw [mul_pow,mul_pow (|Ring.choose ((n:ℚ)-1/2) n|),sq_abs,sq_abs,pow_two (3*(n:ℚ)),mul_mul_mul_comm,one_pow]
  refine mul_le_one₀ ?_ (by positivity) ?_
  · apply le_trans _ hh
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  apply le_trans _ ht
  have h : (n:ℚ)≤ ((i-n:ℕ):ℚ) := by exact_mod_cast (show n≤ i-n by omega)
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem ixa_small {m n : ℕ} (hn : 6≤ n) (hm : 5*n≤ m) :
    3*(n:ℚ)*m.choose n*(9/2)^n ≤ 3^m := by
  have hd : 3*(n:ℚ)≤ (27/16:ℚ)^n := by
    clear hm
    induction n,hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      push_cast
      rw [pow_succ]
      have ht : (6:ℚ)≤ n := by exact_mod_cast hn
      linarith
  have hk := jh_term (by norm_num : (0:ℚ)≤1) (by norm_num : (0:ℚ)≤1)
    (show n≤ m by omega)
  rw [one_pow,one_pow,one_mul,one_mul,show (1:ℚ)+1=2 by norm_num] at hk
  calc
    _ ≤ (27/16:ℚ)^n*2^m*(9/2)^n := by gcongr
    _ = (3/2:ℚ)^(5*n)*2^m := by
      rw [mul_right_comm,← mul_pow,show (27/16:ℚ)*(9/2)=(3/2)^5 by norm_num,pow_mul]
    _ ≤ (3/2:ℚ)^m*2^m := by gcongr; norm_num
    _ = _ := by rw [← mul_pow,show (3/2:ℚ)*2=3 by norm_num]

theorem ixa_p_coeff {m n i : ℕ} (hn : 6≤ n) (hm : 5*n≤ m) (hi : i≤ m) :
    3*(n:ℚ)*m.choose n*|Ring.choose ((n:ℚ)-1/2) i| ≤ 3^(m-i) := by
  by_cases hh : 2*n≤ i
  · have he := ixa_tail hh
    have hk := jh_binom_large hh hi
    calc
      _ ≤ 3*(n:ℚ)*(3^(m-i)*i.choose n)*|Ring.choose ((n:ℚ)-1/2) i| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply hk.trans
        gcongr
        norm_num
      _ = 3^(m-i)*(3*(n:ℚ)*i.choose n*|Ring.choose ((n:ℚ)-1/2) i|) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) he
  apply le_of_mul_le_mul_right _ (show (0:ℚ)<3^i by positivity)
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel hi]
  apply le_trans _ (ixa_small hn hm)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hs : i≤ n
  · have he := jh_term (by norm_num : (0:ℚ)≤3) (by norm_num : (0:ℚ)≤1) hs
    rw [one_pow,mul_one,show (3:ℚ)+1=4 by norm_num,mul_comm] at he
    apply ((mul_le_mul_of_nonneg_right (jh_head hs) (by positivity)).trans he).trans
    gcongr
    norm_num
  have ht := jh_tail (show n≤ i by omega)
  have h2 := jh_binom_small (show n≤ i by omega) (show i≤2*n by omega)
  calc
    _ = (2^(i-n)*|Ring.choose ((n:ℚ)-1/2) i|)*(3^n*(3/2)^(i-n)) := by
      rw [div_pow,show (3:ℚ)^i=3^n*3^(i-n) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
      field_simp
    _ ≤ 1*(3^n*(3/2:ℚ)^n) := by
      refine mul_le_mul ((mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans ht)
        ?_ (by positivity) (by norm_num)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ = _ := by rw [one_mul,← mul_pow];norm_num

def IXWeight (m i : ℕ) : ℚ := 4^i*19^(m-i)*m.choose i

def IXW (m n : ℕ) : ℚ := (23/19:ℚ)^m*(19/4:ℚ)^n

theorem ixa_step {m i : ℕ} (hi : i< m) :
    IXWeight m (i+1)*(19*(i+1:ℚ))=IXWeight m i*(4*(m-i:ℚ)) := by
  have he := congrArg (fun z : ℕ => (z:ℚ)) (Nat.choose_succ_right_eq m i)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at he
  push_cast at he
  unfold IXWeight
  rw [show m-i=m-(i+1)+1 by omega,pow_succ,pow_succ]
  linear_combination 4*4^i*19^(m-(i+1)+1)*he

theorem ixa_increase {m n i : ℕ} (h : 23*n≤4*m+4) (hi : i≤ n) :
    IXWeight m i≤ IXWeight m n := by
  induction n,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    apply (ih (by omega)).trans
    have he := ixa_step (show n< m by omega)
    have hz : (23:ℚ)*(n+1)≤4*m+4 := by exact_mod_cast h
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ)<19*(n+1:ℚ))
    rw [he]
    exact mul_le_mul_of_nonneg_left (by linarith) (by unfold IXWeight;positivity)

theorem ixa_decrease {m n i : ℕ} (h : 4*m≤23*n+19) (hi : n≤ i) (him : i≤ m) :
    IXWeight m i≤ IXWeight m n := by
  induction i,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    apply le_trans _ (ih (by omega))
    have he := ixa_step (show i< m by omega)
    have hz : (4:ℚ)*m≤23*i+19 := by exact_mod_cast (show 4*m≤23*i+19 by omega)
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ)<19*(i+1:ℚ))
    rw [he]
    exact mul_le_mul_of_nonneg_left (by linarith) (by unfold IXWeight;positivity)

theorem ixa_neighbors {m n : ℕ} (hn : 50≤ n) (h : 23*n≤4*m+13) (hd : 4*m≤23*n+17) :
    IXWeight m (n-1)≤2*IXWeight m n ∧
    3/4*IXWeight m n ≤ IXWeight m (n-1) ∧
    3/4*IXWeight m n ≤ IXWeight m (n+1) := by
  have hm : (23:ℚ)*n≤4*m+13 := by exact_mod_cast h
  have hm' : (4:ℚ)*m≤23*n+17 := by exact_mod_cast hd
  have hn' : (50:ℚ)≤ n := by exact_mod_cast hn
  have he := ixa_step (show n-1< m by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤ n),Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel] at he
  have hp : 0≤ IXWeight m n := by unfold IXWeight;positivity
  have ht : 0< (4:ℚ)*(m-(n-1:ℚ)) := by linarith
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ ht
    rw [← he,mul_comm (2:ℚ) (IXWeight _ _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hp
  · apply le_of_mul_le_mul_right _ ht
    rw [← he,mul_comm (3/4:ℚ) (IXWeight _ _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hp
  apply le_of_mul_le_mul_right _ (show (0:ℚ)<19*((n:ℚ)+1) by positivity)
  rw [ixa_step (by omega : n< m),mul_comm (3/4:ℚ) (IXWeight _ _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hp

theorem ixa_mode {m n : ℕ} (hn : 50≤ n) (h : 23*n≤4*m+13) (hd : 4*m≤23*n+17) :
    5/2*(m.choose n:ℚ) ≤ IXW m n ∧ IXW m n ≤ 2*(m+1:ℚ)*m.choose n := by
  obtain ⟨h0,h1,h2⟩ := ixa_neighbors hn h hd
  have ht : ∀ i ∈ range (m+1), IXWeight m i≤2*IXWeight m n := by
    intro i hi
    have hp : 0≤ IXWeight m n := by unfold IXWeight;positivity
    have hh := mem_range.mp hi
    by_cases hil : n≤ i
    · exact (ixa_decrease (by omega : 4*m≤23*n+19) hil (by omega)).trans (by linarith)
    exact (ixa_increase (by omega : 23*(n-1)≤4*m+4) (by omega : i≤ n-1)).trans h0
  have eq : ∑ i ∈ range (m+1), IXWeight m i = (23:ℚ)^m := by
    unfold IXWeight
    rw [← add_pow];norm_num
  have hl : 5/2*IXWeight m n ≤ (23:ℚ)^m := by
    let S : Finset ℕ := {n-1,n,n+1}
    have hs : S ⊆ range (m+1) := by
      intro i hi
      simp only [S,mem_insert,mem_singleton] at hi
      rw [mem_range]
      omega
    rw [← eq]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=IXWeight m) hs
      (fun i _ _ => by unfold IXWeight;positivity))
    have hne : n-1 ∉ ({n,n+1}:Finset ℕ) := by simp;omega
    have hne' : n ∉ ({n+1}:Finset ℕ) := by simp
    unfold S
    rw [sum_insert hne,sum_insert hne',sum_singleton]
    linarith
  have hu : (23:ℚ)^m≤2*((m:ℚ)+1)*IXWeight m n := by
    have hs := Finset.sum_le_sum ht
    rw [eq,sum_const,card_range,nsmul_eq_mul] at hs
    push_cast at hs
    linarith
  have he : IXW m n * (4^n*19^(m-n)) = 23^m := by
    unfold IXW
    rw [div_pow,div_pow]
    field_simp
    rw [← pow_add,show n+(m-n)=m by omega]
  have hp : (0:ℚ)<4^n*19^(m-n) := by positivity
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [he,mul_assoc,mul_comm (m.choose n:ℚ)]
    exact hl
  apply le_of_mul_le_mul_right _ hp
  rw [he,mul_assoc,mul_comm (m.choose n:ℚ)]
  exact hu

theorem ixa_q_coeff {m n i : ℕ} (h : 11*n≤2*m) (hi : i≤ n) :
    |Ring.choose ((m:ℚ)+1/2) i| ≤ 11/9*(m.choose n:ℚ) := by
  have ht := jh_head (show i≤ m+1 by omega)
  rw [Nat.cast_add,Nat.cast_one,show (m:ℚ)+1-1/2=m+1/2 by ring] at ht
  apply ht.trans
  have hm : (m+1).choose i≤ (m+1).choose n := by
    induction n,hi using Nat.le_induction with
    | base => exact le_rfl
    | succ n hi ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have hh := congrArg (fun z : ℕ => (z:ℚ)) (Nat.choose_mul_succ_eq m n)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at hh
  push_cast at hh
  apply (Nat.cast_le.mpr hm).trans
  have hl : (11:ℚ)*n≤2*m := by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (show (0:ℚ)< m+1-n by linarith)
  rw [← hh,mul_comm (11/9:ℚ) (m.choose n:ℚ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

def IXA : ℚ := 972*19/23
def IXB : ℚ := 243*4/(240*19)
def IXC : ℚ := 4*243*23/(242*19)
def IXD : ℚ := 243*19/4

theorem ixa_p {m n : ℕ} (hn : 50≤ n) (h : 23*n≤4*m+13) (hd : 4*m≤23*n+17) :
    11*|(((JBP m n).eval (-243):ℤ):ℚ)| ≤ 45*(IXA^m*IXB^n) := by
  have hk : 0< (m.choose n:ℚ) := by exact_mod_cast Nat.choose_pos (by omega : n≤ m)
  have hw : 0< IXW m n := by unfold IXW;positivity
  have hn' : 0< (n:ℚ) := by exact_mod_cast (show 0< n by omega)
  have hm : (m:ℚ)+1≤6*n := by exact_mod_cast (show m+1≤6*n by omega)
  have hc := jh_eval m m n n le_rfl (by positivity : 0≤3*(n:ℚ)*m.choose n)
    (by norm_num : (0:ℚ)≤1) (by norm_num : (0:ℚ)≤3) (by norm_num)
    (fun i hi => by simpa using ixa_p_coeff (by omega : 6≤ n) (by omega) hi)
  have ha := (ixa_mode hn h hd).2
  let p : ℚ := |(((JBP m n).eval (-243):ℤ):ℚ)|
  have hp : 0≤ p := abs_nonneg _
  change 11*p ≤ _
  apply le_of_mul_le_mul_left _ hw
  calc
    _ ≤ (2*(6*n:ℚ)*m.choose n)*(11*p) :=
      mul_le_mul_of_nonneg_right (ha.trans (by gcongr)) (by positivity)
    _ = 44*(3*(n:ℚ)*m.choose n*p) := by ring
    _ ≤ 44*(4^m*243^m*1*(1/(1-3/243))^(n+1)) :=
      mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = IXW m n*(44*243/240*(IXA^m*IXB^n)) := by
      unfold IXW
      rw [pow_succ,show (1/(1-3/243):ℚ)=243/240 by norm_num,
        show IXA=(4*243)/(23/19:ℚ) by unfold IXA;norm_num,
        show IXB=(243/240)/(19/4) by unfold IXB;norm_num,
        div_pow (4*243:ℚ),div_pow (243/240:ℚ),mul_pow]
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hw.le
      exact mul_le_mul_of_nonneg_right (by norm_num) (by unfold IXA IXB;positivity)

theorem ixa_q {m n : ℕ} (hn : 50≤ n) (h : 23*n≤4*m+13) (hd : 4*m≤23*n+17) :
    2*|(((JBQ m n).eval (-243):ℤ):ℚ)| < IXC^m*IXD^n := by
  have hc := jh_eval m n m (m+1) (by omega) (by norm_num : (0:ℚ)≤1)
    (by positivity : (0:ℚ)≤11/9*(m.choose n:ℚ)) (by norm_num : (0:ℚ)≤1) (by norm_num)
    (fun i hi => by
      rw [one_mul,one_pow,mul_one,Nat.cast_add,Nat.cast_one,
        show (m:ℚ)+1-1/2=m+1/2 by ring]
      exact ixa_q_coeff (by omega) hi)
  rw [one_mul] at hc
  have ha := (ixa_mode hn h hd).1
  have hk : 11/9*(m.choose n:ℚ)≤22/45*IXW m n := by linarith
  calc
    _ ≤ 2*(4^m*243^n*(11/9*(m.choose n:ℚ))*(1/(1-1/243))^(m+1)) :=
      mul_le_mul_of_nonneg_left hc (by norm_num)
    _ ≤ 2*(4^m*243^n*(22/45*IXW m n)*(1/(1-1/243))^(m+1)) := by gcongr
    _ = (44/45*243/242:ℚ)*(IXC^m*IXD^n) := by
      unfold IXW
      rw [pow_succ,show (1/(1-1/243):ℚ)=243/242 by norm_num,
        show IXC=4*(23/19)*(243/242) by unfold IXC;norm_num,
        show IXD=243*(19/4) by unfold IXD;norm_num,mul_pow,mul_pow,mul_pow]
      ring
    _ < _ := mul_lt_of_lt_one_left (by unfold IXC IXD;positivity) (by norm_num)

theorem ixa_split {A B : ℚ} (hb : 0< B) (ha : B≤ A)
    {a b m n T e : ℕ} (ht : m+n=T) (he : b*m≤ a*n+e) :
    (A^m*B^n)^(a+b) ≤ (A^a*B^b)^T*(A/B)^e := by
  have hp : 0< A := hb.trans_le ha
  have hr : 1≤ A/B := (one_le_div hb).mpr ha
  subst T
  apply le_of_mul_le_mul_right _ (show (0:ℚ)< (A/B)^(a*n) by positivity)
  rw [mul_assoc,← pow_add,add_comm e]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr he) (by positivity))
  apply le_of_eq
  rw [div_pow,div_pow,← mul_div_assoc,← mul_div_assoc,
    div_eq_div_iff (by positivity) (by positivity),mul_pow,mul_pow,
    ← pow_mul,← pow_mul,← pow_mul,← pow_mul]
  calc
    _ = A^(m*(a+b)+a*n)*B^(n*(a+b)+b*m) := by rw [pow_add,pow_add];ring
    _ = A^(a*(m+n)+b*m)*B^(b*(m+n)+a*n) := by congr 2 <;> ring
    _ = _ := by rw [pow_add,pow_add];ring

theorem ixa_p_base {m n T : ℕ} (ht : m+n≤ T) (he : 4*T≤27*n+17) :
    (IXA^m*IXB^n)^270 < 3^(1344*T+1275) := by
  have hA : 1≤ IXA := by norm_num [IXA]
  have hB : 0< IXB := by norm_num [IXB]
  have hP : 0< IXA := by linarith
  have h0 := ixa_split (a:=23) (b:=4) (A:=IXA) hB (by norm_num [IXA,IXB])
    (show (T-n)+n=T by omega) (by omega : 4*(T-n)≤23*n+17)
  have h1 : (IXA^m*IXB^n)^27 ≤ (IXA^23*IXB^4)^T*(IXA/IXB)^17 := by
    apply le_trans _ h0
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (by omega)) (by positivity)) 27
  rw [show 270=27*10 by decide,pow_mul]
  apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) h1 10)
  have h2 : (IXA^23*IXB^4)^5≤3^672 := by
    rw [show 672=168*4 by decide,pow_mul 3]
    norm_num [IXA,IXB]
  have h3 : (IXA/IXB)^2<3^15 := by norm_num [IXA,IXB]
  calc
    _ = ((IXA^23*IXB^4)^5)^(2*T)*((IXA/IXB)^2)^85 := by
      rw [mul_pow,← pow_mul,← pow_mul (IXA/IXB),← pow_mul,← pow_mul,
        show T*10=5*(2*T) by omega]
    _ < ((3:ℚ)^672)^(2*T)*(3^15)^85 := by
      apply mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      · exact pow_le_pow_left₀ (by positivity) h2 _
      · exact pow_lt_pow_left₀ h3 (by positivity) (by decide)
      · positivity
      · positivity
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_add,show 672*(2*T)+15*85=1344*T+1275 by omega]

theorem ixa_q_base {m n T : ℕ} (ht : m+n≤ T) (he : 27*n≤4*T+9) :
    (IXC^m*IXD^n)^135 ≤ 3^(294*T+225) := by
  have hC : 1≤ IXC := by norm_num [IXC]
  have hD : 0< IXD := by norm_num [IXD]
  have hP : 0< IXC := by linarith
  have h0 := ixa_split (a:=4) (b:=23) (A:=IXD) hP (by norm_num [IXC,IXD])
    (show n+(T-n)=T by omega) (by omega : 23*n≤4*(T-n)+9)
  have h1 : (IXC^m*IXD^n)^27 ≤ (IXD^4*IXC^23)^T*(IXD/IXC)^9 := by
    rw [mul_comm (IXC^m)]
    apply le_trans _ h0
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC (by omega)) (by positivity)) 27
  rw [show 135=27*5 by decide,pow_mul]
  apply le_trans (pow_le_pow_left₀ (by positivity) h1 5)
  have h2 : (IXD^4*IXC^23)^5≤3^294 := by
    rw [show 294=147*2 by decide,pow_mul 3]
    norm_num [IXC,IXD]
  have h3 : IXD/IXC≤3^5 := by norm_num [IXC,IXD]
  calc
    _ = ((IXD^4*IXC^23)^5)^T*(IXD/IXC)^45 := by
      rw [mul_pow,← pow_mul,← pow_mul (IXD/IXC),← pow_mul,mul_comm T 5]
    _ ≤ ((3:ℚ)^294)^T*(3^5)^45 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h2 _) (pow_le_pow_left₀ (by positivity) h3 _)
        (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_add]

/-- Clearing the two heights only requires integral exponents. -/
theorem ixa_p_height {m n T : ℕ} (ht : m+n≤ T) (he : 4*T≤27*n+17) (hT : 397≤ T)
    {p c : ℚ} (hp : 11*|p|≤45*(IXA^m*IXB^n)) (hc : |c|^45≤3^(T-397)) :
    2*(11*|p|)*|c|<3^(5*T) := by
  have h1 : 90^270≤ (3:ℚ)^1107 := by
    rw [show 270=10*27 by decide, show 1107=41*27 by decide,pow_mul,pow_mul 3]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 : 2*(11*|p|)*|c|≤90*(IXA^m*IXB^n)*|c| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith only [hp]
  apply lt_of_le_of_lt h2
  by_contra! hn
  have ha := pow_le_pow_left₀ (by positivity) hn 270
  rw [mul_pow,mul_pow,← pow_mul 3,show |c|^270=(|c|^45)^6 by rw [← pow_mul]] at ha
  have hb := pow_le_pow_left₀ (by positivity) hc 6
  have hd : 0< IXA^m*IXB^n := by unfold IXA IXB;positivity
  have hz := ixa_p_base ht he
  have hf : 90^270*(IXA^m*IXB^n)^270*(|c|^45)^6< (3:ℚ)^(5*T*270) := by
    calc
      _ ≤ 90^270*(IXA^m*IXB^n)^270*((3^(T-397))^6) := by
        exact mul_le_mul_of_nonneg_left hb (by positivity)
      _ < 3^1107*3^(1344*T+1275)*((3^(T-397))^6) := by
        refine mul_lt_mul_of_pos_right ?_ (by positivity)
        exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 hz (by positivity) (by positivity)
      _ = _ := by
        rw [← pow_mul 3,← pow_add,← pow_add,
          show 1107+(1344*T+1275)+(T-397)*6=5*T*270 by omega]
  exact (not_le.mpr hf) ha

theorem ixa_q_height {m n T : ℕ} (ht : m+n≤ T) (he : 27*n≤4*T+9) (hT : 397≤ T)
    {b z : ℚ} (hb : 2*|b|< IXC^m*IXD^n) (hz : |z|^45≤3^(127*T-75)) :
    2*|b| * |z|<3^(5*T) := by
  have hu := (pow_lt_pow_left₀ hb (by positivity) (by decide : 135≠0)).trans_le
    (ixa_q_base ht he)
  have hv := pow_le_pow_left₀ (by positivity) hz 3
  rw [← pow_mul,← pow_mul 3] at hv
  by_contra! hn
  have ha := pow_le_pow_left₀ (by positivity) hn 135
  rw [mul_pow,← pow_mul 3] at ha
  have hf : (2*|b|)^135*|z|^(45*3)< (3:ℚ)^(5*T*135) := by
    calc
      _ ≤ (2*|b|)^135*3^((127*T-75)*3) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ < 3^(294*T+225)*3^((127*T-75)*3) := mul_lt_mul_of_pos_right hu (by positivity)
      _ = _ := by rw [← pow_add,show 294*T+225+(127*T-75)*3=5*T*135 by omega]
  exact (not_le.mpr hf) ha

theorem ixa_point {T : ℕ} (hT : 1≤ T) :
    ∃ u : ℤ, 4*u ≡ -243 [ZMOD 3^(5*T)] ∧ 3^(5*T) ∣ u^(T-1+1) := by
  obtain ⟨a,b,h⟩ := (show IsCoprime ((3:ℤ)^(5*T)) 4 from
    (qs_unit (z:=4) (by decide)).pow_left)
  refine ⟨3^5*(-b),?_,?_⟩
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-243*a,?_⟩
    linear_combination 243*h
  rw [Nat.sub_add_cancel hT,mul_pow,← pow_mul]
  exact dvd_mul_right _ _

theorem ixa_sign {v : ℕ} {y c f : ℤ} (hv : 0<v) (hc : ¬3 ∣ c)
    (hy : (3:ℤ)^(v) ∣ 2*y^2+c^2) (hf : (3:ℤ)^(v) ∣ 242*f^2+1) :
    ∃ z : ℤ, |z|=|y| ∧ (3:ℤ)^(v) ∣ z-11*c*f := by
  have hd := dvd_sub hy (dvd_mul_of_dvd_left hf (c^2))
  rw [show 2*y^2+c^2-(242*f^2+1)*c^2=2*((y+11*c*f)*(y-11*c*f)) by ring] at hd
  have hp := ((qs_unit (z:=2) (by decide)).pow_left).dvd_of_dvd_mul_left hd
  by_cases h : 3 ∣ y+11*c*f
  · have hu : ¬3 ∣ y-11*c*f := by
      intro ht
      have hh : 3 ∣ y := by omega
      have h0 : (3:ℤ) ∣ 2*y^2+c^2 := dvd_trans (dvd_pow_self 3 (by omega : v≠0)) hy
      have h1 := dvd_mul_of_dvd_right (dvd_pow hh (by decide : 2≠0)) 2
      have h2 : 3 ∣ c*c := by rw [← sq]; omega
      exact hc ((qs_unit hc).dvd_of_dvd_mul_left h2)
    refine ⟨-y,abs_neg y,?_⟩
    rw [show -y-11*c*f= -(y+11*c*f) by ring,dvd_neg]
    exact ((qs_unit hu).pow_left).dvd_of_dvd_mul_right hp
  exact ⟨y,rfl,((qs_unit h).pow_left).dvd_of_dvd_mul_left hp⟩

theorem ixa_zero {T m n : ℕ} {f p b z c : ℤ} (hT : 397≤ T) (ht : m+n≤ T)
    (he : 4*T≤27*n+17) (he' : 27*n≤4*T+9) (hd : (3:ℤ)^(5*T) ∣ p-b*f)
    (hp : 11*|(p:ℚ)|≤45*(IXA^m*IXB^n)) (hb : 2*|(b:ℚ)|< IXC^m*IXD^n)
    (hz : (3:ℤ)^(5*T) ∣ z-11*c*f) (hs : |z|^45≤3^(127*T-75)) (hc : |c|^45≤3^(T-397)) :
    b*z=11*c*p := by
  have ha : |(z:ℚ)|^45≤3^(127*T-75) := by exact_mod_cast hs
  have hu : |(c:ℚ)|^45≤3^(T-397) := by exact_mod_cast hc
  have hl := ixa_p_height ht he hT hp hu
  have hq := ixa_q_height ht he' hT hb ha
  have hL : (2:ℤ)*(11*|p|)*|c|<3^(5*T) := by exact_mod_cast hl
  have hQ : (2:ℤ)*|b| * |z|<3^(5*T) := by exact_mod_cast hq
  have he : (3:ℤ)^(5*T) ∣ b*z-11*c*p := by
    rw [show b*z-11*c*p=b*(z-11*c*f)-11*c*(p-b*f) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hz _) (dvd_mul_of_dvd_right hd _)
  have hlt : |b*z-11*c*p|< (3:ℤ)^(5*T) := by
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:ℤ)<11 by decide)]
    linarith only [hQ,hL]
  by_contra hn
  have hab : (3:ℤ)^(5*T) ∣ |b*z-11*c*p| := by
    rcases abs_choice (b*z-11*c*p) with h|h
    · rw [h];exact he
    rw [h,dvd_neg];exact he
  exact (not_le.mpr hlt) (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn)) hab)

/-- Power bound with a variable second summand, including odd precision. -/
theorem ixa_norm {T : ℕ} (hT : 397≤ T) {y c : ℤ} (hc : ¬3 ∣ c)
    (hcs : |c|^45≤3^(T-397)) (hy : (3:ℤ)^(5*T) ∣ 2*y^2+c^2) :
    3^(127*T-75)< |y|^45 := by
  obtain ⟨u,hu,hd⟩ := ixa_point (show 1≤ T by omega)
  obtain ⟨hf,hh⟩ := jb_common hu hd
  let n := (4*T+9)/27
  let m := T-n-1
  obtain ⟨z,hz,hv⟩ := ixa_sign (by omega : 0<5*T) hc hy hf
  rw [← hz]
  by_contra! hs
  have hr (i : ℕ) (hi : i≤1) :
      (JBQ (m+i) n).eval (-243)*z=11*c*(JBP (m+i) n).eval (-243) := by
    have ht : m+i+n≤ T := by unfold m n;omega
    have he : 4*T≤27*n+17 := by unfold n;omega
    have he' : 27*n≤4*T+9 := by unfold n;omega
    have hn : 50≤ n := by unfold n;omega
    have h1 : 23*n≤4*(m+i)+13 := by unfold m;omega
    have h2 : 4*(m+i)≤23*n+17 := by unfold m;omega
    have h3 : n≤ m+i := by omega
    have h4 : T-1≤ m+i+n := by unfold m;omega
    exact ixa_zero hT ht he he' (hh _ _ h3 h4) (ixa_p hn h1 h2) (ixa_q hn h1 h2) hv hs hcs
  have ha := hr 0 (by decide)
  have hb := hr 1 (by decide)
  rw [Nat.add_zero] at ha
  apply jb_det (by unfold m n;omega : n≤ m) (by decide : (-243:ℤ)≠0)
  have huc : c≠0 := by intro h;apply hc;rw [h];exact dvd_zero _
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (11:ℤ)≠0) huc)
  rw [← mul_assoc,← mul_assoc,← ha,← hb]
  ring

end A402459.TailWindow

theorem OMA.solution : OMA.R_oeis_a402459_R3_H1_R1_H2_R2.H1 := by
  intro T y ht hd
  have hc : |(1:ℤ)|^45 ≤ 3^(T-397) := by
    rw [abs_one,one_pow]
    exact one_le_pow₀ (by decide)
  have hh : (3:ℤ)^(5*T) ∣ 2*(y:ℤ)^2+1^2 := by
    rw [one_pow]
    exact_mod_cast hd
  have he := A402459.TailWindow.ixa_norm ht (by decide : ¬(3:ℤ)∣1) hc hh
  rw [abs_of_nonneg (Int.natCast_nonneg y)] at he
  exact_mod_cast he
